import Target

open SimpleGraph

private lemma sym2_exists_eq {α : Type*} (p : Sym2 α) : ∃ u v : α, p = s(u, v) :=
  Quot.inductionOn p (fun ⟨u, v⟩ => ⟨u, v, rfl⟩)

private def mgAdj {n : ℕ} (G : CubicMultigraph n) (u v : Fin n) : Prop :=
  ∃ e : Fin G.edgeCount, G.endpoints e = s(u, v)

private lemma mgAdj_symm {n : ℕ} (G : CubicMultigraph n) {u v : Fin n} (h : mgAdj G u v) :
    mgAdj G v u := by
  rcases h with ⟨e, he⟩
  exact ⟨e, by rw [he, Sym2.eq_swap]⟩

private lemma mgSimple_not_diag {n : ℕ} (G : CubicMultigraph n) (hsimp : mgSimple G ∅)
    (e : Fin G.edgeCount) : ¬ (G.endpoints e).IsDiag :=
  hsimp.1 e (by simp)

private lemma mgSimple_inj {n : ℕ} (G : CubicMultigraph n) (hsimp : mgSimple G ∅) :
    Function.Injective G.endpoints := by
  intro e₁ e₂ h
  exact hsimp.2 (by simp) (by simp) h

private lemma endpoints_ne_of_simple {n : ℕ} (G : CubicMultigraph n) (hsimp : mgSimple G ∅)
    {e : Fin G.edgeCount} {u v : Fin n} (he : G.endpoints e = s(u, v)) : u ≠ v := by
  intro huv
  subst huv
  have := mgSimple_not_diag G hsimp e
  rw [he] at this
  exact this rfl

private lemma mgAdj_ne {n : ℕ} (G : CubicMultigraph n) (hsimp : mgSimple G ∅)
    {u v : Fin n} (h : mgAdj G u v) : u ≠ v := by
  rcases h with ⟨e, he⟩
  exact endpoints_ne_of_simple G hsimp he

private lemma mgCrosses_compl {n : ℕ} (G : CubicMultigraph n) (S : Finset (Fin n))
    (e : Fin G.edgeCount) : mgCrosses G Sᶜ e ↔ mgCrosses G S e := by
  constructor
  · rintro ⟨u, v, he, hu, hv⟩
    exact ⟨v, u, by rw [he, Sym2.eq_swap], by simpa using hv, by simpa using hu⟩
  · rintro ⟨u, v, he, hu, hv⟩
    exact ⟨v, u, by rw [he, Sym2.eq_swap], by simpa using hv, by simpa using hu⟩

private lemma mgCut_compl {n : ℕ} (G : CubicMultigraph n) (S : Finset (Fin n)) :
    mgCut G Sᶜ = mgCut G S := by
  classical
  ext e
  simp only [mgCut, Finset.mem_filter, Finset.mem_univ, true_and]
  exact mgCrosses_compl G S e

private noncomputable def mgInternal {n : ℕ} (G : CubicMultigraph n) (S : Finset (Fin n)) :
    Finset (Fin G.edgeCount) := by
  classical
  exact Finset.univ.filter (fun e => ∀ v ∈ G.endpoints e, v ∈ S)

private lemma mem_mgCut_iff {n : ℕ} (G : CubicMultigraph n) (S : Finset (Fin n))
    (e : Fin G.edgeCount) : e ∈ mgCut G S ↔ mgCrosses G S e := by
  classical
  simp [mgCut]

private lemma mem_mgInternal_iff {n : ℕ} (G : CubicMultigraph n) (S : Finset (Fin n))
    (e : Fin G.edgeCount) : e ∈ mgInternal G S ↔ ∀ v ∈ G.endpoints e, v ∈ S := by
  classical
  simp [mgInternal]

private lemma cut_add_two_internal {n : ℕ} (G : CubicMultigraph n) (hsimp : mgSimple G ∅)
    (hcubic : mgCubic G) (S : Finset (Fin n)) :
    (mgCut G S).card + 2 * (mgInternal G S).card = 3 * S.card := by
  classical
  have hsum : ∑ v ∈ S, mgDegree G v = 3 * S.card := by
    rw [Finset.sum_congr rfl (fun v _ => hcubic v)]
    simp [mul_comm]
  have hdouble :
      ∑ v ∈ S, mgDegree G v =
        ∑ e : Fin G.edgeCount, (S.filter (fun v => v ∈ G.endpoints e)).card := by
    simp only [mgDegree, Finset.card_eq_sum_ones]
    have h1 : ∀ v ∈ S, ∑ e ∈ Finset.univ.filter (fun e => v ∈ G.endpoints e), (1 : ℕ) =
        ∑ e : Fin G.edgeCount, if v ∈ G.endpoints e then 1 else 0 := by
      intro v _; rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_filter]
  rw [← hsum, hdouble]
  have hedge : ∀ e : Fin G.edgeCount,
      (S.filter (fun v => v ∈ G.endpoints e)).card =
        (if e ∈ mgCut G S then 1 else 0) + 2 * (if e ∈ mgInternal G S then 1 else 0) := by
    intro e
    rcases sym2_exists_eq (G.endpoints e) with ⟨u, v, huv⟩
    have hne : u ≠ v := endpoints_ne_of_simple G hsimp huv
    have hmem : ∀ w, w ∈ G.endpoints e ↔ w = u ∨ w = v := by
      intro w; rw [huv, Sym2.mem_iff]
    have hcut : e ∈ mgCut G S ↔ (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) := by
      rw [mem_mgCut_iff]
      constructor
      · rintro ⟨a, b, hab, ha, hb⟩
        rw [huv, Sym2.eq_iff] at hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hb⟩
      · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
        · exact ⟨u, v, huv, hu, hv⟩
        · exact ⟨v, u, by rw [huv, Sym2.eq_swap], hv, hu⟩
    have hint : e ∈ mgInternal G S ↔ u ∈ S ∧ v ∈ S := by
      rw [mem_mgInternal_iff]
      constructor
      · intro h; exact ⟨h u ((hmem u).2 (Or.inl rfl)), h v ((hmem v).2 (Or.inr rfl))⟩
      · rintro ⟨hu, hv⟩ w hw
        rcases (hmem w).1 hw with rfl | rfl <;> assumption
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · have hfilt : S.filter (fun w => w ∈ G.endpoints e) = {u, v} := by
        ext w; simp [hmem]; rintro (rfl | rfl) <;> assumption
      rw [hfilt, Finset.card_pair hne, ite_eq_right_iff.2 (fun h => by rw [hcut] at h; tauto),
          ite_eq_left_iff.2 (fun h => absurd (hint.2 ⟨hu, hv⟩) h)]
    · have hfilt : S.filter (fun w => w ∈ G.endpoints e) = {u} := by
        ext w; simp [hmem]; constructor
        · rintro ⟨hw, rfl | rfl⟩; rfl; exact absurd hw hv
        · rintro rfl; exact ⟨hu, Or.inl rfl⟩
      rw [hfilt, Finset.card_singleton,
          ite_eq_left_iff.2 (fun h => absurd (hcut.2 (Or.inl ⟨hu, hv⟩)) h),
          ite_eq_right_iff.2 (fun h => by rw [hint] at h; tauto)]
    · have hfilt : S.filter (fun w => w ∈ G.endpoints e) = {v} := by
        ext w; simp [hmem]; constructor
        · rintro ⟨hw, rfl | rfl⟩; exact absurd hw hu; rfl
        · rintro rfl; exact ⟨hv, Or.inr rfl⟩
      rw [hfilt, Finset.card_singleton,
          ite_eq_left_iff.2 (fun h => absurd (hcut.2 (Or.inr ⟨hv, hu⟩)) h),
          ite_eq_right_iff.2 (fun h => by rw [hint] at h; tauto)]
    · have hfilt : S.filter (fun w => w ∈ G.endpoints e) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, hmem]
        intro hw; rintro (rfl | rfl) <;> contradiction
      rw [hfilt, Finset.card_empty,
          ite_eq_right_iff.2 (fun h => by rw [hcut] at h; tauto),
          ite_eq_right_iff.2 (fun h => by rw [hint] at h; tauto)]
  simp_rw [hedge, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id]
  simp

private lemma three_le_cut_of_edgeConnected3 {n : ℕ} (G : CubicMultigraph n)
    (hconn : mgEdgeConnected G 3) (S : Finset (Fin n))
    (h1 : 1 ≤ S.card) (h2 : S.card < n) : 3 ≤ (mgCut G S).card := by
  classical
  by_contra hlt
  have hlt' : (mgCut G S).card < 3 := Nat.lt_of_not_ge hlt
  have hGconn := hconn (mgCut G S) hlt'
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
  have hSc : 0 < Sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.1 hSc
  obtain ⟨p⟩ := hGconn.preconnected a b
  have hstay : ∀ {x y : Fin n}, (mgRetainedGraph G (mgCut G S)).Adj x y → (x ∈ S ↔ y ∈ S) := by
    intro x y hadj
    rcases hadj with ⟨⟨e, henot, heq⟩, _⟩
    have henot' : e ∉ mgCut G S := henot
    constructor
    · intro hx
      by_contra hy
      apply henot'
      rw [mem_mgCut_iff]
      exact ⟨x, y, heq, hx, hy⟩
    · intro hy
      by_contra hx
      apply henot'
      rw [mem_mgCut_iff]
      exact ⟨y, x, by rw [heq, Sym2.eq_swap], hy, hx⟩
  have hwalk : ∀ {x y : Fin n} (w : (mgRetainedGraph G (mgCut G S)).Walk x y), x ∈ S → y ∈ S := by
    intro x y w
    induction w with
    | nil => exact id
    | cons hadj _ ih => intro hx; exact ih ((hstay hadj).1 hx)
  exact (Finset.mem_compl.1 hb) (hwalk p ha)

private lemma edgeConnected3_of_cut_ge3 {n : ℕ} (G : CubicMultigraph n) (hn : 0 < n)
    (hcut : ∀ S : Finset (Fin n), 1 ≤ S.card → S.card < n → 3 ≤ (mgCut G S).card) :
    mgEdgeConnected G 3 := by
  classical
  intro deleted hdel
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  intro a b
  by_contra hnr
  let S : Finset (Fin n) := Finset.univ.filter (fun x => (mgRetainedGraph G deleted).Reachable a x)
  have haS : a ∈ S := by simp [S]
  have hbS : b ∉ S := by simp [S, hnr]
  have h1 : 1 ≤ S.card := Finset.one_le_card.2 ⟨a, haS⟩
  have h2 : S.card < n := by
    have hlt : S.card < (Finset.univ : Finset (Fin n)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => hbS (by rw [h]; simp)⟩)
    simpa using hlt
  have hsub : mgCut G S ⊆ deleted := by
    intro e he
    rw [mem_mgCut_iff] at he
    rcases he with ⟨u, v, huv, hu, hv⟩
    by_contra hnd
    have hadj : (mgRetainedGraph G deleted).Adj u v := by
      refine ⟨⟨e, hnd, huv⟩, ?_⟩
      rintro rfl
      exact hv hu
    have hru : (mgRetainedGraph G deleted).Reachable a u := (Finset.mem_filter.1 hu).2
    have hrv : (mgRetainedGraph G deleted).Reachable a v := hru.trans hadj.reachable
    exact hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, hrv⟩)
  have h3 := hcut S h1 h2
  have hle := Finset.card_le_card hsub
  omega

private lemma card_eq_one_or_sub_one_of_cut_le_three {n : ℕ} (G : CubicMultigraph n)
    (he4 : mgEssentiallyFourEdgeConnected G)
    (S : Finset (Fin n)) (h1 : 1 ≤ S.card) (h2 : S.card < n) (h3 : (mgCut G S).card ≤ 3) :
    S.card = 1 ∨ S.card = n - 1 := by
  by_contra hne
  have h4 := he4.2 S (by omega) (by omega)
  omega

private lemma no_triangle {n : ℕ} (G : CubicMultigraph n) (hsimp : mgSimple G ∅)
    (hcubic : mgCubic G) (he4 : mgEssentiallyFourEdgeConnected G) (hn : 8 ≤ n)
    {a b c : Fin n} (hab : mgAdj G a b) (hbc : mgAdj G b c) (hca : mgAdj G c a) : False := by
  classical
  have h1 : a ≠ b := mgAdj_ne G hsimp hab
  have h2 : b ≠ c := mgAdj_ne G hsimp hbc
  have h3 : c ≠ a := mgAdj_ne G hsimp hca
  let S : Finset (Fin n) := {a, b, c}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h2]
    simp [h1, h3.symm]
  rcases hab with ⟨e1, he1⟩
  rcases hbc with ⟨e2, he2⟩
  rcases hca with ⟨e3, he3⟩
  have he12 : e1 ≠ e2 := by
    intro h; subst h; rw [he1] at he2; rw [Sym2.eq_iff] at he2
    rcases he2 with ⟨h', _⟩ | ⟨h', _⟩
    · exact h1 h'
    · exact h3 h'.symm
  have he23 : e2 ≠ e3 := by
    intro h; subst h; rw [he2] at he3; rw [Sym2.eq_iff] at he3
    rcases he3 with ⟨h', _⟩ | ⟨h', _⟩
    · exact h2 h'
    · exact h1 h'.symm
  have he13 : e1 ≠ e3 := by
    intro h; subst h; rw [he1] at he3; rw [Sym2.eq_iff] at he3
    rcases he3 with ⟨h', _⟩ | ⟨_, h'⟩
    · exact h3 h'.symm
    · exact h2 h'
  have hsub : ({e1, e2, e3} : Finset (Fin G.edgeCount)) ⊆ mgInternal G S := by
    intro e he
    rw [mem_mgInternal_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · intro w hw; rw [he1, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [S]
    · intro w hw; rw [he2, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [S]
    · intro w hw; rw [he3, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [S]
  have hint3 : 3 ≤ (mgInternal G S).card := by
    have hc : ({e1, e2, e3} : Finset (Fin G.edgeCount)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair he23]
      simp [he12, he13]
    rw [← hc]
    exact Finset.card_le_card hsub
  have hbal := cut_add_two_internal G hsimp hcubic S
  have h4 := he4.2 S (by omega) (by omega)
  omega

private lemma cut_pair_eq_four_iff {n : ℕ} (G : CubicMultigraph n) (hsimp : mgSimple G ∅)
    (hcubic : mgCubic G) {a b : Fin n} (hab : a ≠ b) :
    (mgCut G ({a, b} : Finset (Fin n))).card = 4 ↔ mgAdj G a b := by
  classical
  have hbal := cut_add_two_internal G hsimp hcubic ({a, b} : Finset (Fin n))
  rw [Finset.card_pair hab] at hbal
  constructor
  · intro h4
    have hpos : 0 < (mgInternal G {a, b}).card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.1 hpos
    rw [mem_mgInternal_iff] at he
    rcases sym2_exists_eq (G.endpoints e) with ⟨x, y, hxy⟩
    have hne := endpoints_ne_of_simple G hsimp hxy
    have hx : x ∈ ({a, b} : Finset (Fin n)) := he x (by rw [hxy]; simp)
    have hy : y ∈ ({a, b} : Finset (Fin n)) := he y (by rw [hxy]; simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hne
    · exact ⟨e, hxy⟩
    · exact ⟨e, by rw [hxy, Sym2.eq_swap]⟩
    · exact absurd rfl hne
  · rintro ⟨e, he⟩
    have hmem : e ∈ mgInternal G {a, b} := by
      rw [mem_mgInternal_iff]
      intro w hw; rw [he, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp
    have hle : (mgInternal G {a, b}).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro e₁ h1 e₂ h2
      apply mgSimple_inj G hsimp
      rw [mem_mgInternal_iff] at h1 h2
      rcases sym2_exists_eq (G.endpoints e₁) with ⟨x₁, y₁, hxy₁⟩
      rcases sym2_exists_eq (G.endpoints e₂) with ⟨x₂, y₂, hxy₂⟩
      have hne1 := endpoints_ne_of_simple G hsimp hxy₁
      have hne2 := endpoints_ne_of_simple G hsimp hxy₂
      have hx1 : x₁ = a ∨ x₁ = b := by simpa using h1 x₁ (by rw [hxy₁]; simp)
      have hy1 : y₁ = a ∨ y₁ = b := by simpa using h1 y₁ (by rw [hxy₁]; simp)
      have hx2 : x₂ = a ∨ x₂ = b := by simpa using h2 x₂ (by rw [hxy₂]; simp)
      have hy2 : y₂ = a ∨ y₂ = b := by simpa using h2 y₂ (by rw [hxy₂]; simp)
      have hs1 : G.endpoints e₁ = s(a, b) := by
        rw [hxy₁]
        rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl
        · exact absurd rfl hne1
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hne1
      have hs2 : G.endpoints e₂ = s(a, b) := by
        rw [hxy₂]
        rcases hx2 with rfl | rfl <;> rcases hy2 with rfl | rfl
        · exact absurd rfl hne2
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hne2
      rw [hs1, hs2]
    have hge : 1 ≤ (mgInternal G {a, b}).card := Finset.one_le_card.2 ⟨e, hmem⟩
    omega

private noncomputable def mgCrossBetween {n : ℕ} (G : CubicMultigraph n)
    (X Y : Finset (Fin n)) : Finset (Fin G.edgeCount) := by
  classical
  exact Finset.univ.filter (fun e => ∃ u v : Fin n, G.endpoints e = s(u, v) ∧ u ∈ X ∧ v ∈ Y)

private lemma cut_submod {n : ℕ} (G : CubicMultigraph n) (A B : Finset (Fin n)) :
    (mgCut G (A ∩ B)).card + (mgCut G (A ∪ B)).card ≤ (mgCut G A).card + (mgCut G B).card := by
  classical
  have h1 : ∀ S : Finset (Fin n), (mgCut G S).card =
      ∑ e : Fin G.edgeCount, if e ∈ mgCut G S then 1 else 0 := by
    intro S; simp [Finset.sum_boole]
  rw [h1 (A ∩ B), h1 (A ∪ B), h1 A, h1 B, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  rcases sym2_exists_eq (G.endpoints e) with ⟨u, v, huv⟩
  have hmem : ∀ S : Finset (Fin n), e ∈ mgCut G S ↔ (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) := by
    intro S; rw [mem_mgCut_iff]; constructor
    · rintro ⟨a, b, hab, ha, hb⟩; rw [huv, Sym2.eq_iff] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ⟨ha, hb⟩; exact Or.inr ⟨ha, hb⟩
    · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
      · exact ⟨u, v, huv, hu, hv⟩
      · exact ⟨v, u, by rw [huv, Sym2.eq_swap], hv, hu⟩
  simp only [hmem, Finset.mem_inter, Finset.mem_union]
  by_cases huA : u ∈ A <;> by_cases huB : u ∈ B <;> by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B <;>
    simp [huA, huB, hvA, hvB]

private lemma cut_submod_diff {n : ℕ} (G : CubicMultigraph n) (A B : Finset (Fin n)) :
    (mgCut G (A \ B)).card + (mgCut G (B \ A)).card +
      2 * (mgCrossBetween G (A ∩ B) (A ∪ B)ᶜ).card ≤
      (mgCut G A).card + (mgCut G B).card := by
  classical
  have h1 : ∀ S : Finset (Fin n), (mgCut G S).card =
      ∑ e : Fin G.edgeCount, if e ∈ mgCut G S then 1 else 0 := by
    intro S; simp [Finset.sum_boole]
  have h2 : (mgCrossBetween G (A ∩ B) (A ∪ B)ᶜ).card =
      ∑ e : Fin G.edgeCount, if e ∈ mgCrossBetween G (A ∩ B) (A ∪ B)ᶜ then 1 else 0 := by
    simp [Finset.sum_boole]
  rw [h1 (A \ B), h1 (B \ A), h1 A, h1 B, h2, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  rcases sym2_exists_eq (G.endpoints e) with ⟨u, v, huv⟩
  have hmem : ∀ S : Finset (Fin n), e ∈ mgCut G S ↔ (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) := by
    intro S; rw [mem_mgCut_iff]; constructor
    · rintro ⟨a, b, hab, ha, hb⟩; rw [huv, Sym2.eq_iff] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ⟨ha, hb⟩; exact Or.inr ⟨ha, hb⟩
    · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
      · exact ⟨u, v, huv, hu, hv⟩
      · exact ⟨v, u, by rw [huv, Sym2.eq_swap], hv, hu⟩
  have hcr : e ∈ mgCrossBetween G (A ∩ B) (A ∪ B)ᶜ ↔
      (u ∈ A ∧ u ∈ B ∧ v ∉ A ∧ v ∉ B) ∨ (v ∈ A ∧ v ∈ B ∧ u ∉ A ∧ u ∉ B) := by
    simp only [mgCrossBetween, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_inter, Finset.mem_compl, Finset.mem_union, not_or]
    constructor
    · rintro ⟨a, b, hab, ⟨haA, haB⟩, ⟨hbA, hbB⟩⟩
      rw [huv, Sym2.eq_iff] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨haA, haB, hbA, hbB⟩
      · exact Or.inr ⟨haA, haB, hbA, hbB⟩
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨u, v, huv, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
      · exact ⟨v, u, by rw [huv, Sym2.eq_swap], ⟨h1, h2⟩, ⟨h3, h4⟩⟩
  simp only [hmem, hcr, Finset.mem_sdiff]
  by_cases huA : u ∈ A <;> by_cases huB : u ∈ B <;> by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B <;>
    simp [huA, huB, hvA, hvB]

private lemma cut_erase_of_two_out {n : ℕ} (G : CubicMultigraph n) (hsimp : mgSimple G ∅)
    (hcubic : mgCubic G) (S : Finset (Fin n)) {x y₁ y₂ : Fin n} (hx : x ∈ S)
    (hy1 : y₁ ∉ S) (hy2 : y₂ ∉ S) (hne : y₁ ≠ y₂) (h1 : mgAdj G x y₁) (h2 : mgAdj G x y₂) :
    (mgCut G (S.erase x)).card + 1 ≤ (mgCut G S).card := by
  classical
  have hbal1 := cut_add_two_internal G hsimp hcubic S
  have hbal2 := cut_add_two_internal G hsimp hcubic (S.erase x)
  have hSc : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
  have hsub : mgInternal G (S.erase x) ⊆ mgInternal G S := by
    intro e he
    rw [mem_mgInternal_iff] at he ⊢
    intro w hw; exact Finset.mem_of_mem_erase (he w hw)
  rcases h1 with ⟨e1, he1⟩
  rcases h2 with ⟨e2, he2⟩
  have he12 : e1 ≠ e2 := by
    intro h; subst h; rw [he1] at he2; rw [Sym2.eq_iff] at he2
    rcases he2 with ⟨_, h'⟩ | ⟨h', _⟩
    · exact hne h'
    · exact hy2 (h' ▸ hx)
  have hinc : (mgInternal G S \ mgInternal G (S.erase x)).card ≤ 1 := by
    have hdiff_sub : mgInternal G S \ mgInternal G (S.erase x) ⊆
        (Finset.univ.filter (fun e => x ∈ G.endpoints e)) \ {e1, e2} := by
      intro e he
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, not_or] at he ⊢
      rcases he with ⟨heS, henot⟩
      rw [mem_mgInternal_iff] at heS henot
      have hex : ∃ w, w ∈ G.endpoints e ∧ w ∉ S.erase x := by
        by_contra hall
        apply henot
        intro w hw
        by_contra hnw
        exact hall ⟨w, hw, hnw⟩
      rcases hex with ⟨w, hw, hwne⟩
      have hwx : w = x := by
        by_contra hne'
        exact hwne (Finset.mem_erase.2 ⟨hne', heS w hw⟩)
      subst hwx
      refine ⟨hw, ?_, ?_⟩
      · rintro rfl; exact hy1 (heS y₁ (by rw [he1]; simp))
      · rintro rfl; exact hy2 (heS y₂ (by rw [he2]; simp))
    have hle := Finset.card_le_card hdiff_sub
    have h12sub : ({e1, e2} : Finset (Fin G.edgeCount)) ⊆
        Finset.univ.filter (fun e => x ∈ G.endpoints e) := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp [he1, he2]
    have hcard : ((Finset.univ.filter (fun e => x ∈ G.endpoints e)) \ {e1, e2}).card = 1 := by
      rw [Finset.card_sdiff_of_subset h12sub, Finset.card_pair he12]
      have hd : (Finset.univ.filter (fun e => x ∈ G.endpoints e)).card = 3 := hcubic x
      omega
    omega
  have hsdiff : (mgInternal G S).card =
      (mgInternal G (S.erase x)).card + (mgInternal G S \ mgInternal G (S.erase x)).card := by
    rw [Finset.card_sdiff_of_subset hsub]
    have := Finset.card_le_card hsub
    omega
  omega

private lemma no_five_set_six_edges {n : ℕ} (G : CubicMultigraph n) (hsimp : mgSimple G ∅)
    (hcubic : mgCubic G) (he4 : mgEssentiallyFourEdgeConnected G) (hn : 8 ≤ n)
    {u v a b c : Fin n}
    (huv_ne : u ≠ v) (hua_ne : u ≠ a) (hub_ne : u ≠ b) (huc_ne : u ≠ c)
    (hva_ne : v ≠ a) (hvb_ne : v ≠ b) (hvc_ne : v ≠ c)
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (hbc_ne : b ≠ c)
    (huv : mgAdj G u v) (hua : mgAdj G u a) (hvb : mgAdj G v b) (hvc : mgAdj G v c)
    (hab : mgAdj G a b) (hac : mgAdj G a c) : False := by
  classical
  let S : Finset (Fin n) := {u, v, a, b, c}
  have hScard : S.card = 5 := by
    repeat (rw [Finset.card_insert_of_notMem]; swap; · simp [huv_ne, hua_ne, hub_ne, huc_ne, hva_ne, hvb_ne, hvc_ne, hab_ne, hac_ne, hbc_ne])
    simp
  rcases huv with ⟨e1, he1⟩
  rcases hua with ⟨e2, he2⟩
  rcases hvb with ⟨e3, he3⟩
  rcases hvc with ⟨e4, he4'⟩
  rcases hab with ⟨e5, he5⟩
  rcases hac with ⟨e6, he6⟩
  have hne_pair : ∀ {x₁ y₁ x₂ y₂ : Fin n} {p q : Fin G.edgeCount},
      G.endpoints p = s(x₁, y₁) → G.endpoints q = s(x₂, y₂) →
      s(x₁, y₁) ≠ s(x₂, y₂) → p ≠ q := by
    intro _ _ _ _ p q hp hq hne heq
    subst heq; rw [hp] at hq; exact hne hq
  have hpair_ne : ∀ {x₁ y₁ x₂ y₂ : Fin n},
      (x₁ ≠ x₂ ∨ y₁ ≠ y₂) → (x₁ ≠ y₂ ∨ y₁ ≠ x₂) → s(x₁, y₁) ≠ s(x₂, y₂) := by
    intro x₁ y₁ x₂ y₂ h1 h2 h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h1 with h | h <;> exact h rfl
    · rcases h2 with h | h <;> exact h rfl
  have h12 : e1 ≠ e2 := hne_pair he1 he2 (hpair_ne (Or.inr hva_ne) (Or.inl hua_ne))
  have h13 : e1 ≠ e3 := hne_pair he1 he3 (hpair_ne (Or.inl huv_ne) (Or.inl hub_ne))
  have h14 : e1 ≠ e4 := hne_pair he1 he4' (hpair_ne (Or.inl huv_ne) (Or.inl huc_ne))
  have h15 : e1 ≠ e5 := hne_pair he1 he5 (hpair_ne (Or.inl hua_ne) (Or.inl hub_ne))
  have h16 : e1 ≠ e6 := hne_pair he1 he6 (hpair_ne (Or.inl hua_ne) (Or.inl huc_ne))
  have h23 : e2 ≠ e3 := hne_pair he2 he3 (hpair_ne (Or.inl huv_ne) (Or.inl hub_ne))
  have h24 : e2 ≠ e4 := hne_pair he2 he4' (hpair_ne (Or.inl huv_ne) (Or.inl huc_ne))
  have h25 : e2 ≠ e5 := hne_pair he2 he5 (hpair_ne (Or.inl hua_ne) (Or.inl hub_ne))
  have h26 : e2 ≠ e6 := hne_pair he2 he6 (hpair_ne (Or.inl hua_ne) (Or.inl huc_ne))
  have h34 : e3 ≠ e4 := hne_pair he3 he4' (hpair_ne (Or.inr hbc_ne) (Or.inl hvc_ne))
  have h35 : e3 ≠ e5 := hne_pair he3 he5 (hpair_ne (Or.inl hva_ne) (Or.inl hvb_ne))
  have h36 : e3 ≠ e6 := hne_pair he3 he6 (hpair_ne (Or.inl hva_ne) (Or.inl hvc_ne))
  have h45 : e4 ≠ e5 := hne_pair he4' he5 (hpair_ne (Or.inl hva_ne) (Or.inl hvb_ne))
  have h46 : e4 ≠ e6 := hne_pair he4' he6 (hpair_ne (Or.inl hva_ne) (Or.inl hvc_ne))
  have h56 : e5 ≠ e6 := hne_pair he5 he6 (hpair_ne (Or.inr hbc_ne) (Or.inl hac_ne))
  have hsub : ({e1, e2, e3, e4, e5, e6} : Finset (Fin G.edgeCount)) ⊆ mgInternal G S := by
    intro e he
    rw [mem_mgInternal_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · intro w hw; rw [he1, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [S]
    · intro w hw; rw [he2, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [S]
    · intro w hw; rw [he3, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [S]
    · intro w hw; rw [he4', Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [S]
    · intro w hw; rw [he5, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [S]
    · intro w hw; rw [he6, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [S]
  have hint6 : 6 ≤ (mgInternal G S).card := by
    have hc : ({e1, e2, e3, e4, e5, e6} : Finset (Fin G.edgeCount)).card = 6 := by
      repeat (rw [Finset.card_insert_of_notMem]; swap; · simp [h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56])
      simp
    rw [← hc]
    exact Finset.card_le_card hsub
  have hbal := cut_add_two_internal G hsimp hcubic S
  have h4 := he4.2 S (by omega) (by omega)
  omega

private def HasBadCut {n : ℕ} (G : CubicMultigraph n) (u v a b c d : Fin n) : Prop :=
  ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card + 2 ≤ n ∧ (mgCut G S).card = 4 ∧
    u ∈ S ∧ v ∈ S ∧ a ∈ S ∧ b ∈ S ∧ c ∉ S ∧ d ∉ S

private lemma not_both_bad_cuts_core {n : ℕ} (G : CubicMultigraph n) (hsimp : mgSimple G ∅)
    (hcubic : mgCubic G) (he4 : mgEssentiallyFourEdgeConnected G) (hn : 8 ≤ n)
    {u v u₁ u₂ v₁ v₂ : Fin n}
    (huv_ne : u ≠ v) (huu1_ne : u ≠ u₁) (huu2_ne : u ≠ u₂) (huv1_ne : u ≠ v₁) (huv2_ne : u ≠ v₂)
    (hvu1_ne : v ≠ u₁) (hvu2_ne : v ≠ u₂) (hvv1_ne : v ≠ v₁) (hvv2_ne : v ≠ v₂)
    (hu1u2_ne : u₁ ≠ u₂) (hu1v1_ne : u₁ ≠ v₁) (hu1v2_ne : u₁ ≠ v₂)
    (hu2v1_ne : u₂ ≠ v₁) (hu2v2_ne : u₂ ≠ v₂) (hv1v2_ne : v₁ ≠ v₂)
    (huv : mgAdj G u v) (huu1 : mgAdj G u u₁) (hvv1 : mgAdj G v v₁) (hvv2 : mgAdj G v v₂)
    (hA : HasBadCut G u v u₂ v₂ u₁ v₁) (hB : HasBadCut G u v u₂ v₁ u₁ v₂) : False := by
  classical
  rcases hA with ⟨A, hA1, hA2, hAcut, huA, hvA, hu2A, hv2A, hu1A, hv1A⟩
  rcases hB with ⟨B, hB1, hB2, hBcut, huB, hvB, hu2B, hv1B, hu1B, hv2B⟩
  have huAB : u ∈ A ∩ B := Finset.mem_inter.2 ⟨huA, huB⟩
  have hvAB : v ∈ A ∩ B := Finset.mem_inter.2 ⟨hvA, hvB⟩
  have hu2AB : u₂ ∈ A ∩ B := Finset.mem_inter.2 ⟨hu2A, hu2B⟩
  have hv2AB : v₂ ∉ A ∩ B := fun h => hv2B (Finset.mem_inter.1 h).2
  have hv1AB : v₁ ∉ A ∩ B := fun h => hv1A (Finset.mem_inter.1 h).1
  have hu1AB : u₁ ∉ A ∩ B := fun h => hu1A (Finset.mem_inter.1 h).1
  have hCsub : ({u, u₂} : Finset (Fin n)) ⊆ (A ∩ B).erase v := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_erase.2 ⟨huv_ne, huAB⟩
    · exact Finset.mem_erase.2 ⟨hvu2_ne.symm, hu2AB⟩
  have hC1 : 2 ≤ ((A ∩ B).erase v).card := by
    rw [← Finset.card_pair huu2_ne]; exact Finset.card_le_card hCsub
  have hAB_le : (A ∩ B).card ≤ n - 3 := by
    have hsub : ({u₁, v₁, v₂} : Finset (Fin n)) ⊆ (A ∩ B)ᶜ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [hu1A, hv1A, hv2B]
    have h3 : 3 ≤ (A ∩ B)ᶜ.card := by
      have hc : ({u₁, v₁, v₂} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hv1v2_ne]; simp [hu1v1_ne, hu1v2_ne]
      rw [← hc]; exact Finset.card_le_card hsub
    rw [Finset.card_compl, Fintype.card_fin] at h3; omega
  have hCer : ((A ∩ B).erase v).card + 2 ≤ n := by
    have := Finset.card_erase_le (s := A ∩ B) (a := v); omega
  have hCcut : 4 ≤ (mgCut G ((A ∩ B).erase v)).card := he4.2 _ hC1 hCer
  have hABcut5 : 5 ≤ (mgCut G (A ∩ B)).card := by
    have := cut_erase_of_two_out G hsimp hcubic (A ∩ B) hvAB hv1AB hv2AB hv1v2_ne hvv1 hvv2
    omega
  have hsub1 := cut_submod G A B
  have hAuB_cut3 : (mgCut G (A ∪ B)).card ≤ 3 := by omega
  have hAuB_pos : 1 ≤ (A ∪ B).card := Finset.one_le_card.2 ⟨u, Finset.mem_union_left _ huA⟩
  have hu1AuB : u₁ ∉ A ∪ B := by simp [hu1A, hu1B]
  have hAuB_lt : (A ∪ B).card < n := by
    have hlt : (A ∪ B).card < (Finset.univ : Finset (Fin n)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => hu1AuB (by rw [h]; simp)⟩)
    simpa using hlt
  have hAuB_ge5 : 5 ≤ (A ∪ B).card := by
    have hsub : ({u, v, u₂, v₁, v₂} : Finset (Fin n)) ⊆ A ∪ B := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ huA
      · exact Finset.mem_union_left _ hvA
      · exact Finset.mem_union_left _ hu2A
      · exact Finset.mem_union_right _ hv1B
      · exact Finset.mem_union_left _ hv2A
    have hc : ({u, v, u₂, v₁, v₂} : Finset (Fin n)).card = 5 := by
      repeat (rw [Finset.card_insert_of_notMem]; swap; · simp [huv_ne, huu2_ne, huv1_ne, huv2_ne, hvu2_ne, hvv1_ne, hvv2_ne, hu2v1_ne, hu2v2_ne, hv1v2_ne])
      simp
    rw [← hc]; exact Finset.card_le_card hsub
  have hAuB_card : (A ∪ B).card = n - 1 := by
    rcases card_eq_one_or_sub_one_of_cut_le_three G he4 (A ∪ B) hAuB_pos hAuB_lt hAuB_cut3 with h | h
    · omega
    · exact h
  have hAuBc : (A ∪ B)ᶜ = {u₁} := by
    have hcard : (A ∪ B)ᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin]; omega
    exact Finset.card_eq_one.1 hcard |>.elim fun x hx => by
      have hu1mem : u₁ ∈ (A ∪ B)ᶜ := Finset.mem_compl.2 hu1AuB
      rw [hx, Finset.mem_singleton] at hu1mem
      subst hu1mem; exact hx
  have hcross1 : 1 ≤ (mgCrossBetween G (A ∩ B) (A ∪ B)ᶜ).card := by
    rcases huu1 with ⟨e, he⟩
    apply Finset.one_le_card.2
    refine ⟨e, ?_⟩
    simp only [mgCrossBetween, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨u, u₁, he, huAB, Finset.mem_compl.2 hu1AuB⟩
  have hsub2 := cut_submod_diff G A B
  have hv2AmB : v₂ ∈ A \ B := Finset.mem_sdiff.2 ⟨hv2A, hv2B⟩
  have hv1BmA : v₁ ∈ B \ A := Finset.mem_sdiff.2 ⟨hv1B, hv1A⟩
  have hAmB_pos : 1 ≤ (A \ B).card := Finset.one_le_card.2 ⟨v₂, hv2AmB⟩
  have hBmA_pos : 1 ≤ (B \ A).card := Finset.one_le_card.2 ⟨v₁, hv1BmA⟩
  have hAmB_lt : (A \ B).card < n := by
    have hlt : (A \ B).card < (Finset.univ : Finset (Fin n)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => by
        have : u ∈ A \ B := by rw [h]; simp
        exact (Finset.mem_sdiff.1 this).2 huB⟩)
    simpa using hlt
  have hBmA_lt : (B \ A).card < n := by
    have hlt : (B \ A).card < (Finset.univ : Finset (Fin n)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => by
        have : u ∈ B \ A := by rw [h]; simp
        exact (Finset.mem_sdiff.1 this).2 huA⟩)
    simpa using hlt
  have hAmB_ge3 := three_le_cut_of_edgeConnected3 G he4.1 (A \ B) hAmB_pos hAmB_lt
  have hBmA_ge3 := three_le_cut_of_edgeConnected3 G he4.1 (B \ A) hBmA_pos hBmA_lt
  have hAmB_eq3 : (mgCut G (A \ B)).card ≤ 3 := by omega
  have hBmA_eq3 : (mgCut G (B \ A)).card ≤ 3 := by omega
  have hAmB_card1 : (A \ B).card = 1 := by
    have hle : (A \ B).card ≤ n - 2 := by
      have : A \ B ⊆ A := Finset.sdiff_subset
      have := Finset.card_le_card this; omega
    rcases card_eq_one_or_sub_one_of_cut_le_three G he4 (A \ B) hAmB_pos hAmB_lt hAmB_eq3 with h | h
    · exact h
    · omega
  have hBmA_card1 : (B \ A).card = 1 := by
    have hle : (B \ A).card ≤ n - 2 := by
      have : B \ A ⊆ B := Finset.sdiff_subset
      have := Finset.card_le_card this; omega
    rcases card_eq_one_or_sub_one_of_cut_le_three G he4 (B \ A) hBmA_pos hBmA_lt hBmA_eq3 with h | h
    · exact h
    · omega
  have hAmB_eq : A \ B = {v₂} := Finset.card_eq_one.1 hAmB_card1 |>.elim fun x hx => by
    have hm := hv2AmB; rw [hx, Finset.mem_singleton] at hm; subst hm; exact hx
  have hBmA_eq : B \ A = {v₁} := Finset.card_eq_one.1 hBmA_card1 |>.elim fun x hx => by
    have hm := hv1BmA; rw [hx, Finset.mem_singleton] at hm; subst hm; exact hx
  have hAc : Aᶜ = {u₁, v₁} := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hxA
      by_cases hxB : x ∈ B
      · have : x ∈ B \ A := Finset.mem_sdiff.2 ⟨hxB, hxA⟩
        rw [hBmA_eq, Finset.mem_singleton] at this; exact Or.inr this
      · have : x ∈ (A ∪ B)ᶜ := Finset.mem_compl.2 (by simp [hxA, hxB])
        rw [hAuBc, Finset.mem_singleton] at this; exact Or.inl this
    · rintro (rfl | rfl) <;> assumption
  have hBc : Bᶜ = {u₁, v₂} := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hxB
      by_cases hxA : x ∈ A
      · have : x ∈ A \ B := Finset.mem_sdiff.2 ⟨hxA, hxB⟩
        rw [hAmB_eq, Finset.mem_singleton] at this; exact Or.inr this
      · have : x ∈ (A ∪ B)ᶜ := Finset.mem_compl.2 (by simp [hxA, hxB])
        rw [hAuBc, Finset.mem_singleton] at this; exact Or.inl this
    · rintro (rfl | rfl) <;> assumption
  have hu1v1 : mgAdj G u₁ v₁ := by
    rw [← cut_pair_eq_four_iff G hsimp hcubic hu1v1_ne, ← hAc, mgCut_compl]
    exact hAcut
  have hu1v2 : mgAdj G u₁ v₂ := by
    rw [← cut_pair_eq_four_iff G hsimp hcubic hu1v2_ne, ← hBc, mgCut_compl]
    exact hBcut
  exact no_five_set_six_edges G hsimp hcubic he4 hn
    huv_ne huu1_ne huv1_ne huv2_ne hvu1_ne hvv1_ne hvv2_ne hu1v1_ne hu1v2_ne hv1v2_ne
    huv huu1 hvv1 hvv2 hu1v1 hu1v2

private lemma cubic_other_two_edges {n : ℕ} (G : CubicMultigraph n) (hsimp : mgSimple G ∅)
    (hcubic : mgCubic G) {x y₀ : Fin n} {e₀ : Fin G.edgeCount}
    (he₀ : G.endpoints e₀ = s(x, y₀)) :
    ∃ (e₁ e₂ : Fin G.edgeCount) (y₁ y₂ : Fin n),
      G.endpoints e₁ = s(x, y₁) ∧ G.endpoints e₂ = s(x, y₂) ∧
      e₀ ≠ e₁ ∧ e₀ ≠ e₂ ∧ e₁ ≠ e₂ ∧
      x ≠ y₀ ∧ x ≠ y₁ ∧ x ≠ y₂ ∧ y₀ ≠ y₁ ∧ y₀ ≠ y₂ ∧ y₁ ≠ y₂ ∧
      ∀ e : Fin G.edgeCount, x ∈ G.endpoints e ↔ e = e₀ ∨ e = e₁ ∨ e = e₂ := by
  classical
  let inc : Finset (Fin G.edgeCount) := Finset.univ.filter (fun e => x ∈ G.endpoints e)
  have hinc3 : inc.card = 3 := hcubic x
  have he0mem : e₀ ∈ inc := by simp [inc, he₀]
  have hrem2 : (inc.erase e₀).card = 2 := by
    rw [Finset.card_erase_of_mem he0mem, hinc3]
  rcases Finset.card_eq_two.1 hrem2 with ⟨e₁, e₂, he12, heq⟩
  have he1mem : e₁ ∈ inc.erase e₀ := by rw [heq]; simp
  have he2mem : e₂ ∈ inc.erase e₀ := by rw [heq]; simp
  have he01 : e₀ ≠ e₁ := (Finset.mem_erase.1 he1mem).1.symm
  have he02 : e₀ ≠ e₂ := (Finset.mem_erase.1 he2mem).1.symm
  have hx1 : x ∈ G.endpoints e₁ := (Finset.mem_filter.1 (Finset.mem_erase.1 he1mem).2).2
  have hx2 : x ∈ G.endpoints e₂ := (Finset.mem_filter.1 (Finset.mem_erase.1 he2mem).2).2
  have hget : ∀ {e : Fin G.edgeCount}, x ∈ G.endpoints e → ∃ y, G.endpoints e = s(x, y) := by
    intro e hx
    rcases sym2_exists_eq (G.endpoints e) with ⟨a, b, hab⟩
    rw [hab, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨b, hab⟩
    · exact ⟨a, by rw [hab, Sym2.eq_swap]⟩
  rcases hget hx1 with ⟨y₁, hy₁⟩
  rcases hget hx2 with ⟨y₂, hy₂⟩
  have hxy0 : x ≠ y₀ := endpoints_ne_of_simple G hsimp he₀
  have hxy1 : x ≠ y₁ := endpoints_ne_of_simple G hsimp hy₁
  have hxy2 : x ≠ y₂ := endpoints_ne_of_simple G hsimp hy₂
  have hy01 : y₀ ≠ y₁ := by
    rintro rfl; exact he01 (mgSimple_inj G hsimp (by rw [he₀, hy₁]))
  have hy02 : y₀ ≠ y₂ := by
    rintro rfl; exact he02 (mgSimple_inj G hsimp (by rw [he₀, hy₂]))
  have hy12 : y₁ ≠ y₂ := by
    rintro rfl; exact he12 (mgSimple_inj G hsimp (by rw [hy₁, hy₂]))
  refine ⟨e₁, e₂, y₁, y₂, hy₁, hy₂, he01, he02, he12, hxy0, hxy1, hxy2, hy01, hy02, hy12, ?_⟩
  intro e
  constructor
  · intro hxe
    have hmem : e ∈ inc := Finset.mem_filter.2 ⟨Finset.mem_univ _, hxe⟩
    by_cases h0 : e = e₀
    · exact Or.inl h0
    · have : e ∈ inc.erase e₀ := Finset.mem_erase.2 ⟨h0, hmem⟩
      rw [heq, Finset.mem_insert, Finset.mem_singleton] at this
      exact Or.inr this
  · rintro (rfl | rfl | rfl)
    · rw [he₀]; simp
    · rw [hy₁]; simp
    · rw [hy₂]; simp

private lemma cubic_third_edge {n : ℕ} (G : CubicMultigraph n) (hsimp : mgSimple G ∅)
    (hcubic : mgCubic G) {x y₀ y₁ : Fin n} {e₀ e₁ : Fin G.edgeCount}
    (he₀ : G.endpoints e₀ = s(x, y₀)) (he₁ : G.endpoints e₁ = s(x, y₁)) (he01 : e₀ ≠ e₁) :
    ∃ (e₂ : Fin G.edgeCount) (y₂ : Fin n),
      G.endpoints e₂ = s(x, y₂) ∧ e₂ ≠ e₀ ∧ e₂ ≠ e₁ ∧
      x ≠ y₂ ∧ y₀ ≠ y₂ ∧ y₁ ≠ y₂ ∧
      ∀ e : Fin G.edgeCount, x ∈ G.endpoints e ↔ e = e₀ ∨ e = e₁ ∨ e = e₂ := by
  rcases cubic_other_two_edges G hsimp hcubic he₀ with
    ⟨ea, eb, ya, yb, hea, heb, h0a, h0b, hab, hxy0, hxya, hxyb, hy0a, hy0b, hyab, hall⟩
  have h1mem : x ∈ G.endpoints e₁ := by rw [he₁]; simp
  rcases (hall e₁).1 h1mem with rfl | rfl | rfl
  · exact absurd rfl he01
  · have hy1a : y₁ = ya := by
      rw [he₁] at hea; rw [Sym2.eq_iff] at hea
      rcases hea with ⟨_, h⟩ | ⟨h, _⟩; exact h; exact absurd h hxya
    subst hy1a
    exact ⟨eb, yb, heb, h0b.symm, hab.symm, hxyb, hy0b, hyab, hall⟩
  · have hy1b : y₁ = yb := by
      rw [he₁] at heb; rw [Sym2.eq_iff] at heb
      rcases heb with ⟨_, h⟩ | ⟨h, _⟩; exact h; exact absurd h hxyb
    subst hy1b
    refine ⟨ea, ya, hea, h0a.symm, hab, hxya, hy0a, hyab.symm, ?_⟩
    intro e; rw [hall e]; tauto

private lemma retainedDegree_of_pair {n : ℕ} (G : CubicMultigraph n) (hcubic : mgCubic G)
    {e₁ e₃ : Fin G.edgeCount} {u u₁ v v₁ : Fin n}
    (he₁ : G.endpoints e₁ = s(u, u₁)) (he₃ : G.endpoints e₃ = s(v, v₁))
    (huv : u ≠ v) (huu1 : u ≠ u₁) (huv1 : u ≠ v₁) (hvu1 : v ≠ u₁) (hvv1 : v ≠ v₁) (hu1v1 : u₁ ≠ v₁) :
    (∀ w : Fin n, w ∈ ({u, v, u₁, v₁} : Finset (Fin n)) → mgRetainedDegree G {e₁, e₃} w = 2) ∧
    (∀ w : Fin n, w ∉ ({u, v, u₁, v₁} : Finset (Fin n)) → mgRetainedDegree G {e₁, e₃} w = 3) := by
  classical
  have hret : ∀ w : Fin n, mgRetainedDegree G {e₁, e₃} w =
      mgDegree G w - (({e₁, e₃} : Finset (Fin G.edgeCount)).filter (fun e => w ∈ G.endpoints e)).card := by
    intro w
    simp only [mgRetainedDegree, mgDegree]
    have hsplit : Finset.univ.filter (fun e => e ∉ ({e₁, e₃} : Finset (Fin G.edgeCount)) ∧ w ∈ G.endpoints e) =
        (Finset.univ.filter (fun e => w ∈ G.endpoints e)) \
          (({e₁, e₃} : Finset (Fin G.edgeCount)).filter (fun e => w ∈ G.endpoints e)) := by
      ext e; simp; tauto
    rw [hsplit, Finset.card_sdiff_of_subset]
    intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he.2
  have he13 : e₁ ≠ e₃ := by
    intro h; subst h; rw [he₁] at he₃; rw [Sym2.eq_iff] at he₃
    rcases he₃ with ⟨h, _⟩ | ⟨h, _⟩; exact huv h; exact huv1 h
  constructor
  · intro w hw
    rw [hret w, hcubic w]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    have hcard1 : (({e₁, e₃} : Finset (Fin G.edgeCount)).filter (fun e => w ∈ G.endpoints e)).card = 1 := by
      rcases hw with rfl | rfl | rfl | rfl
      · have : ({e₁, e₃} : Finset (Fin G.edgeCount)).filter (fun e => w ∈ G.endpoints e) = {e₁} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, h⟩; rfl; rw [he₃, Sym2.mem_iff] at h; rcases h with h | h; exact absurd h huv; exact absurd h huv1
          · rintro rfl; exact ⟨Or.inl rfl, by rw [he₁]; simp⟩
        rw [this, Finset.card_singleton]
      · have : ({e₁, e₃} : Finset (Fin G.edgeCount)).filter (fun e => w ∈ G.endpoints e) = {e₃} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, h⟩; rw [he₁, Sym2.mem_iff] at h; rcases h with h | h; exact absurd h.symm huv; exact absurd h hvu1; rfl
          · rintro rfl; exact ⟨Or.inr rfl, by rw [he₃]; simp⟩
        rw [this, Finset.card_singleton]
      · have : ({e₁, e₃} : Finset (Fin G.edgeCount)).filter (fun e => w ∈ G.endpoints e) = {e₁} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, h⟩; rfl; rw [he₃, Sym2.mem_iff] at h; rcases h with h | h; exact absurd h.symm hvu1; exact absurd h hu1v1
          · rintro rfl; exact ⟨Or.inl rfl, by rw [he₁]; simp⟩
        rw [this, Finset.card_singleton]
      · have : ({e₁, e₃} : Finset (Fin G.edgeCount)).filter (fun e => w ∈ G.endpoints e) = {e₃} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, h⟩; rw [he₁, Sym2.mem_iff] at h; rcases h with h | h; exact absurd h.symm huv1; exact absurd h.symm hu1v1; rfl
          · rintro rfl; exact ⟨Or.inr rfl, by rw [he₃]; simp⟩
        rw [this, Finset.card_singleton]
    omega
  · intro w hw
    rw [hret w, hcubic w]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    rcases hw with ⟨hwu, hwv, hwu1, hwv1⟩
    have hcard0 : (({e₁, e₃} : Finset (Fin G.edgeCount)).filter (fun e => w ∈ G.endpoints e)) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) h
      · rw [he₁, Sym2.mem_iff] at h; rcases h with rfl | rfl <;> contradiction
      · rw [he₃, Sym2.mem_iff] at h; rcases h with rfl | rfl <;> contradiction
    rw [hcard0, Finset.card_empty]

private def mkRoute1 {n : ℕ} (G : CubicMultigraph n) (e : Fin G.edgeCount) (a b : Fin n)
    (h : G.endpoints e = s(a, b)) : MultigraphRoute G where
  length := 1
  positive := by omega
  vertex := fun i => if i.val = 0 then a else b
  edge := fun _ => e
  follows := fun i => by
    have hi : i.val = 0 := by omega
    simp [hi, h]

private def mkRoute2 {n : ℕ} (G : CubicMultigraph n) (e1 e2 : Fin G.edgeCount) (a x b : Fin n)
    (h1 : G.endpoints e1 = s(a, x)) (h2 : G.endpoints e2 = s(x, b)) : MultigraphRoute G where
  length := 2
  positive := by omega
  vertex := fun i => if i.val = 0 then a else if i.val = 1 then x else b
  edge := fun i => if i.val = 0 then e1 else e2
  follows := fun i => by
    fin_cases i
    · simpa using h1
    · simpa using h2

private def mkRoute3 {n : ℕ} (G : CubicMultigraph n) (e1 e2 e3 : Fin G.edgeCount) (a x y b : Fin n)
    (h1 : G.endpoints e1 = s(a, x)) (h2 : G.endpoints e2 = s(x, y)) (h3 : G.endpoints e3 = s(y, b)) :
    MultigraphRoute G where
  length := 3
  positive := by omega
  vertex := fun i => if i.val = 0 then a else if i.val = 1 then x else if i.val = 2 then y else b
  edge := fun i => if i.val = 0 then e1 else if i.val = 1 then e2 else e3
  follows := fun i => by
    fin_cases i
    · simpa using h1
    · simpa using h2
    · simpa using h3

private lemma mgCubic_of_reduction {n m : ℕ} {G : CubicMultigraph n}
    {D : Finset (Fin G.edgeCount)} {H : CubicMultigraph m}
    (red : DegreeTwoReduction G D H)
    (hno_loop : ∀ e : Fin H.edgeCount, ¬ (H.endpoints e).IsDiag) :
    mgCubic H := by
  classical
  intro v
  let w : Fin n := (red.retainedVertex v).val
  have hw3 : mgRetainedDegree G D w = 3 := (red.retainedVertex v).property
  rw [mgDegree, ← hw3, mgRetainedDegree]
  -- Bijection between {j : Fin H.edgeCount | v ∈ H.endpoints j} and {e : Fin G.edgeCount | e ∉ D ∧ w ∈ G.endpoints e}
  -- Forward map: given j with v ∈ H.endpoints j, w is either vertex 0 or vertex last of route j (and not both since no loop)
  have hmap : ∀ j : Fin H.edgeCount, v ∈ H.endpoints j →
      (w = (red.route j).vertex 0 ∧ w ≠ (red.route j).vertex (Fin.last (red.route j).length)) ∨
      (w = (red.route j).vertex (Fin.last (red.route j).length) ∧ w ≠ (red.route j).vertex 0) := by
    intro j hvj
    have hdiag : (red.route j).vertex 0 ≠ (red.route j).vertex (Fin.last (red.route j).length) := by
      intro heq
      apply hno_loop j
      rcases sym2_exists_eq (H.endpoints j) with ⟨a, b, hab⟩
      have hagree := red.endpointsAgree j
      rw [hab] at hagree; simp only [Sym2.map_mk] at hagree
      rw [Sym2.eq_iff] at hagree
      have hab_eq : a = b := by
        apply red.retainedVertex.injective
        apply Subtype.ext
        rcases hagree with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, heq]
        · rw [h1, h2, heq]
      rw [hab, hab_eq]; exact rfl
    have hmem : w ∈ Sym2.map (fun x => (red.retainedVertex x).val) (H.endpoints j) :=
      Sym2.mem_map.2 ⟨v, hvj, rfl⟩
    rw [red.endpointsAgree j, Sym2.mem_iff] at hmem
    rcases hmem with h0 | hlast
    · exact Or.inl ⟨h0, h0 ▸ hdiag⟩
    · exact Or.inr ⟨hlast, hlast ▸ hdiag.symm⟩
  -- Define the forward function f : Fin H.edgeCount -> Fin G.edgeCount
  let toG : Fin H.edgeCount → Fin G.edgeCount := fun j =>
    if w = (red.route j).vertex 0 then
      (red.route j).edge ⟨0, (red.route j).positive⟩
    else
      (red.route j).edge ⟨(red.route j).length - 1, by have := (red.route j).positive; omega⟩
  apply Finset.card_bij (fun j _ => toG j)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hmap j hj with ⟨h0, _⟩ | ⟨hlast, hne0⟩
    · simp only [toG, if_pos h0]
      refine ⟨red.usesRetainedEdges j _, ?_⟩
      rw [(red.route j).follows ⟨0, (red.route j).positive⟩, Sym2.mem_iff]
      exact Or.inl h0
    · simp only [toG, if_neg hne0]
      refine ⟨red.usesRetainedEdges j _, ?_⟩
      have hpos := (red.route j).positive
      rw [(red.route j).follows ⟨(red.route j).length - 1, by omega⟩, Sym2.mem_iff]
      right
      have hidx : (⟨(red.route j).length - 1, by omega⟩ : Fin (red.route j).length).succ =
          Fin.last (red.route j).length := by
        apply Fin.ext; simp; omega
      rw [hidx]; exact hlast
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    have hnotD : toG j₁ ∉ D := by
      dsimp only [toG]; split_ifs <;> exact red.usesRetainedEdges j₁ _
    rcases red.partition (toG j₁) hnotD with ⟨pos, _, huniq⟩
    have hpos1 : (⟨j₁, if h : w = (red.route j₁).vertex 0 then ⟨0, (red.route j₁).positive⟩
        else ⟨(red.route j₁).length - 1, by have := (red.route j₁).positive; omega⟩⟩ :
        Σ j : Fin H.edgeCount, Fin (red.route j).length) = pos := by
      apply huniq; dsimp only [toG]; split_ifs <;> rfl
    have hpos2 : (⟨j₂, if h : w = (red.route j₂).vertex 0 then ⟨0, (red.route j₂).positive⟩
        else ⟨(red.route j₂).length - 1, by have := (red.route j₂).positive; omega⟩⟩ :
        Σ j : Fin H.edgeCount, Fin (red.route j).length) = pos := by
      apply huniq; rw [heq]; dsimp only [toG]; split_ifs <;> rfl
    have heqpos := hpos1.trans hpos2.symm
    exact congrArg Sigma.fst heqpos
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨heD, hwe⟩
    rcases red.partition e heD with ⟨⟨j, i⟩, hji, _⟩
    have hfol := (red.route j).follows i
    rw [hji] at hfol
    rw [hfol, Sym2.mem_iff] at hwe
    have hnotint : ∀ k : Fin ((red.route j).length + 1),
        (red.route j).vertex k = w → k.val = 0 ∨ k.val = (red.route j).length := by
      intro k hk
      by_contra h
      push_neg at h
      have h2 := red.internalDegree j k h.1 h.2
      rw [hk] at h2
      omega
    have hmemH : v ∈ H.endpoints j := by
      have hwmem : w ∈ Sym2.map (fun x => (red.retainedVertex x).val) (H.endpoints j) := by
        rw [red.endpointsAgree j, Sym2.mem_iff]
        rcases hwe with hw0 | hw1
        · rcases hnotint i.castSucc hw0.symm with h0 | hlast
          · left; rw [hw0]; congr 1; exact Fin.ext h0
          · exact absurd hlast (by have := i.isLt; simp; omega)
        · rcases hnotint i.succ hw1.symm with h0 | hlast
          · exact absurd h0 (by simp)
          · right; rw [hw1]; congr 1; exact Fin.ext hlast
      rcases Sym2.mem_map.1 hwmem with ⟨v', hv', hv'eq⟩
      have : v' = v := red.retainedVertex.injective (Subtype.ext hv'eq)
      rwa [← this]
    refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmemH⟩, ?_⟩
    rcases hmap j hmemH with ⟨h0, hnelast⟩ | ⟨hlast, hne0⟩
    · simp only [toG, if_pos h0]
      rcases hwe with hwc | hws
      · rcases hnotint i.castSucc hwc.symm with hi0 | hilast
        · have hi_eq : i = ⟨0, (red.route j).positive⟩ := Fin.ext hi0
          rw [← hi_eq, hji]
        · exact absurd hilast (by have := i.isLt; simp; omega)
      · rcases hnotint i.succ hws.symm with hi0 | hilast
        · exact absurd hi0 (by simp)
        · have : w = (red.route j).vertex (Fin.last (red.route j).length) := by
            rw [hws]; congr 1; exact Fin.ext hilast
          exact absurd this hnelast
    · simp only [toG, if_neg hne0]
      rcases hwe with hwc | hws
      · rcases hnotint i.castSucc hwc.symm with hi0 | hilast
        · have : w = (red.route j).vertex 0 := by rw [hwc]; congr 1; exact Fin.ext hi0
          exact absurd this hne0
        · exact absurd hilast (by have := i.isLt; simp; omega)
      · rcases hnotint i.succ hws.symm with hi0 | hilast
        · exact absurd hi0 (by simp)
        · have hi_eq : i = ⟨(red.route j).length - 1, by have := (red.route j).positive; omega⟩ := by
            apply Fin.ext; simp at hilast ⊢; omega
          rw [← hi_eq, hji]

private lemma card_retainedVertex_eq {n : ℕ} (G : CubicMultigraph n) (hcubic : mgCubic G) (hn : 8 ≤ n)
    {e₁ e₃ : Fin G.edgeCount} {u u₁ v v₁ : Fin n}
    (he₁ : G.endpoints e₁ = s(u, u₁)) (he₃ : G.endpoints e₃ = s(v, v₁))
    (huv : u ≠ v) (huu1 : u ≠ u₁) (huv1 : u ≠ v₁) (hvu1 : v ≠ u₁) (hvv1 : v ≠ v₁) (hu1v1 : u₁ ≠ v₁) :
    Fintype.card {w : Fin n // mgRetainedDegree G {e₁, e₃} w = 3} = n - 4 := by
  classical
  have hret := retainedDegree_of_pair G hcubic he₁ he₃ huv huu1 huv1 hvu1 hvv1 hu1v1
  rw [Fintype.card_subtype]
  have hfilt : Finset.univ.filter (fun w : Fin n => mgRetainedDegree G {e₁, e₃} w = 3) =
      ({u, v, u₁, v₁} : Finset (Fin n))ᶜ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    constructor
    · intro h3 hmem
      have h2 := hret.1 w hmem
      omega
    · intro hnot
      exact hret.2 w hnot
  rw [hfilt, Finset.card_compl, Fintype.card_fin]
  have h4 : ({u, v, u₁, v₁} : Finset (Fin n)).card = 4 := by
    repeat (rw [Finset.card_insert_of_notMem]; swap; · simp [huv, huu1, huv1, hvu1, hvv1, hu1v1])
    simp
  rw [h4]

private lemma case1_partition {n : ℕ} (G : CubicMultigraph n)
    {H : CubicMultigraph (n - 4)}
    {f e₁ e₂ e₃ e₄ ea₁ eb₁ ea₂ eb₂ : Fin G.edgeCount}
    {u v u₁ u₂ v₁ v₂ a₁ b₁ a₂ b₂ : Fin n}
    (hf : G.endpoints f = s(u, v))
    (he₂ : G.endpoints e₂ = s(u, u₂)) (he₄ : G.endpoints e₄ = s(v, v₂))
    (hea₁ : G.endpoints ea₁ = s(u₁, a₁)) (heb₁ : G.endpoints eb₁ = s(u₁, b₁))
    (hea₂ : G.endpoints ea₂ = s(v₁, a₂)) (heb₂ : G.endpoints eb₂ = s(v₁, b₂))
    (hf_ne_e2 : f ≠ e₂) (hf_ne_e4 : f ≠ e₄) (he2_ne_e4 : e₂ ≠ e₄)
    (hea1_ne_f : ea₁ ≠ f) (heb1_ne_f : eb₁ ≠ f) (hea2_ne_f : ea₂ ≠ f) (heb2_ne_f : eb₂ ≠ f)
    (hea1_ne_e2 : ea₁ ≠ e₂) (heb1_ne_e2 : eb₁ ≠ e₂) (hea2_ne_e2 : ea₂ ≠ e₂) (heb2_ne_e2 : eb₂ ≠ e₂)
    (hea1_ne_e4 : ea₁ ≠ e₄) (heb1_ne_e4 : eb₁ ≠ e₄) (hea2_ne_e4 : ea₂ ≠ e₄) (heb2_ne_e4 : eb₂ ≠ e₄)
    (hea1b1 : ea₁ ≠ eb₁) (hea2b2 : ea₂ ≠ eb₂)
    (hea1_ne_ea2 : ea₁ ≠ ea₂) (hea1_ne_eb2 : ea₁ ≠ eb₂) (heb1_ne_ea2 : eb₁ ≠ ea₂) (heb1_ne_eb2 : eb₁ ≠ eb₂)
    (eE : Fin H.edgeCount ≃ {e : Fin G.edgeCount // e ∈ Finset.univ.filter (fun e => e ∉ ({e₁, e₃, f, e₂, e₄, ea₁, eb₁, ea₂, eb₂} : Finset (Fin G.edgeCount)))} ⊕ Fin 3)
    (ordPair : {e : Fin G.edgeCount // e ∈ Finset.univ.filter (fun e => e ∉ ({e₁, e₃, f, e₂, e₄, ea₁, eb₁, ea₂, eb₂} : Finset (Fin G.edgeCount)))} → Fin n × Fin n)
    (hordPair : ∀ e, G.endpoints e.val = s((ordPair e).1, (ordPair e).2))
    (H_route : Fin H.edgeCount → MultigraphRoute G)
    (hroute_inl : ∀ e, H_route (eE.symm (Sum.inl e)) = mkRoute1 G e.val (ordPair e).1 (ordPair e).2 (hordPair e))
    (hroute_0 : H_route (eE.symm (Sum.inr ⟨0, by decide⟩)) = mkRoute3 G e₂ f e₄ u₂ u v v₂ (by rw [he₂, Sym2.eq_swap]) hf he₄)
    (hroute_1 : H_route (eE.symm (Sum.inr ⟨1, by decide⟩)) = mkRoute2 G ea₁ eb₁ a₁ u₁ b₁ (by rw [hea₁, Sym2.eq_swap]) heb₁)
    (hroute_2 : H_route (eE.symm (Sum.inr ⟨2, by decide⟩)) = mkRoute2 G ea₂ eb₂ a₂ v₁ b₂ (by rw [hea₂, Sym2.eq_swap]) heb₂) :
    ∀ e ∉ ({e₁, e₃} : Finset (Fin G.edgeCount)),
      ∃! position : Σ j : Fin H.edgeCount, Fin (H_route j).length, (H_route position.1).edge position.2 = e := by
  classical
  let spec : Finset (Fin G.edgeCount) := {e₁, e₃, f, e₂, e₄, ea₁, eb₁, ea₂, eb₂}
  let E_ord : Finset (Fin G.edgeCount) := Finset.univ.filter (fun e => e ∉ spec)
  intro e heD
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at heD
  have hpos_eq : ∀ (j : Fin H.edgeCount) (i : Fin (H_route j).length) (e' : Fin G.edgeCount),
      (H_route j).edge i = e' →
      (∃ e0 : {x // x ∈ E_ord}, eE j = Sum.inl e0 ∧ e' = e0.val) ∨
      (eE j = Sum.inr 0 ∧ (e' = e₂ ∨ e' = f ∨ e' = e₄)) ∨
      (eE j = Sum.inr 1 ∧ (e' = ea₁ ∨ e' = eb₁)) ∨
      (eE j = Sum.inr 2 ∧ (e' = ea₂ ∨ e' = eb₂)) := by
    intro j
    obtain ⟨s, rfl⟩ : ∃ s, j = eE.symm s := ⟨eE j, (eE.symm_apply_apply j).symm⟩
    rcases s with e0 | k
    · rw [hroute_inl]; intro i e' hje
      simp only [mkRoute1] at hje
      exact Or.inl ⟨e0, by simp, hje.symm⟩
    · fin_cases k <;> dsimp only
      · rw [hroute_0]; intro i e' hje
        right; left; refine ⟨by simp, ?_⟩
        fin_cases i <;> simp [mkRoute3] at hje <;> simp [hje]
      · rw [hroute_1]; intro i e' hje
        right; right; left; refine ⟨by simp, ?_⟩
        fin_cases i <;> simp [mkRoute2] at hje <;> simp [hje]
      · rw [hroute_2]; intro i e' hje
        right; right; right; refine ⟨by simp, ?_⟩
        fin_cases i <;> simp [mkRoute2] at hje <;> simp [hje]
  by_cases hord : e ∈ E_ord
  · refine ⟨⟨eE.symm (Sum.inl ⟨e, hord⟩), ⟨0, by rw [hroute_inl]; simp [mkRoute1]⟩⟩, ?_, ?_⟩
    · have : ∀ (i : Fin (H_route (eE.symm (Sum.inl ⟨e, hord⟩))).length),
          (H_route (eE.symm (Sum.inl ⟨e, hord⟩))).edge i = e := by
        rw [hroute_inl]; intro _; rfl
      exact this _
    · rintro ⟨j, i⟩ hji
      have hns := (Finset.mem_filter.1 hord).2
      rcases hpos_eq j i e hji with ⟨e0, hj, heq⟩ | ⟨hj, hcases⟩ | ⟨hj, hcases⟩ | ⟨hj, hcases⟩
      · have he0 : e0 = ⟨e, hord⟩ := Subtype.ext heq.symm
        subst he0
        have hj_eq : j = eE.symm (Sum.inl ⟨e, hord⟩) := by rw [← hj, Equiv.symm_apply_apply]
        subst hj_eq
        have hi0 : i.val = 0 := by
          have hlen : (H_route (eE.symm (Sum.inl ⟨e, hord⟩))).length = 1 := by rw [hroute_inl]; rfl
          have hlt := i.isLt; omega
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hi0))
      · rcases hcases with rfl | rfl | rfl <;> exact absurd (by simp [spec]) hns
      · rcases hcases with rfl | rfl <;> exact absurd (by simp [spec]) hns
      · rcases hcases with rfl | rfl <;> exact absurd (by simp [spec]) hns
  · have hspec : e ∈ spec := by
      by_contra hns; exact hord (Finset.mem_filter.2 ⟨Finset.mem_univ _, hns⟩)
    simp only [spec, Finset.mem_insert, Finset.mem_singleton] at hspec
    have h7 : e = f ∨ e = e₂ ∨ e = e₄ ∨ e = ea₁ ∨ e = eb₁ ∨ e = ea₂ ∨ e = eb₂ := by
      rcases hspec with rfl | rfl | hrest
      · exact absurd rfl heD.1
      · exact absurd rfl heD.2
      · exact hrest
    have huniq_spec : ∀ (e_t : Fin G.edgeCount) (hord_t : e_t ∉ E_ord)
        (k : Fin 3) (idx : ℕ) (hidx : idx < (H_route (eE.symm (Sum.inr k))).length),
        (H_route (eE.symm (Sum.inr k))).edge ⟨idx, hidx⟩ = e_t →
        (∀ (k' : Fin 3) (i' : Fin (H_route (eE.symm (Sum.inr k'))).length),
          (H_route (eE.symm (Sum.inr k'))).edge i' = e_t → k' = k ∧ i'.val = idx) →
        ∃! pos : Σ j : Fin H.edgeCount, Fin (H_route j).length, (H_route pos.1).edge pos.2 = e_t := by
      intro e_t hord_t k idx hidx hval hall
      refine ⟨⟨eE.symm (Sum.inr k), ⟨idx, hidx⟩⟩, hval, ?_⟩
      rintro ⟨j, i⟩ hji
      rcases hpos_eq j i e_t hji with ⟨e0, _, heq⟩ | ⟨hj, _⟩ | ⟨hj, _⟩ | ⟨hj, _⟩
      · exact absurd (heq ▸ e0.property) hord_t
      · have hj_eq : j = eE.symm (Sum.inr ⟨0, by decide⟩) := by
          apply eE.injective; rw [Equiv.apply_symm_apply]; exact hj
        subst hj_eq; rcases hall ⟨0, by decide⟩ i hji with ⟨rfl, hi_val⟩
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hi_val))
      · have hj_eq : j = eE.symm (Sum.inr ⟨1, by decide⟩) := by
          apply eE.injective; rw [Equiv.apply_symm_apply]; exact hj
        subst hj_eq; rcases hall ⟨1, by decide⟩ i hji with ⟨rfl, hi_val⟩
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hi_val))
      · have hj_eq : j = eE.symm (Sum.inr ⟨2, by decide⟩) := by
          apply eE.injective; rw [Equiv.apply_symm_apply]; exact hj
        subst hj_eq; rcases hall ⟨2, by decide⟩ i hji with ⟨rfl, hi_val⟩
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hi_val))
    have hcheck3 : ∀ (e_t : Fin G.edgeCount) (k : Fin 3) (idx : ℕ)
        (hidx : idx < (H_route (eE.symm (Sum.inr k))).length)
        (hval : (H_route (eE.symm (Sum.inr k))).edge ⟨idx, hidx⟩ = e_t)
        (h0 : ∀ i' : Fin (mkRoute3 G e₂ f e₄ u₂ u v v₂ (by rw [he₂, Sym2.eq_swap]) hf he₄).length,
          (mkRoute3 G e₂ f e₄ u₂ u v v₂ (by rw [he₂, Sym2.eq_swap]) hf he₄).edge i' = e_t → (⟨0, by decide⟩ : Fin 3) = k ∧ i'.val = idx)
        (h1 : ∀ i' : Fin (mkRoute2 G ea₁ eb₁ a₁ u₁ b₁ (by rw [hea₁, Sym2.eq_swap]) heb₁).length,
          (mkRoute2 G ea₁ eb₁ a₁ u₁ b₁ (by rw [hea₁, Sym2.eq_swap]) heb₁).edge i' = e_t → (⟨1, by decide⟩ : Fin 3) = k ∧ i'.val = idx)
        (h2 : ∀ i' : Fin (mkRoute2 G ea₂ eb₂ a₂ v₁ b₂ (by rw [hea₂, Sym2.eq_swap]) heb₂).length,
          (mkRoute2 G ea₂ eb₂ a₂ v₁ b₂ (by rw [hea₂, Sym2.eq_swap]) heb₂).edge i' = e_t → (⟨2, by decide⟩ : Fin 3) = k ∧ i'.val = idx),
        ∀ (k' : Fin 3) (i' : Fin (H_route (eE.symm (Sum.inr k'))).length),
          (H_route (eE.symm (Sum.inr k'))).edge i' = e_t → k' = k ∧ i'.val = idx := by
      intro e_t k idx _ _ h0 h1 h2 k'
      fin_cases k' <;> dsimp only
      · rw [hroute_0]; exact h0
      · rw [hroute_1]; exact h1
      · rw [hroute_2]; exact h2
    have hlen0 : (H_route (eE.symm (Sum.inr ⟨0, by decide⟩))).length = 3 := by rw [hroute_0]; rfl
    have hlen1 : (H_route (eE.symm (Sum.inr ⟨1, by decide⟩))).length = 2 := by rw [hroute_1]; rfl
    have hlen2 : (H_route (eE.symm (Sum.inr ⟨2, by decide⟩))).length = 2 := by rw [hroute_2]; rfl
    have hedge_eq : ∀ {r₁ r₂ : MultigraphRoute G} (h : r₁ = r₂) (idx : ℕ)
        (h1 : idx < r₁.length) (h2 : idx < r₂.length), r₁.edge ⟨idx, h1⟩ = r₂.edge ⟨idx, h2⟩ := by
      rintro r _ rfl idx h1 h2; rfl
    have hlt3 : ∀ idx : ℕ, idx < 3 → idx < (mkRoute3 G e₂ f e₄ u₂ u v v₂ (by rw [he₂, Sym2.eq_swap]) hf he₄).length := fun _ h => h
    have hlt2a : ∀ idx : ℕ, idx < 2 → idx < (mkRoute2 G ea₁ eb₁ a₁ u₁ b₁ (by rw [hea₁, Sym2.eq_swap]) heb₁).length := fun _ h => h
    have hlt2b : ∀ idx : ℕ, idx < 2 → idx < (mkRoute2 G ea₂ eb₂ a₂ v₁ b₂ (by rw [hea₂, Sym2.eq_swap]) heb₂).length := fun _ h => h
    have hl01 : 1 < (H_route (eE.symm (Sum.inr ⟨0, by decide⟩))).length := hlen0.symm ▸ (by decide : 1 < 3)
    have hl00 : 0 < (H_route (eE.symm (Sum.inr ⟨0, by decide⟩))).length := hlen0.symm ▸ (by decide : 0 < 3)
    have hl02 : 2 < (H_route (eE.symm (Sum.inr ⟨0, by decide⟩))).length := hlen0.symm ▸ (by decide : 2 < 3)
    have hl10 : 0 < (H_route (eE.symm (Sum.inr ⟨1, by decide⟩))).length := hlen1.symm ▸ (by decide : 0 < 2)
    have hl11 : 1 < (H_route (eE.symm (Sum.inr ⟨1, by decide⟩))).length := hlen1.symm ▸ (by decide : 1 < 2)
    have hl20 : 0 < (H_route (eE.symm (Sum.inr ⟨2, by decide⟩))).length := hlen2.symm ▸ (by decide : 0 < 2)
    have hl21 : 1 < (H_route (eE.symm (Sum.inr ⟨2, by decide⟩))).length := hlen2.symm ▸ (by decide : 1 < 2)
    rcases h7 with he | he | he | he | he | he | he
    · rw [he]; exact huniq_spec f (he ▸ hord) ⟨0, by decide⟩ 1 hl01 (hedge_eq hroute_0 1 hl01 (hlt3 1 (by decide)))
        (hcheck3 f ⟨0, by decide⟩ 1 hl01 (hedge_eq hroute_0 1 hl01 (hlt3 1 (by decide)))
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute3] at hv hi'; match v with | 0 => exact absurd hi'.symm hf_ne_e2 | 1 => exact ⟨rfl, rfl⟩ | 2 => exact absurd hi'.symm hf_ne_e4 | v+3 => omega)
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute2] at hv hi'; match v with | 0 => exact absurd hi' hea1_ne_f | 1 => exact absurd hi' heb1_ne_f | v+2 => omega)
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute2] at hv hi'; match v with | 0 => exact absurd hi' hea2_ne_f | 1 => exact absurd hi' heb2_ne_f | v+2 => omega))
    · rw [he]; exact huniq_spec e₂ (he ▸ hord) ⟨0, by decide⟩ 0 hl00 (hedge_eq hroute_0 0 hl00 (hlt3 0 (by decide)))
        (hcheck3 e₂ ⟨0, by decide⟩ 0 hl00 (hedge_eq hroute_0 0 hl00 (hlt3 0 (by decide)))
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute3] at hv hi'; match v with | 0 => exact ⟨rfl, rfl⟩ | 1 => exact absurd hi' hf_ne_e2 | 2 => exact absurd hi'.symm he2_ne_e4 | v+3 => omega)
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute2] at hv hi'; match v with | 0 => exact absurd hi' hea1_ne_e2 | 1 => exact absurd hi' heb1_ne_e2 | v+2 => omega)
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute2] at hv hi'; match v with | 0 => exact absurd hi' hea2_ne_e2 | 1 => exact absurd hi' heb2_ne_e2 | v+2 => omega))
    · rw [he]; exact huniq_spec e₄ (he ▸ hord) ⟨0, by decide⟩ 2 hl02 (hedge_eq hroute_0 2 hl02 (hlt3 2 (by decide)))
        (hcheck3 e₄ ⟨0, by decide⟩ 2 hl02 (hedge_eq hroute_0 2 hl02 (hlt3 2 (by decide)))
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute3] at hv hi'; match v with | 0 => exact absurd hi' he2_ne_e4 | 1 => exact absurd hi' hf_ne_e4 | 2 => exact ⟨rfl, rfl⟩ | v+3 => omega)
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute2] at hv hi'; match v with | 0 => exact absurd hi' hea1_ne_e4 | 1 => exact absurd hi' heb1_ne_e4 | v+2 => omega)
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute2] at hv hi'; match v with | 0 => exact absurd hi' hea2_ne_e4 | 1 => exact absurd hi' heb2_ne_e4 | v+2 => omega))
    · rw [he]; exact huniq_spec ea₁ (he ▸ hord) ⟨1, by decide⟩ 0 hl10 (hedge_eq hroute_1 0 hl10 (hlt2a 0 (by decide)))
        (hcheck3 ea₁ ⟨1, by decide⟩ 0 hl10 (hedge_eq hroute_1 0 hl10 (hlt2a 0 (by decide)))
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute3] at hv hi'; match v with | 0 => exact absurd hi'.symm hea1_ne_e2 | 1 => exact absurd hi'.symm hea1_ne_f | 2 => exact absurd hi'.symm hea1_ne_e4 | v+3 => omega)
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute2] at hv hi'; match v with | 0 => exact ⟨rfl, rfl⟩ | 1 => exact absurd hi'.symm hea1b1 | v+2 => omega)
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute2] at hv hi'; match v with | 0 => exact absurd hi'.symm hea1_ne_ea2 | 1 => exact absurd hi'.symm hea1_ne_eb2 | v+2 => omega))
    · rw [he]; exact huniq_spec eb₁ (he ▸ hord) ⟨1, by decide⟩ 1 hl11 (hedge_eq hroute_1 1 hl11 (hlt2a 1 (by decide)))
        (hcheck3 eb₁ ⟨1, by decide⟩ 1 hl11 (hedge_eq hroute_1 1 hl11 (hlt2a 1 (by decide)))
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute3] at hv hi'; match v with | 0 => exact absurd hi'.symm heb1_ne_e2 | 1 => exact absurd hi'.symm heb1_ne_f | 2 => exact absurd hi'.symm heb1_ne_e4 | v+3 => omega)
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute2] at hv hi'; match v with | 0 => exact absurd hi' hea1b1 | 1 => exact ⟨rfl, rfl⟩ | v+2 => omega)
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute2] at hv hi'; match v with | 0 => exact absurd hi'.symm heb1_ne_ea2 | 1 => exact absurd hi'.symm heb1_ne_eb2 | v+2 => omega))
    · rw [he]; exact huniq_spec ea₂ (he ▸ hord) ⟨2, by decide⟩ 0 hl20 (hedge_eq hroute_2 0 hl20 (hlt2b 0 (by decide)))
        (hcheck3 ea₂ ⟨2, by decide⟩ 0 hl20 (hedge_eq hroute_2 0 hl20 (hlt2b 0 (by decide)))
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute3] at hv hi'; match v with | 0 => exact absurd hi'.symm hea2_ne_e2 | 1 => exact absurd hi'.symm hea2_ne_f | 2 => exact absurd hi'.symm hea2_ne_e4 | v+3 => omega)
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute2] at hv hi'; match v with | 0 => exact absurd hi' hea1_ne_ea2 | 1 => exact absurd hi' heb1_ne_ea2 | v+2 => omega)
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute2] at hv hi'; match v with | 0 => exact ⟨rfl, rfl⟩ | 1 => exact absurd hi'.symm hea2b2 | v+2 => omega))
    · rw [he]; exact huniq_spec eb₂ (he ▸ hord) ⟨2, by decide⟩ 1 hl21 (hedge_eq hroute_2 1 hl21 (hlt2b 1 (by decide)))
        (hcheck3 eb₂ ⟨2, by decide⟩ 1 hl21 (hedge_eq hroute_2 1 hl21 (hlt2b 1 (by decide)))
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute3] at hv hi'; match v with | 0 => exact absurd hi'.symm heb2_ne_e2 | 1 => exact absurd hi'.symm heb2_ne_f | 2 => exact absurd hi'.symm heb2_ne_e4 | v+3 => omega)
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute2] at hv hi'; match v with | 0 => exact absurd hi' hea1_ne_eb2 | 1 => exact absurd hi' heb1_ne_eb2 | v+2 => omega)
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute2] at hv hi'; match v with | 0 => exact absurd hi' hea2b2 | 1 => exact ⟨rfl, rfl⟩ | v+2 => omega))

private lemma case1_compat_bound {n : ℕ} (G : CubicMultigraph n)
    (H : CubicMultigraph (n - 4))
    {f e₁ e₂ e₃ e₄ ea₁ eb₁ ea₂ eb₂ : Fin G.edgeCount}
    {u v u₁ u₂ v₁ v₂ a₁ b₁ a₂ b₂ : Fin n}
    (hf : G.endpoints f = s(u, v))
    (he₁ : G.endpoints e₁ = s(u, u₁)) (he₂ : G.endpoints e₂ = s(u, u₂))
    (he₃ : G.endpoints e₃ = s(v, v₁)) (he₄ : G.endpoints e₄ = s(v, v₂))
    (hea₁ : G.endpoints ea₁ = s(u₁, a₁)) (heb₁ : G.endpoints eb₁ = s(u₁, b₁))
    (hea₂ : G.endpoints ea₂ = s(v₁, a₂)) (heb₂ : G.endpoints eb₂ = s(v₁, b₂))
    (huu2 : u ≠ u₂) (huv2 : u ≠ v₂) (hvu2 : v ≠ u₂) (hvv2 : v ≠ v₂)
    (hu1u2 : u₁ ≠ u₂) (hu1v2 : u₁ ≠ v₂) (hu2v1 : u₂ ≠ v₁) (hv1v2 : v₁ ≠ v₂)
    (hua1 : u ≠ a₁) (hub1 : u ≠ b₁) (hu1a1 : u₁ ≠ a₁) (hu1b1 : u₁ ≠ b₁)
    (ha1_ne_v : a₁ ≠ v) (hb1_ne_v : b₁ ≠ v) (ha1_ne_v1 : a₁ ≠ v₁) (hb1_ne_v1 : b₁ ≠ v₁)
    (hva2 : v ≠ a₂) (hvb2 : v ≠ b₂) (hv1a2 : v₁ ≠ a₂) (hv1b2 : v₁ ≠ b₂)
    (ha2_ne_u : a₂ ≠ u) (hb2_ne_u : b₂ ≠ u) (ha2_ne_u1 : a₂ ≠ u₁) (hb2_ne_u1 : b₂ ≠ u₁)
    (hret2 : ∀ w : Fin n, w ∈ ({u, v, u₁, v₁} : Finset (Fin n)) → mgRetainedDegree G {e₁, e₃} w = 2)
    (hu2_ret : mgRetainedDegree G {e₁, e₃} u₂ = 3) (hv2_ret : mgRetainedDegree G {e₁, e₃} v₂ = 3)
    (ha1_ret : mgRetainedDegree G {e₁, e₃} a₁ = 3) (hb1_ret : mgRetainedDegree G {e₁, e₃} b₁ = 3)
    (ha2_ret : mgRetainedDegree G {e₁, e₃} a₂ = 3) (hb2_ret : mgRetainedDegree G {e₁, e₃} b₂ = 3)
    (eV : Fin (n - 4) ≃ {w : Fin n // mgRetainedDegree G {e₁, e₃} w = 3})
    (eE : Fin H.edgeCount ≃ {e : Fin G.edgeCount // e ∈ Finset.univ.filter (fun e => e ∉ ({e₁, e₃, f, e₂, e₄, ea₁, eb₁, ea₂, eb₂} : Finset (Fin G.edgeCount)))} ⊕ Fin 3)
    (hord_ret : ∀ e ∈ Finset.univ.filter (fun e => e ∉ ({e₁, e₃, f, e₂, e₄, ea₁, eb₁, ea₂, eb₂} : Finset (Fin G.edgeCount))), ∀ w ∈ G.endpoints e, mgRetainedDegree G {e₁, e₃} w = 3)
    (ordPair : {e : Fin G.edgeCount // e ∈ Finset.univ.filter (fun e => e ∉ ({e₁, e₃, f, e₂, e₄, ea₁, eb₁, ea₂, eb₂} : Finset (Fin G.edgeCount)))} → Fin n × Fin n)
    (hordPair : ∀ e, G.endpoints e.val = s((ordPair e).1, (ordPair e).2))
    (hHend_inl : ∀ e, H.endpoints (eE.symm (Sum.inl e)) =
      s(eV.symm ⟨(ordPair e).1, hord_ret e.val e.property _ (by rw [hordPair e]; simp)⟩,
        eV.symm ⟨(ordPair e).2, hord_ret e.val e.property _ (by rw [hordPair e]; simp)⟩))
    (hHend_0 : H.endpoints (eE.symm (Sum.inr 0)) = s(eV.symm ⟨u₂, hu2_ret⟩, eV.symm ⟨v₂, hv2_ret⟩))
    (hHend_1 : H.endpoints (eE.symm (Sum.inr 1)) = s(eV.symm ⟨a₁, ha1_ret⟩, eV.symm ⟨b₁, hb1_ret⟩))
    (hHend_2 : H.endpoints (eE.symm (Sum.inr 2)) = s(eV.symm ⟨a₂, ha2_ret⟩, eV.symm ⟨b₂, hb2_ret⟩))
    (hea1_ne_f : ea₁ ≠ f) (heb1_ne_f : eb₁ ≠ f) (hea2_ne_f : ea₂ ≠ f) (heb2_ne_f : eb₂ ≠ f)
    (hea1_ne_e2 : ea₁ ≠ e₂) (heb1_ne_e2 : eb₁ ≠ e₂) (hea2_ne_e2 : ea₂ ≠ e₂) (heb2_ne_e2 : eb₂ ≠ e₂)
    (hea1_ne_e4 : ea₁ ≠ e₄) (heb1_ne_e4 : eb₁ ≠ e₄) (hea2_ne_e4 : ea₂ ≠ e₄) (heb2_ne_e4 : eb₂ ≠ e₄)
    (hea1_ne_ea2 : ea₁ ≠ ea₂) (hea1_ne_eb2 : ea₁ ≠ eb₂) (heb1_ne_ea2 : eb₁ ≠ ea₂) (heb1_ne_eb2 : eb₁ ≠ eb₂)
    (T : Finset (Fin (n - 4)))
    (extS : Bool → Bool → Bool → Finset (Fin n))
    (hext_mem_TG : ∀ buv bu1 bv1 (w : Fin n), w ∉ ({u, v, u₁, v₁} : Finset (Fin n)) →
      (w ∈ extS buv bu1 bv1 ↔ w ∈ T.image (fun x => (eV x).val)))
    (hext_u : ∀ buv bu1 bv1, u ∈ extS buv bu1 bv1 ↔ buv = true)
    (hext_v : ∀ buv bu1 bv1, v ∈ extS buv bu1 bv1 ↔ buv = true)
    (hext_u1 : ∀ buv bu1 bv1, u₁ ∈ extS buv bu1 bv1 ↔ bu1 = true)
    (hext_v1 : ∀ buv bu1 bv1, v₁ ∈ extS buv bu1 bv1 ↔ bv1 = true)
    (hTG_mem : ∀ (w : Fin n) (hw : mgRetainedDegree G {e₁, e₃} w = 3),
      w ∈ T.image (fun x => (eV x).val) ↔ eV.symm ⟨w, hw⟩ ∈ T) :
    ∀ buv bu1 bv1 : Bool,
      ((u₂ ∈ T.image (fun x => (eV x).val) ∧ v₂ ∈ T.image (fun x => (eV x).val)) → buv = true) →
      ((u₂ ∉ T.image (fun x => (eV x).val) ∧ v₂ ∉ T.image (fun x => (eV x).val)) → buv = false) →
      ((a₁ ∈ T.image (fun x => (eV x).val) ∧ b₁ ∈ T.image (fun x => (eV x).val)) → bu1 = true) →
      ((a₁ ∉ T.image (fun x => (eV x).val) ∧ b₁ ∉ T.image (fun x => (eV x).val)) → bu1 = false) →
      ((a₂ ∈ T.image (fun x => (eV x).val) ∧ b₂ ∈ T.image (fun x => (eV x).val)) → bv1 = true) →
      ((a₂ ∉ T.image (fun x => (eV x).val) ∧ b₂ ∉ T.image (fun x => (eV x).val)) → bv1 = false) →
      (mgCut G (extS buv bu1 bv1)).card ≤
        (mgCut H T).card + (if buv ≠ bu1 then 1 else 0) + (if buv ≠ bv1 then 1 else 0) := by
  classical
  let X : Finset (Fin n) := {u, v, u₁, v₁}
  let spec : Finset (Fin G.edgeCount) := {e₁, e₃, f, e₂, e₄, ea₁, eb₁, ea₂, eb₂}
  let E_ord : Finset (Fin G.edgeCount) := Finset.univ.filter (fun e => e ∉ spec)
  let liftV (w : Fin n) (hw : mgRetainedDegree G {e₁, e₃} w = 3) : Fin (n - 4) := eV.symm ⟨w, hw⟩
  let TG : Finset (Fin n) := T.image (fun x => (eV x).val)
  intro buv bu1 bv1 huvT huvF hu1T hu1F hv1T hv1F
  let S := extS buv bu1 bv1
  -- Map each e ∈ mgCut G S \ {e₁, e₃} injectively into mgCut H T!
  let nonD := (mgCut G S) \ ({e₁, e₃} : Finset (Fin G.edgeCount))
  have hnonD_le : nonD.card ≤ (mgCut H T).card := by
    -- Map e ∈ nonD to the H-edge j whose route contains e!
    let toH : Fin G.edgeCount → Fin H.edgeCount := fun e =>
      if h : e ∈ E_ord then eE.symm (Sum.inl ⟨e, h⟩)
      else if e = e₂ ∨ e = f ∨ e = e₄ then eE.symm (Sum.inr 0)
      else if e = ea₁ ∨ e = eb₁ then eE.symm (Sum.inr 1)
      else eE.symm (Sum.inr 2)
    have hcross_pair : ∀ {e : Fin G.edgeCount} {x y : Fin n},
        G.endpoints e = s(x, y) → (e ∈ mgCut G S ↔ (x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S)) := by
      intro e x y hxy; rw [mem_mgCut_iff]; constructor
      · rintro ⟨p, q, hpq, hp, hq⟩; rw [hxy, Sym2.eq_iff] at hpq
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ⟨hp, hq⟩; exact Or.inr ⟨hp, hq⟩
      · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩); exact ⟨x, y, hxy, hx, hy⟩; exact ⟨y, x, by rw [hxy, Sym2.eq_swap], hy, hx⟩
    have hHcross : ∀ {j : Fin H.edgeCount} {x y : Fin (n - 4)},
        H.endpoints j = s(x, y) → (j ∈ mgCut H T ↔ (x ∈ T ∧ y ∉ T) ∨ (y ∈ T ∧ x ∉ T)) := by
      intro j x y hxy; rw [mem_mgCut_iff]; constructor
      · rintro ⟨p, q, hpq, hp, hq⟩; rw [hxy, Sym2.eq_iff] at hpq
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ⟨hp, hq⟩; exact Or.inr ⟨hp, hq⟩
      · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩); exact ⟨x, y, hxy, hx, hy⟩; exact ⟨y, x, by rw [hxy, Sym2.eq_swap], hy, hx⟩
    have hf_not : f ∉ mgCut G S := by
      rw [hcross_pair hf, hext_u, hext_v]; cases buv <;> simp
    have hu2S : u₂ ∈ S ↔ u₂ ∈ TG := hext_mem_TG buv bu1 bv1 u₂ (by simp [X, huu2.symm, hvu2.symm, hu1u2.symm, hu2v1])
    have hv2S : v₂ ∈ S ↔ v₂ ∈ TG := hext_mem_TG buv bu1 bv1 v₂ (by simp [X, huv2.symm, hvv2.symm, hu1v2.symm, hv1v2.symm])
    have ha1S : a₁ ∈ S ↔ a₁ ∈ TG := hext_mem_TG buv bu1 bv1 a₁ (by simp [X, hua1.symm, ha1_ne_v, hu1a1.symm, ha1_ne_v1])
    have hb1S : b₁ ∈ S ↔ b₁ ∈ TG := hext_mem_TG buv bu1 bv1 b₁ (by simp [X, hub1.symm, hb1_ne_v, hu1b1.symm, hb1_ne_v1])
    have ha2S : a₂ ∈ S ↔ a₂ ∈ TG := hext_mem_TG buv bu1 bv1 a₂ (by simp [X, ha2_ne_u, hva2.symm, ha2_ne_u1, hv1a2.symm])
    have hb2S : b₂ ∈ S ↔ b₂ ∈ TG := hext_mem_TG buv bu1 bv1 b₂ (by simp [X, hb2_ne_u, hvb2.symm, hb2_ne_u1, hv1b2.symm])
    apply Finset.card_le_card_of_injOn toH
    · intro e he
      rw [Finset.mem_coe]
      simp only [Finset.mem_coe, nonD, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at he
      rcases he with ⟨hecut, hene1, hene3⟩
      by_cases hord : e ∈ E_ord
      · simp only [toH, dif_pos hord]
        have hHend : H.endpoints (eE.symm (Sum.inl ⟨e, hord⟩)) =
            s(liftV (ordPair ⟨e, hord⟩).1 (hord_ret e hord _ (by rw [hordPair ⟨e, hord⟩]; simp)),
              liftV (ordPair ⟨e, hord⟩).2 (hord_ret e hord _ (by rw [hordPair ⟨e, hord⟩]; simp))) := hHend_inl ⟨e, hord⟩
        rw [hHcross hHend, ← hTG_mem, ← hTG_mem]
        rw [hcross_pair (hordPair ⟨e, hord⟩)] at hecut
        have hp1 : (ordPair ⟨e, hord⟩).1 ∉ X := by
          intro hx; have h2 := hret2 _ hx; have h3 := hord_ret e hord _ (by rw [hordPair ⟨e, hord⟩, Sym2.mem_iff]; exact Or.inl rfl); omega
        have hp2 : (ordPair ⟨e, hord⟩).2 ∉ X := by
          intro hx; have h2 := hret2 _ hx; have h3 := hord_ret e hord _ (by rw [hordPair ⟨e, hord⟩, Sym2.mem_iff]; exact Or.inr rfl); omega
        rwa [hext_mem_TG buv bu1 bv1 _ hp1, hext_mem_TG buv bu1 bv1 _ hp2] at hecut
      · have hspec : e ∈ spec := by
          by_contra hns; exact hord (Finset.mem_filter.2 ⟨Finset.mem_univ _, hns⟩)
        simp only [spec, Finset.mem_insert, Finset.mem_singleton] at hspec
        have h7 : e = f ∨ e = e₂ ∨ e = e₄ ∨ e = ea₁ ∨ e = eb₁ ∨ e = ea₂ ∨ e = eb₂ := by
          rcases hspec with rfl | rfl | hrest
          · exact absurd rfl hene1
          · exact absurd rfl hene3
          · exact hrest
        rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hecut hf_not
        · simp [toH, hord]
          have hHend : H.endpoints (eE.symm (Sum.inr 0)) = s(liftV u₂ hu2_ret, liftV v₂ hv2_ret) := hHend_0
          rw [hHcross hHend, ← hTG_mem, ← hTG_mem]
          rw [hcross_pair he₂, hext_u, hu2S] at hecut
          by_cases hu2 : u₂ ∈ TG <;> by_cases hv2 : v₂ ∈ TG
          · rw [huvT ⟨hu2, hv2⟩] at hecut; simp [hu2] at hecut
          · exact Or.inl ⟨hu2, hv2⟩
          · exact Or.inr ⟨hv2, hu2⟩
          · rw [huvF ⟨hu2, hv2⟩] at hecut; simp [hu2] at hecut
        · simp [toH, hord]
          have hHend : H.endpoints (eE.symm (Sum.inr 0)) = s(liftV u₂ hu2_ret, liftV v₂ hv2_ret) := hHend_0
          rw [hHcross hHend, ← hTG_mem, ← hTG_mem]
          rw [hcross_pair he₄, hext_v, hv2S] at hecut
          by_cases hu2 : u₂ ∈ TG <;> by_cases hv2 : v₂ ∈ TG
          · rw [huvT ⟨hu2, hv2⟩] at hecut; simp [hv2] at hecut
          · exact Or.inl ⟨hu2, hv2⟩
          · exact Or.inr ⟨hv2, hu2⟩
          · rw [huvF ⟨hu2, hv2⟩] at hecut; simp [hv2] at hecut
        · simp [toH, hord, hea1_ne_e2, hea1_ne_f, hea1_ne_e4]
          have hHend : H.endpoints (eE.symm (Sum.inr 1)) = s(liftV a₁ ha1_ret, liftV b₁ hb1_ret) := hHend_1
          rw [hHcross hHend, ← hTG_mem, ← hTG_mem]
          rw [hcross_pair hea₁, hext_u1, ha1S] at hecut
          by_cases ha1 : a₁ ∈ TG <;> by_cases hb1 : b₁ ∈ TG
          · rw [hu1T ⟨ha1, hb1⟩] at hecut; simp [ha1] at hecut
          · exact Or.inl ⟨ha1, hb1⟩
          · exact Or.inr ⟨hb1, ha1⟩
          · rw [hu1F ⟨ha1, hb1⟩] at hecut; simp [ha1] at hecut
        · simp [toH, hord, heb1_ne_e2, heb1_ne_f, heb1_ne_e4]
          have hHend : H.endpoints (eE.symm (Sum.inr 1)) = s(liftV a₁ ha1_ret, liftV b₁ hb1_ret) := hHend_1
          rw [hHcross hHend, ← hTG_mem, ← hTG_mem]
          rw [hcross_pair heb₁, hext_u1, hb1S] at hecut
          by_cases ha1 : a₁ ∈ TG <;> by_cases hb1 : b₁ ∈ TG
          · rw [hu1T ⟨ha1, hb1⟩] at hecut; simp [hb1] at hecut
          · exact Or.inl ⟨ha1, hb1⟩
          · exact Or.inr ⟨hb1, ha1⟩
          · rw [hu1F ⟨ha1, hb1⟩] at hecut; simp [hb1] at hecut
        · simp [toH, hord, hea2_ne_e2, hea2_ne_f, hea2_ne_e4, hea1_ne_ea2.symm, heb1_ne_ea2.symm]
          have hHend : H.endpoints (eE.symm (Sum.inr 2)) = s(liftV a₂ ha2_ret, liftV b₂ hb2_ret) := hHend_2
          rw [hHcross hHend, ← hTG_mem, ← hTG_mem]
          rw [hcross_pair hea₂, hext_v1, ha2S] at hecut
          by_cases ha2 : a₂ ∈ TG <;> by_cases hb2 : b₂ ∈ TG
          · rw [hv1T ⟨ha2, hb2⟩] at hecut; simp [ha2] at hecut
          · exact Or.inl ⟨ha2, hb2⟩
          · exact Or.inr ⟨hb2, ha2⟩
          · rw [hv1F ⟨ha2, hb2⟩] at hecut; simp [ha2] at hecut
        · simp [toH, hord, heb2_ne_e2, heb2_ne_f, heb2_ne_e4, hea1_ne_eb2.symm, heb1_ne_eb2.symm]
          have hHend : H.endpoints (eE.symm (Sum.inr 2)) = s(liftV a₂ ha2_ret, liftV b₂ hb2_ret) := hHend_2
          rw [hHcross hHend, ← hTG_mem, ← hTG_mem]
          rw [hcross_pair heb₂, hext_v1, hb2S] at hecut
          by_cases ha2 : a₂ ∈ TG <;> by_cases hb2 : b₂ ∈ TG
          · rw [hv1T ⟨ha2, hb2⟩] at hecut; simp [hb2] at hecut
          · exact Or.inl ⟨ha2, hb2⟩
          · exact Or.inr ⟨hb2, ha2⟩
          · rw [hv1F ⟨ha2, hb2⟩] at hecut; simp [hb2] at hecut
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, nonD, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
      have hxy' : eE (toH x) = eE (toH y) := congrArg eE hxy
      by_cases hxord : x ∈ E_ord <;> by_cases hyord : y ∈ E_ord
      · simp [toH, hxord, hyord] at hxy'
        exact hxy'
      · simp [toH, hxord, hyord] at hxy'
        split_ifs at hxy' <;> simp at hxy'
      · simp [toH, hxord, hyord] at hxy'
        split_ifs at hxy' <;> simp at hxy'
      · have hxspec : x ∈ spec := by by_contra hns; exact hxord (Finset.mem_filter.2 ⟨Finset.mem_univ _, hns⟩)
        have hyspec : y ∈ spec := by by_contra hns; exact hyord (Finset.mem_filter.2 ⟨Finset.mem_univ _, hns⟩)
        simp only [spec, Finset.mem_insert, Finset.mem_singleton] at hxspec hyspec
        have hx7 : x = f ∨ x = e₂ ∨ x = e₄ ∨ x = ea₁ ∨ x = eb₁ ∨ x = ea₂ ∨ x = eb₂ := by
          rcases hxspec with rfl | rfl | hrest
          · exact absurd rfl hx.2.1
          · exact absurd rfl hx.2.2
          · exact hrest
        have hy7 : y = f ∨ y = e₂ ∨ y = e₄ ∨ y = ea₁ ∨ y = eb₁ ∨ y = ea₂ ∨ y = eb₂ := by
          rcases hyspec with rfl | rfl | hrest
          · exact absurd rfl hy.2.1
          · exact absurd rfl hy.2.2
          · exact hrest
        have hnot_both_e2_e4 : ¬ (e₂ ∈ mgCut G S ∧ e₄ ∈ mgCut G S) := by
          rintro ⟨h2, h4⟩
          rw [hcross_pair he₂, hext_u, hu2S] at h2
          rw [hcross_pair he₄, hext_v, hv2S] at h4
          by_cases hu2 : u₂ ∈ TG <;> by_cases hv2 : v₂ ∈ TG
          · rw [huvT ⟨hu2, hv2⟩] at h2; simp [hu2] at h2
          · cases buv <;> simp [hu2, hv2] at h2 h4
          · cases buv <;> simp [hu2, hv2] at h2 h4
          · rw [huvF ⟨hu2, hv2⟩] at h2; simp [hu2] at h2
        have hnot_both_ab1 : ¬ (ea₁ ∈ mgCut G S ∧ eb₁ ∈ mgCut G S) := by
          rintro ⟨h1, h2⟩
          rw [hcross_pair hea₁, hext_u1, ha1S] at h1
          rw [hcross_pair heb₁, hext_u1, hb1S] at h2
          by_cases ha1 : a₁ ∈ TG <;> by_cases hb1 : b₁ ∈ TG
          · rw [hu1T ⟨ha1, hb1⟩] at h1; simp [ha1] at h1
          · cases bu1 <;> simp [ha1, hb1] at h1 h2
          · cases bu1 <;> simp [ha1, hb1] at h1 h2
          · rw [hu1F ⟨ha1, hb1⟩] at h1; simp [ha1] at h1
        have hnot_both_ab2 : ¬ (ea₂ ∈ mgCut G S ∧ eb₂ ∈ mgCut G S) := by
          rintro ⟨h1, h2⟩
          rw [hcross_pair hea₂, hext_v1, ha2S] at h1
          rw [hcross_pair heb₂, hext_v1, hb2S] at h2
          by_cases ha2 : a₂ ∈ TG <;> by_cases hb2 : b₂ ∈ TG
          · rw [hv1T ⟨ha2, hb2⟩] at h1; simp [ha2] at h1
          · cases bv1 <;> simp [ha2, hb2] at h1 h2
          · cases bv1 <;> simp [ha2, hb2] at h1 h2
          · rw [hv1F ⟨ha2, hb2⟩] at h1; simp [ha2] at h1
        rcases hx7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hx.1 hf_not
        · rcases hy7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hy.1 hf_not
          · rfl
          · exact absurd ⟨hx.1, hy.1⟩ hnot_both_e2_e4
          all_goals
            simp only [toH, dif_neg hxord, dif_neg hyord] at hxy'
            simp [hea1_ne_e2, hea1_ne_f, hea1_ne_e4, heb1_ne_e2, heb1_ne_f, heb1_ne_e4,
                  hea2_ne_e2, hea2_ne_f, hea2_ne_e4, heb2_ne_e2, heb2_ne_f, heb2_ne_e4,
                  hea1_ne_ea2.symm, heb1_ne_ea2.symm, hea1_ne_eb2.symm, heb1_ne_eb2.symm] at hxy'
        · rcases hy7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hy.1 hf_not
          · exact absurd ⟨hy.1, hx.1⟩ hnot_both_e2_e4
          · rfl
          all_goals
            simp only [toH, dif_neg hxord, dif_neg hyord] at hxy'
            simp [hea1_ne_e2, hea1_ne_f, hea1_ne_e4, heb1_ne_e2, heb1_ne_f, heb1_ne_e4,
                  hea2_ne_e2, hea2_ne_f, hea2_ne_e4, heb2_ne_e2, heb2_ne_f, heb2_ne_e4,
                  hea1_ne_ea2.symm, heb1_ne_ea2.symm, hea1_ne_eb2.symm, heb1_ne_eb2.symm] at hxy'
        · rcases hy7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hy.1 hf_not
          · simp only [toH, dif_neg hxord, dif_neg hyord] at hxy'; simp [hea1_ne_e2, hea1_ne_f, hea1_ne_e4] at hxy'
          · simp only [toH, dif_neg hxord, dif_neg hyord] at hxy'; simp [hea1_ne_e2, hea1_ne_f, hea1_ne_e4] at hxy'
          · rfl
          · exact absurd ⟨hx.1, hy.1⟩ hnot_both_ab1
          · simp only [toH, dif_neg hxord, dif_neg hyord] at hxy'; simp [hea1_ne_e2, hea1_ne_f, hea1_ne_e4, hea2_ne_e2, hea2_ne_f, hea2_ne_e4, hea1_ne_ea2.symm, heb1_ne_ea2.symm] at hxy'
          · simp only [toH, dif_neg hxord, dif_neg hyord] at hxy'; simp [hea1_ne_e2, hea1_ne_f, hea1_ne_e4, heb2_ne_e2, heb2_ne_f, heb2_ne_e4, hea1_ne_eb2.symm, heb1_ne_eb2.symm] at hxy'
        · rcases hy7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hy.1 hf_not
          · simp only [toH, dif_neg hxord, dif_neg hyord] at hxy'; simp [heb1_ne_e2, heb1_ne_f, heb1_ne_e4] at hxy'
          · simp only [toH, dif_neg hxord, dif_neg hyord] at hxy'; simp [heb1_ne_e2, heb1_ne_f, heb1_ne_e4] at hxy'
          · exact absurd ⟨hy.1, hx.1⟩ hnot_both_ab1
          · rfl
          · simp only [toH, dif_neg hxord, dif_neg hyord] at hxy'; simp [heb1_ne_e2, heb1_ne_f, heb1_ne_e4, hea2_ne_e2, hea2_ne_f, hea2_ne_e4, hea1_ne_ea2.symm, heb1_ne_ea2.symm] at hxy'
          · simp only [toH, dif_neg hxord, dif_neg hyord] at hxy'; simp [heb1_ne_e2, heb1_ne_f, heb1_ne_e4, heb2_ne_e2, heb2_ne_f, heb2_ne_e4, hea1_ne_eb2.symm, heb1_ne_eb2.symm] at hxy'
        · rcases hy7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hy.1 hf_not
          · simp only [toH, dif_neg hxord, dif_neg hyord] at hxy'; simp [hea2_ne_e2, hea2_ne_f, hea2_ne_e4, hea1_ne_ea2.symm, heb1_ne_ea2.symm] at hxy'
          · simp only [toH, dif_neg hxord, dif_neg hyord] at hxy'; simp [hea2_ne_e2, hea2_ne_f, hea2_ne_e4, hea1_ne_ea2.symm, heb1_ne_ea2.symm] at hxy'
          · simp only [toH, dif_neg hxord, dif_neg hyord] at hxy'; simp [hea1_ne_e2, hea1_ne_f, hea1_ne_e4, hea2_ne_e2, hea2_ne_f, hea2_ne_e4, hea1_ne_ea2.symm, heb1_ne_ea2.symm] at hxy'
          · simp only [toH, dif_neg hxord, dif_neg hyord] at hxy'; simp [heb1_ne_e2, heb1_ne_f, heb1_ne_e4, hea2_ne_e2, hea2_ne_f, hea2_ne_e4, hea1_ne_ea2.symm, heb1_ne_ea2.symm] at hxy'
          · rfl
          · exact absurd ⟨hx.1, hy.1⟩ hnot_both_ab2
        · rcases hy7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hy.1 hf_not
          · simp only [toH, dif_neg hxord, dif_neg hyord] at hxy'; simp [heb2_ne_e2, heb2_ne_f, heb2_ne_e4, hea1_ne_eb2.symm, heb1_ne_eb2.symm] at hxy'
          · simp only [toH, dif_neg hxord, dif_neg hyord] at hxy'; simp [heb2_ne_e2, heb2_ne_f, heb2_ne_e4, hea1_ne_eb2.symm, heb1_ne_eb2.symm] at hxy'
          · simp only [toH, dif_neg hxord, dif_neg hyord] at hxy'; simp [hea1_ne_e2, hea1_ne_f, hea1_ne_e4, heb2_ne_e2, heb2_ne_f, heb2_ne_e4, hea1_ne_eb2.symm, heb1_ne_eb2.symm] at hxy'
          · simp only [toH, dif_neg hxord, dif_neg hyord] at hxy'; simp [heb1_ne_e2, heb1_ne_f, heb1_ne_e4, heb2_ne_e2, heb2_ne_f, heb2_ne_e4, hea1_ne_eb2.symm, heb1_ne_eb2.symm] at hxy'
          · exact absurd ⟨hy.1, hx.1⟩ hnot_both_ab2
          · rfl
  -- Now account for e₁ and e₃
  have hcut_sub : mgCut G S ⊆ nonD ∪ (if buv ≠ bu1 then {e₁} else ∅) ∪ (if buv ≠ bv1 then {e₃} else ∅) := by
    intro e he
    by_cases h1 : e = e₁
    · subst h1
      have hne : buv ≠ bu1 := by
        intro heq; rw [mem_mgCut_iff] at he
        rcases he with ⟨p, q, hpq, hp, hq⟩; rw [he₁, Sym2.eq_iff] at hpq
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hext_u] at hp; rw [hext_u1] at hq; exact hq (heq ▸ hp)
        · rw [hext_u1] at hp; rw [hext_u] at hq; exact hq (heq.symm ▸ hp)
      simp [hne]
    · by_cases h3 : e = e₃
      · subst h3
        have hne : buv ≠ bv1 := by
          intro heq; rw [mem_mgCut_iff] at he
          rcases he with ⟨p, q, hpq, hp, hq⟩; rw [he₃, Sym2.eq_iff] at hpq
          rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hext_v] at hp; rw [hext_v1] at hq; exact hq (heq ▸ hp)
          · rw [hext_v1] at hp; rw [hext_v] at hq; exact hq (heq.symm ▸ hp)
        simp [hne]
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_sdiff.2 ⟨he, by simp [h1, h3]⟩))))
  calc (mgCut G S).card
      ≤ (nonD ∪ (if buv ≠ bu1 then {e₁} else ∅) ∪ (if buv ≠ bv1 then {e₃} else ∅)).card := Finset.card_le_card hcut_sub
    _ ≤ (nonD ∪ (if buv ≠ bu1 then {e₁} else ∅)).card + (if buv ≠ bv1 then ({e₃} : Finset _).card else 0) := by
        by_cases c2 : buv = bv1
        · simp [c2]
        · simp only [ne_eq, c2, not_false_eq_true, ↓reduceIte]
          exact Finset.card_union_le _ _
    _ ≤ nonD.card + (if buv ≠ bu1 then 1 else 0) + (if buv ≠ bv1 then 1 else 0) := by
        have h1 : (nonD ∪ if buv ≠ bu1 then ({e₁} : Finset _) else ∅).card ≤
            nonD.card + (if buv ≠ bu1 then 1 else 0) := by
          by_cases c1 : buv = bu1
          · simp [c1]
          · simp only [ne_eq, c1, not_false_eq_true, ↓reduceIte]
            simpa using Finset.card_union_le nonD {e₁}
        by_cases c2 : buv = bv1
        · rw [if_neg (not_not.2 c2), if_neg (not_not.2 c2)]; omega
        · rw [if_pos c2, if_pos c2, Finset.card_singleton]; omega
    _ ≤ (mgCut H T).card + (if buv ≠ bu1 then 1 else 0) + (if buv ≠ bv1 then 1 else 0) := by omega

private lemma case1_edgeConnected3 {n : ℕ} (G : CubicMultigraph n)
    (H : CubicMultigraph (n - 4))
    (hn : 8 ≤ n) (he4 : mgEssentiallyFourEdgeConnected G)
    (hHsimp : mgSimple H ∅) (hHcubic : mgCubic H)
    {f e₁ e₂ e₃ e₄ ea₁ eb₁ ea₂ eb₂ : Fin G.edgeCount}
    {u v u₁ u₂ v₁ v₂ a₁ b₁ a₂ b₂ : Fin n}
    (hf : G.endpoints f = s(u, v))
    (he₁ : G.endpoints e₁ = s(u, u₁)) (he₂ : G.endpoints e₂ = s(u, u₂))
    (he₃ : G.endpoints e₃ = s(v, v₁)) (he₄ : G.endpoints e₄ = s(v, v₂))
    (hea₁ : G.endpoints ea₁ = s(u₁, a₁)) (heb₁ : G.endpoints eb₁ = s(u₁, b₁))
    (hea₂ : G.endpoints ea₂ = s(v₁, a₂)) (heb₂ : G.endpoints eb₂ = s(v₁, b₂))
    (huv : u ≠ v) (huu1 : u ≠ u₁) (huu2 : u ≠ u₂) (huv1 : u ≠ v₁) (huv2 : u ≠ v₂)
    (hvu1 : v ≠ u₁) (hvu2 : v ≠ u₂) (hvv1 : v ≠ v₁) (hvv2 : v ≠ v₂)
    (hu1u2 : u₁ ≠ u₂) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v1 : u₂ ≠ v₁) (hv1v2 : v₁ ≠ v₂)
    (hua1 : u ≠ a₁) (hub1 : u ≠ b₁) (hu1a1 : u₁ ≠ a₁) (hu1b1 : u₁ ≠ b₁)
    (ha1_ne_v : a₁ ≠ v) (hb1_ne_v : b₁ ≠ v) (ha1_ne_v1 : a₁ ≠ v₁) (hb1_ne_v1 : b₁ ≠ v₁)
    (hva2 : v ≠ a₂) (hvb2 : v ≠ b₂) (hv1a2 : v₁ ≠ a₂) (hv1b2 : v₁ ≠ b₂)
    (ha2_ne_u : a₂ ≠ u) (hb2_ne_u : b₂ ≠ u) (ha2_ne_u1 : a₂ ≠ u₁) (hb2_ne_u1 : b₂ ≠ u₁)
    (hnobad : ¬ HasBadCut G u v u₂ v₂ u₁ v₁)
    (hret2 : ∀ w : Fin n, w ∈ ({u, v, u₁, v₁} : Finset (Fin n)) → mgRetainedDegree G {e₁, e₃} w = 2)
    (hu2_ret : mgRetainedDegree G {e₁, e₃} u₂ = 3) (hv2_ret : mgRetainedDegree G {e₁, e₃} v₂ = 3)
    (ha1_ret : mgRetainedDegree G {e₁, e₃} a₁ = 3) (hb1_ret : mgRetainedDegree G {e₁, e₃} b₁ = 3)
    (ha2_ret : mgRetainedDegree G {e₁, e₃} a₂ = 3) (hb2_ret : mgRetainedDegree G {e₁, e₃} b₂ = 3)
    (eV : Fin (n - 4) ≃ {w : Fin n // mgRetainedDegree G {e₁, e₃} w = 3})
    (eE : Fin H.edgeCount ≃ {e : Fin G.edgeCount // e ∈ Finset.univ.filter (fun e => e ∉ ({e₁, e₃, f, e₂, e₄, ea₁, eb₁, ea₂, eb₂} : Finset (Fin G.edgeCount)))} ⊕ Fin 3)
    (hord_ret : ∀ e ∈ Finset.univ.filter (fun e => e ∉ ({e₁, e₃, f, e₂, e₄, ea₁, eb₁, ea₂, eb₂} : Finset (Fin G.edgeCount))), ∀ w ∈ G.endpoints e, mgRetainedDegree G {e₁, e₃} w = 3)
    (ordPair : {e : Fin G.edgeCount // e ∈ Finset.univ.filter (fun e => e ∉ ({e₁, e₃, f, e₂, e₄, ea₁, eb₁, ea₂, eb₂} : Finset (Fin G.edgeCount)))} → Fin n × Fin n)
    (hordPair : ∀ e, G.endpoints e.val = s((ordPair e).1, (ordPair e).2))
    (hHend_inl : ∀ e, H.endpoints (eE.symm (Sum.inl e)) =
      s(eV.symm ⟨(ordPair e).1, hord_ret e.val e.property _ (by rw [hordPair e]; simp)⟩,
        eV.symm ⟨(ordPair e).2, hord_ret e.val e.property _ (by rw [hordPair e]; simp)⟩))
    (hHend_0 : H.endpoints (eE.symm (Sum.inr 0)) = s(eV.symm ⟨u₂, hu2_ret⟩, eV.symm ⟨v₂, hv2_ret⟩))
    (hHend_1 : H.endpoints (eE.symm (Sum.inr 1)) = s(eV.symm ⟨a₁, ha1_ret⟩, eV.symm ⟨b₁, hb1_ret⟩))
    (hHend_2 : H.endpoints (eE.symm (Sum.inr 2)) = s(eV.symm ⟨a₂, ha2_ret⟩, eV.symm ⟨b₂, hb2_ret⟩))
    (hea1_ne_f : ea₁ ≠ f) (heb1_ne_f : eb₁ ≠ f) (hea2_ne_f : ea₂ ≠ f) (heb2_ne_f : eb₂ ≠ f)
    (hea1_ne_e2 : ea₁ ≠ e₂) (heb1_ne_e2 : eb₁ ≠ e₂) (hea2_ne_e2 : ea₂ ≠ e₂) (heb2_ne_e2 : eb₂ ≠ e₂)
    (hea1_ne_e4 : ea₁ ≠ e₄) (heb1_ne_e4 : eb₁ ≠ e₄) (hea2_ne_e4 : ea₂ ≠ e₄) (heb2_ne_e4 : eb₂ ≠ e₄)
    (hea1_ne_ea2 : ea₁ ≠ ea₂) (hea1_ne_eb2 : ea₁ ≠ eb₂) (heb1_ne_ea2 : eb₁ ≠ ea₂) (heb1_ne_eb2 : eb₁ ≠ eb₂) :
    mgEdgeConnected H 3 := by
  classical
  let X : Finset (Fin n) := {u, v, u₁, v₁}
  let spec : Finset (Fin G.edgeCount) := {e₁, e₃, f, e₂, e₄, ea₁, eb₁, ea₂, eb₂}
  let E_ord : Finset (Fin G.edgeCount) := Finset.univ.filter (fun e => e ∉ spec)
  let liftV (w : Fin n) (hw : mgRetainedDegree G {e₁, e₃} w = 3) : Fin (n - 4) := eV.symm ⟨w, hw⟩
  apply edgeConnected3_of_cut_ge3 H (by omega)
  intro T hT1 hTlt
  by_contra hlt3
  have hTcut2 : (mgCut H T).card ≤ 2 := by omega
  -- First show 2 <= T.card and T.card + 2 <= n - 4 (since H is cubic and simple)
  have hTge2 : 2 ≤ T.card := by
    by_contra h1
    have hTeq1 : T.card = 1 := by omega
    have hbal := cut_add_two_internal H hHsimp hHcubic T
    have hint0 : (mgInternal H T).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj; rw [mem_mgInternal_iff] at hj
      rcases sym2_exists_eq (H.endpoints j) with ⟨x, y, hxy⟩
      have hne := endpoints_ne_of_simple H hHsimp hxy
      have hx := hj x (by rw [hxy]; simp)
      have hy := hj y (by rw [hxy]; simp)
      rcases Finset.card_eq_one.1 hTeq1 with ⟨z, hz⟩
      rw [hz, Finset.mem_singleton] at hx hy
      exact hne (hx.trans hy.symm)
    omega
  have hTle : T.card + 2 ≤ n - 4 := by
    by_contra h1
    have hTceq1 : Tᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin]; omega
    have hbal := cut_add_two_internal H hHsimp hHcubic Tᶜ
    have hint0 : (mgInternal H Tᶜ).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj; rw [mem_mgInternal_iff] at hj
      rcases sym2_exists_eq (H.endpoints j) with ⟨x, y, hxy⟩
      have hne := endpoints_ne_of_simple H hHsimp hxy
      have hx := hj x (by rw [hxy]; simp)
      have hy := hj y (by rw [hxy]; simp)
      rcases Finset.card_eq_one.1 hTceq1 with ⟨z, hz⟩
      rw [hz, Finset.mem_singleton] at hx hy
      exact hne (hx.trans hy.symm)
    rw [mgCut_compl] at hbal
    omega
  -- Extend T to S(buv, bu1, bv1) ⊆ Fin n
  let TG : Finset (Fin n) := T.image (fun x => (eV x).val)
  have hTG_mem : ∀ (w : Fin n) (hw : mgRetainedDegree G {e₁, e₃} w = 3),
      w ∈ TG ↔ liftV w hw ∈ T := by
    intro w hw
    simp only [TG, Finset.mem_image, liftV]
    constructor
    · rintro ⟨x, hx, hxw⟩
      have : x = eV.symm ⟨w, hw⟩ := by apply eV.injective; apply Subtype.ext; simpa using hxw
      rwa [← this]
    · intro h; exact ⟨eV.symm ⟨w, hw⟩, h, by simp⟩
  have hTG_disj : Disjoint TG X := by
    rw [Finset.disjoint_left]
    intro w hwTG hwX
    rcases Finset.mem_image.1 hwTG with ⟨x, _, rfl⟩
    have h3 := (eV x).property
    have h2 := hret2 (eV x).val hwX
    omega
  have hTG_card : TG.card = T.card := by
    rw [Finset.card_image_of_injective]
    intro x y hxy; exact eV.injective (Subtype.ext hxy)
  let extS (buv bu1 bv1 : Bool) : Finset (Fin n) :=
    TG ∪ (if buv then {u, v} else ∅) ∪ (if bu1 then {u₁} else ∅) ∪ (if bv1 then {v₁} else ∅)
  have hext_mem_TG : ∀ buv bu1 bv1 (w : Fin n), w ∉ X → (w ∈ extS buv bu1 bv1 ↔ w ∈ TG) := by
    intro buv bu1 bv1 w hwX
    simp only [extS, Finset.mem_union]
    have h1 : w ∉ (if buv then ({u, v} : Finset (Fin n)) else ∅) := by
      split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, not_or, not_false_eq_true]
      exact ⟨fun h => hwX (by rw [h]; simp [X]), fun h => hwX (by rw [h]; simp [X])⟩
    have h2 : w ∉ (if bu1 then ({u₁} : Finset (Fin n)) else ∅) := by
      split_ifs <;> simp [X] at hwX ⊢; exact hwX.2.2.1
    have h3 : w ∉ (if bv1 then ({v₁} : Finset (Fin n)) else ∅) := by
      split_ifs <;> simp [X] at hwX ⊢; exact hwX.2.2.2
    tauto
  have hext_u : ∀ buv bu1 bv1, u ∈ extS buv bu1 bv1 ↔ buv = true := by
    intro buv bu1 bv1
    have huTG : u ∉ TG := fun h => Finset.disjoint_left.1 hTG_disj h (by simp [X])
    cases buv <;> cases bu1 <;> cases bv1 <;> simp [extS, huTG, huu1, huv1]
  have hext_v : ∀ buv bu1 bv1, v ∈ extS buv bu1 bv1 ↔ buv = true := by
    intro buv bu1 bv1
    have hvTG : v ∉ TG := fun h => Finset.disjoint_left.1 hTG_disj h (by simp [X])
    cases buv <;> cases bu1 <;> cases bv1 <;> simp [extS, hvTG, hvu1, hvv1]
  have hext_u1 : ∀ buv bu1 bv1, u₁ ∈ extS buv bu1 bv1 ↔ bu1 = true := by
    intro buv bu1 bv1
    have hu1TG : u₁ ∉ TG := fun h => Finset.disjoint_left.1 hTG_disj h (by simp [X])
    cases buv <;> cases bu1 <;> cases bv1 <;> simp [extS, hu1TG, huu1.symm, hvu1.symm, hu1v1]
  have hext_v1 : ∀ buv bu1 bv1, v₁ ∈ extS buv bu1 bv1 ↔ bv1 = true := by
    intro buv bu1 bv1
    have hv1TG : v₁ ∉ TG := fun h => Finset.disjoint_left.1 hTG_disj h (by simp [X])
    cases buv <;> cases bu1 <;> cases bv1 <;> simp [extS, hv1TG, huv1.symm, hvv1.symm, hu1v1.symm]
  have hext_card : ∀ buv bu1 bv1, 2 ≤ (extS buv bu1 bv1).card ∧ (extS buv bu1 bv1).card + 2 ≤ n := by
    intro buv bu1 bv1
    have hge : TG.card ≤ (extS buv bu1 bv1).card := Finset.card_le_card (by intro x hx; simp [extS, hx])
    have hle : (extS buv bu1 bv1).card ≤ TG.card + 4 := by
      have hsub : extS buv bu1 bv1 ⊆ TG ∪ X := by
        intro x hx; simp only [extS, Finset.mem_union] at hx
        rcases hx with ((hx | hx) | hx) | hx
        · exact Finset.mem_union_left _ hx
        · apply Finset.mem_union_right; split_ifs at hx
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [X]
          · exact absurd hx (Finset.notMem_empty _)
        · apply Finset.mem_union_right; split_ifs at hx
          · simp only [Finset.mem_singleton] at hx; rw [hx]; simp [X]
          · exact absurd hx (Finset.notMem_empty _)
        · apply Finset.mem_union_right; split_ifs at hx
          · simp only [Finset.mem_singleton] at hx; rw [hx]; simp [X]
          · exact absurd hx (Finset.notMem_empty _)
      have hX4 : X.card = 4 := by
        repeat (rw [Finset.card_insert_of_notMem]; swap; · simp [huv, huu1, huv1, hvu1, hvv1, hu1v1])
        simp
      calc (extS buv bu1 bv1).card ≤ (TG ∪ X).card := Finset.card_le_card hsub
        _ ≤ TG.card + X.card := Finset.card_union_le _ _
        _ = TG.card + 4 := by rw [hX4]
    omega
  -- Core bound: for any compatible (buv, bu1, bv1), |mgCut G (extS)| <= |mgCut H T| + [buv!=bu1] + [buv!=bv1]
  have hcompat_bound := case1_compat_bound G H hf he₁ he₂ he₃ he₄ hea₁ heb₁ hea₂ heb₂
    huu2 huv2 hvu2 hvv2 hu1u2 hu1v2 hu2v1 hv1v2
    hua1 hub1 hu1a1 hu1b1 ha1_ne_v hb1_ne_v ha1_ne_v1 hb1_ne_v1
    hva2 hvb2 hv1a2 hv1b2 ha2_ne_u hb2_ne_u ha2_ne_u1 hb2_ne_u1
    hret2 hu2_ret hv2_ret ha1_ret hb1_ret ha2_ret hb2_ret
    eV eE hord_ret ordPair hordPair hHend_inl hHend_0 hHend_1 hHend_2
    hea1_ne_f heb1_ne_f hea2_ne_f heb2_ne_f
    hea1_ne_e2 heb1_ne_e2 hea2_ne_e2 heb2_ne_e2
    hea1_ne_e4 heb1_ne_e4 hea2_ne_e4 heb2_ne_e4
    hea1_ne_ea2 hea1_ne_eb2 heb1_ne_ea2 heb1_ne_eb2
    T extS hext_mem_TG hext_u hext_v hext_u1 hext_v1 hTG_mem
  -- Now pick compatible (buv, bu1, bv1) to derive HasBadCut G u v u₂ v₂ u₁ v₁!
  have hforce : ∀ buv bu1 bv1 : Bool,
      ((u₂ ∈ TG ∧ v₂ ∈ TG) → buv = true) → ((u₂ ∉ TG ∧ v₂ ∉ TG) → buv = false) →
      ((a₁ ∈ TG ∧ b₁ ∈ TG) → bu1 = true) → ((a₁ ∉ TG ∧ b₁ ∉ TG) → bu1 = false) →
      ((a₂ ∈ TG ∧ b₂ ∈ TG) → bv1 = true) → ((a₂ ∉ TG ∧ b₂ ∉ TG) → bv1 = false) →
      buv ≠ bu1 ∧ buv ≠ bv1 ∧ (mgCut G (extS buv bu1 bv1)).card = 4 := by
    intro buv bu1 bv1 h1 h2 h3 h4 h5 h6
    have hbd := hcompat_bound buv bu1 bv1 h1 h2 h3 h4 h5 h6
    have hcd := hext_card buv bu1 bv1
    have hge4 := he4.2 (extS buv bu1 bv1) hcd.1 hcd.2
    by_cases c1 : buv = bu1 <;> by_cases c2 : buv = bv1
    · rw [if_neg (not_not.2 c1), if_neg (not_not.2 c2)] at hbd; omega
    · rw [if_neg (not_not.2 c1), if_pos c2] at hbd; omega
    · rw [if_pos c1, if_neg (not_not.2 c2)] at hbd; omega
    · rw [if_pos c1, if_pos c2] at hbd; exact ⟨c1, c2, by omega⟩
  -- Deduce u₂ ∈ TG ↔ v₂ ∈ TG
  obtain ⟨bu1_0, hbu1_0T, hbu1_0F⟩ : ∃ b : Bool, ((a₁ ∈ TG ∧ b₁ ∈ TG) → b = true) ∧ ((a₁ ∉ TG ∧ b₁ ∉ TG) → b = false) := by
    by_cases h : a₁ ∈ TG ∧ b₁ ∈ TG
    · exact ⟨true, fun _ => rfl, fun hf => absurd h.1 hf.1⟩
    · exact ⟨false, fun ht => absurd ht h, fun _ => rfl⟩
  obtain ⟨bv1_0, hbv1_0T, hbv1_0F⟩ : ∃ b : Bool, ((a₂ ∈ TG ∧ b₂ ∈ TG) → b = true) ∧ ((a₂ ∉ TG ∧ b₂ ∉ TG) → b = false) := by
    by_cases h : a₂ ∈ TG ∧ b₂ ∈ TG
    · exact ⟨true, fun _ => rfl, fun hf => absurd h.1 hf.1⟩
    · exact ⟨false, fun ht => absurd ht h, fun _ => rfl⟩
  have huv_same : u₂ ∈ TG ↔ v₂ ∈ TG := by
    by_contra hdiff
    have hnt : ¬ (u₂ ∈ TG ∧ v₂ ∈ TG) := fun ⟨h1, h2⟩ => hdiff ⟨fun _ => h2, fun _ => h1⟩
    have hnf : ¬ (u₂ ∉ TG ∧ v₂ ∉ TG) := fun ⟨h1, h2⟩ => hdiff ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    have hf1 := hforce bu1_0 bu1_0 bv1_0 (fun h => absurd h hnt) (fun h => absurd h hnf) hbu1_0T hbu1_0F hbv1_0T hbv1_0F
    exact hf1.1 rfl
  by_cases hu2 : u₂ ∈ TG
  · have hv2 : v₂ ∈ TG := huv_same.1 hu2
    have hf := hforce true bu1_0 bv1_0 (fun _ => rfl) (fun h => absurd hu2 h.1) hbu1_0T hbu1_0F hbv1_0T hbv1_0F
    have hbu1f : bu1_0 = false := by cases bu1_0; rfl; exact absurd rfl hf.1
    have hbv1f : bv1_0 = false := by cases bv1_0; rfl; exact absurd rfl hf.2.1
    have hcd := hext_card true bu1_0 bv1_0
    apply hnobad
    refine ⟨extS true bu1_0 bv1_0, hcd.1, hcd.2, hf.2.2,
      (hext_u _ _ _).2 rfl, (hext_v _ _ _).2 rfl,
      (hext_mem_TG _ _ _ u₂ (by simp [X, huu2.symm, hvu2.symm, hu1u2.symm, hu2v1])).2 hu2,
      (hext_mem_TG _ _ _ v₂ (by simp [X, huv2.symm, hvv2.symm, hu1v2.symm, hv1v2.symm])).2 hv2,
      by rw [hext_u1, hbu1f]; simp, by rw [hext_v1, hbv1f]; simp⟩
  · have hv2 : v₂ ∉ TG := fun h => hu2 (huv_same.2 h)
    obtain ⟨bu1_1, hbu1_1T, hbu1_1F⟩ : ∃ b : Bool, ((a₁ ∈ TG ∧ b₁ ∈ TG) → b = true) ∧ ((a₁ ∉ TG ∧ b₁ ∉ TG) → b = false) := by
      by_cases h : a₁ ∈ TG ∨ b₁ ∈ TG
      · exact ⟨true, fun _ => rfl, fun hf => by rcases h with h | h; exact absurd h hf.1; exact absurd h hf.2⟩
      · exact ⟨false, fun ht => absurd (Or.inl ht.1) h, fun _ => rfl⟩
    obtain ⟨bv1_1, hbv1_1T, hbv1_1F⟩ : ∃ b : Bool, ((a₂ ∈ TG ∧ b₂ ∈ TG) → b = true) ∧ ((a₂ ∉ TG ∧ b₂ ∉ TG) → b = false) := by
      by_cases h : a₂ ∈ TG ∨ b₂ ∈ TG
      · exact ⟨true, fun _ => rfl, fun hf => by rcases h with h | h; exact absurd h hf.1; exact absurd h hf.2⟩
      · exact ⟨false, fun ht => absurd (Or.inl ht.1) h, fun _ => rfl⟩
    have hf := hforce false bu1_1 bv1_1 (fun h => absurd h.1 hu2) (fun _ => rfl) hbu1_1T hbu1_1F hbv1_1T hbv1_1F
    have hbu1t : bu1_1 = true := by cases bu1_1; exact absurd rfl hf.1; rfl
    have hbv1t : bv1_1 = true := by cases bv1_1; exact absurd rfl hf.2.1; rfl
    have hcd := hext_card false bu1_1 bv1_1
    have hS := extS false bu1_1 bv1_1
    have hSc1 : 2 ≤ (extS false bu1_1 bv1_1)ᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
    have hSc2 : (extS false bu1_1 bv1_1)ᶜ.card + 2 ≤ n := by rw [Finset.card_compl, Fintype.card_fin]; omega
    have hSccut : (mgCut G (extS false bu1_1 bv1_1)ᶜ).card = 4 := by rw [mgCut_compl]; exact hf.2.2
    apply hnobad
    refine ⟨(extS false bu1_1 bv1_1)ᶜ, hSc1, hSc2, hSccut,
      Finset.mem_compl.2 (by rw [hext_u]; simp),
      Finset.mem_compl.2 (by rw [hext_v]; simp),
      Finset.mem_compl.2 (by rw [hext_mem_TG _ _ _ u₂ (by simp [X, huu2.symm, hvu2.symm, hu1u2.symm, hu2v1])]; exact hu2),
      Finset.mem_compl.2 (by rw [hext_mem_TG _ _ _ v₂ (by simp [X, huv2.symm, hvv2.symm, hu1v2.symm, hv1v2.symm])]; exact hv2),
      by simp [hext_u1, hbu1t], by simp [hext_v1, hbv1t]⟩

private lemma case1_no_u2v2 {n : ℕ} (G : CubicMultigraph n)
    (hn : 8 ≤ n) (hsimp : mgSimple G ∅) (hcubic : mgCubic G) (he4 : mgEssentiallyFourEdgeConnected G)
    {f e₂ e₄ : Fin G.edgeCount} {u v u₁ u₂ v₁ v₂ : Fin n}
    (hf : G.endpoints f = s(u, v)) (he₂ : G.endpoints e₂ = s(u, u₂)) (he₄ : G.endpoints e₄ = s(v, v₂))
    (huv : u ≠ v) (huu1 : u ≠ u₁) (huu2 : u ≠ u₂) (huv1 : u ≠ v₁) (huv2 : u ≠ v₂)
    (hvu1 : v ≠ u₁) (hvu2 : v ≠ u₂) (hvv1 : v ≠ v₁) (hvv2 : v ≠ v₂)
    (hu1u2 : u₁ ≠ u₂) (hu1v2 : u₁ ≠ v₂) (hu2v1 : u₂ ≠ v₁) (hu2v2 : u₂ ≠ v₂) (hv1v2 : v₁ ≠ v₂)
    (hf_ne_e2 : f ≠ e₂) (hf_ne_e4 : f ≠ e₄) (he2_ne_e4 : e₂ ≠ e₄)
    (hnobad : ¬ HasBadCut G u v u₂ v₂ u₁ v₁) : ¬ mgAdj G u₂ v₂ := by
  have hpair_ne : ∀ {x₁ y₁ x₂ y₂ : Fin n} {p q : Fin G.edgeCount},
      G.endpoints p = s(x₁, y₁) → G.endpoints q = s(x₂, y₂) →
      (x₁ ≠ x₂ ∨ y₁ ≠ y₂) → (x₁ ≠ y₂ ∨ y₁ ≠ x₂) → p ≠ q := by
    intro _ _ _ _ p q hp hq h1 h2 heq
    subst heq; rw [hp] at hq; rw [Sym2.eq_iff] at hq
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h1 with h | h <;> exact h rfl
    · rcases h2 with h | h <;> exact h rfl
  rintro ⟨e, he⟩
  apply hnobad
  let S : Finset (Fin n) := {u, v, u₂, v₂}
  have hScard : S.card = 4 := by
    repeat (rw [Finset.card_insert_of_notMem]; swap; · simp [huv, huu2, huv2, hvu2, hvv2, hu2v2])
    simp
  have hne_e : e ≠ f ∧ e ≠ e₂ ∧ e ≠ e₄ := by
    refine ⟨hpair_ne he hf (Or.inl huu2.symm) (Or.inl hvu2.symm),
            hpair_ne he he₂ (Or.inl huu2.symm) (Or.inr huv2.symm),
            hpair_ne he he₄ (Or.inl hvu2.symm) (Or.inl hu2v2)⟩
  have hsub : ({f, e₂, e₄, e} : Finset (Fin G.edgeCount)) ⊆ mgInternal G S := by
    intro x hx; rw [mem_mgInternal_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · intro w hw; rw [hf, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [S]
    · intro w hw; rw [he₂, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [S]
    · intro w hw; rw [he₄, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [S]
    · intro w hw; rw [he, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [S]
  have h4int : 4 ≤ (mgInternal G S).card := by
    have hc : ({f, e₂, e₄, e} : Finset (Fin G.edgeCount)).card = 4 := by
      repeat (rw [Finset.card_insert_of_notMem]; swap; · simp [hf_ne_e2, hf_ne_e4, he2_ne_e4, hne_e.1.symm, hne_e.2.1.symm, hne_e.2.2.symm])
      simp
    rw [← hc]; exact Finset.card_le_card hsub
  have hbal := cut_add_two_internal G hsimp hcubic S
  have hge4 := he4.2 S (by omega) (by omega)
  refine ⟨S, by omega, by omega, by omega, by simp [S], by simp [S], by simp [S], by simp [S],
    by simp [S, huu1.symm, hvu1.symm, hu1u2, hu1v2], by simp [S, huv1.symm, hvv1.symm, hu2v1.symm, hv1v2]⟩

private lemma case1_ne_ab {n : ℕ} (G : CubicMultigraph n)
    (hn : 8 ≤ n) (hsimp : mgSimple G ∅) (hcubic : mgCubic G) (he4 : mgEssentiallyFourEdgeConnected G)
    {e₁ e₂ e₃ e₄ ea₁ eb₁ ea₂ eb₂ : Fin G.edgeCount} {u v u₁ u₂ v₁ v₂ a₁ b₁ a₂ b₂ : Fin n}
    (he₁ : G.endpoints e₁ = s(u, u₁)) (he₂ : G.endpoints e₂ = s(u, u₂))
    (he₃ : G.endpoints e₃ = s(v, v₁)) (he₄ : G.endpoints e₄ = s(v, v₂))
    (hea₁ : G.endpoints ea₁ = s(u₁, a₁)) (heb₁ : G.endpoints eb₁ = s(u₁, b₁))
    (hea₂ : G.endpoints ea₂ = s(v₁, a₂)) (heb₂ : G.endpoints eb₂ = s(v₁, b₂))
    (huu1 : u ≠ u₁) (huv1 : u ≠ v₁) (hvu1 : v ≠ u₁) (hvv1 : v ≠ v₁)
    (hu1u2 : u₁ ≠ u₂) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂) (hu2v1 : u₂ ≠ v₁) (hv1v2 : v₁ ≠ v₂)
    (hua1 : u ≠ a₁) (hub1 : u ≠ b₁) (hu1a1 : u₁ ≠ a₁) (hu1b1 : u₁ ≠ b₁) (ha1b1 : a₁ ≠ b₁)
    (ha1_ne_v : a₁ ≠ v) (hb1_ne_v : b₁ ≠ v) (ha1_ne_v1 : a₁ ≠ v₁) (hb1_ne_v1 : b₁ ≠ v₁)
    (hea1b1 : ea₁ ≠ eb₁) (hea2b2 : ea₂ ≠ eb₂)
    (hea1_ne_ea2 : ea₁ ≠ ea₂) (hea1_ne_eb2 : ea₁ ≠ eb₂) (heb1_ne_ea2 : eb₁ ≠ ea₂) (heb1_ne_eb2 : eb₁ ≠ eb₂)
    (hnobad : ¬ HasBadCut G u v u₂ v₂ u₁ v₁) : s(a₁, b₁) ≠ s(a₂, b₂) := by
  have hnotri : ∀ {a b c : Fin n}, mgAdj G a b → mgAdj G b c → mgAdj G c a → False :=
    fun hab hbc hca => no_triangle G hsimp hcubic he4 hn hab hbc hca
  intro heq
  apply hnobad
  let S' : Finset (Fin n) := {u₁, v₁, a₁, b₁}
  have hScard : S'.card = 4 := by
    repeat (rw [Finset.card_insert_of_notMem]; swap; · simp [hu1v1, hu1a1, hu1b1, ha1_ne_v1.symm, hb1_ne_v1.symm, ha1b1])
    simp
  have hsub : ({ea₁, eb₁, ea₂, eb₂} : Finset (Fin G.edgeCount)) ⊆ mgInternal G S' := by
    intro x hx; rw [mem_mgInternal_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · intro w hw; rw [hea₁, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [S']
    · intro w hw; rw [heb₁, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [S']
    · intro w hw; rw [hea₂, Sym2.mem_iff] at hw
      rcases hw with rfl | hw
      · simp [S']
      · rw [hw]
        have ha2m : a₂ ∈ s(a₁, b₁) := by rw [heq, Sym2.mem_iff]; exact Or.inl rfl
        rw [Sym2.mem_iff] at ha2m; rcases ha2m with h | h <;> simp [S', h]
    · intro w hw; rw [heb₂, Sym2.mem_iff] at hw
      rcases hw with rfl | hw
      · simp [S']
      · rw [hw]
        have hb2m : b₂ ∈ s(a₁, b₁) := by rw [heq, Sym2.mem_iff]; exact Or.inr rfl
        rw [Sym2.mem_iff] at hb2m; rcases hb2m with h | h <;> simp [S', h]
  have h4int : 4 ≤ (mgInternal G S').card := by
    have hc : ({ea₁, eb₁, ea₂, eb₂} : Finset (Fin G.edgeCount)).card = 4 := by
      repeat (rw [Finset.card_insert_of_notMem]; swap; · simp [hea1b1, hea1_ne_ea2, hea1_ne_eb2, heb1_ne_ea2, heb1_ne_eb2, hea2b2])
      simp
    rw [← hc]; exact Finset.card_le_card hsub
  have hbal := cut_add_two_internal G hsimp hcubic S'
  have hge4 := he4.2 S' (by omega) (by omega)
  have hcut4 : (mgCut G S'ᶜ).card = 4 := by rw [mgCut_compl]; omega
  have hu2_not : u₂ ∉ S' := by
    simp only [S', Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hu1u2.symm, hu2v1, ?_, ?_⟩
    · rintro rfl; exact hnotri ⟨e₁, he₁⟩ ⟨ea₁, hea₁⟩ ⟨e₂, by rw [he₂, Sym2.eq_swap]⟩
    · rintro rfl; exact hnotri ⟨e₁, he₁⟩ ⟨eb₁, heb₁⟩ ⟨e₂, by rw [he₂, Sym2.eq_swap]⟩
  have hv2_not : v₂ ∉ S' := by
    simp only [S', Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hu1v2.symm, hv1v2.symm, ?_, ?_⟩
    · intro h; subst h
      have hv2m : v₂ ∈ s(a₂, b₂) := by rw [← heq]; simp
      rw [Sym2.mem_iff] at hv2m
      rcases hv2m with rfl | rfl
      · exact hnotri ⟨e₃, he₃⟩ ⟨ea₂, hea₂⟩ ⟨e₄, by rw [he₄, Sym2.eq_swap]⟩
      · exact hnotri ⟨e₃, he₃⟩ ⟨eb₂, heb₂⟩ ⟨e₄, by rw [he₄, Sym2.eq_swap]⟩
    · intro h; subst h
      have hv2m : v₂ ∈ s(a₂, b₂) := by rw [← heq]; simp
      rw [Sym2.mem_iff] at hv2m
      rcases hv2m with rfl | rfl
      · exact hnotri ⟨e₃, he₃⟩ ⟨ea₂, hea₂⟩ ⟨e₄, by rw [he₄, Sym2.eq_swap]⟩
      · exact hnotri ⟨e₃, he₃⟩ ⟨eb₂, heb₂⟩ ⟨e₄, by rw [he₄, Sym2.eq_swap]⟩
  have hSc_card : S'ᶜ.card = n - 4 := by rw [Finset.card_compl, Fintype.card_fin, hScard]
  refine ⟨S'ᶜ, by omega, by omega, hcut4,
    Finset.mem_compl.2 (by simp [S', huu1, huv1, hua1, hub1]),
    Finset.mem_compl.2 (by simp [S', hvu1, hvv1, ha1_ne_v.symm, hb1_ne_v.symm]),
    Finset.mem_compl.2 hu2_not, Finset.mem_compl.2 hv2_not,
    by simp [S'], by simp [S']⟩

private lemma validPairReduction_of_not_adj_u1_v1 {n : ℕ} (G : CubicMultigraph n)
    (hn : 8 ≤ n) (hsimp : mgSimple G ∅) (hcubic : mgCubic G) (he4 : mgEssentiallyFourEdgeConnected G)
    {f e₁ e₂ e₃ e₄ : Fin G.edgeCount} {u v u₁ u₂ v₁ v₂ : Fin n}
    (hf : G.endpoints f = s(u, v))
    (he₁ : G.endpoints e₁ = s(u, u₁)) (he₂ : G.endpoints e₂ = s(u, u₂))
    (he₃ : G.endpoints e₃ = s(v, v₁)) (he₄ : G.endpoints e₄ = s(v, v₂))
    (huv : u ≠ v) (huu1 : u ≠ u₁) (huu2 : u ≠ u₂) (huv1 : u ≠ v₁) (huv2 : u ≠ v₂)
    (hvu1 : v ≠ u₁) (hvu2 : v ≠ u₂) (hvv1 : v ≠ v₁) (hvv2 : v ≠ v₂)
    (hu1u2 : u₁ ≠ u₂) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v1 : u₂ ≠ v₁) (hu2v2 : u₂ ≠ v₂) (hv1v2 : v₁ ≠ v₂)
    (hinc_u : ∀ e, u ∈ G.endpoints e ↔ e = f ∨ e = e₁ ∨ e = e₂)
    (hinc_v : ∀ e, v ∈ G.endpoints e ↔ e = f ∨ e = e₃ ∨ e = e₄)
    (hnadj : ¬ mgAdj G u₁ v₁)
    (hnobad : ¬ HasBadCut G u v u₂ v₂ u₁ v₁) :
    mgValidPairReduction G f {e₁, e₃} := by
  classical
  have hnotri : ∀ {a b c : Fin n}, mgAdj G a b → mgAdj G b c → mgAdj G c a → False := fun hab hbc hca => no_triangle G hsimp hcubic he4 hn hab hbc hca
  have hpair_ne : ∀ {x₁ y₁ x₂ y₂ : Fin n} {p q : Fin G.edgeCount},
      G.endpoints p = s(x₁, y₁) → G.endpoints q = s(x₂, y₂) →
      (x₁ ≠ x₂ ∨ y₁ ≠ y₂) → (x₁ ≠ y₂ ∨ y₁ ≠ x₂) → p ≠ q := by
    intro _ _ _ _ p q hp hq h1 h2 heq
    subst heq; rw [hp] at hq; rw [Sym2.eq_iff] at hq
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h1 with h | h <;> exact h rfl
    · rcases h2 with h | h <;> exact h rfl
  have he13 : e₁ ≠ e₃ := hpair_ne he₁ he₃ (Or.inl huv) (Or.inl huv1)
  have hDcard : ({e₁, e₃} : Finset (Fin G.edgeCount)).card = 2 := Finset.card_pair he13
  have hDmatch : mgMatching G {e₁, e₃} := by
    intro a ha b hb w hwa hwb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · rw [he₁, Sym2.mem_iff] at hwa; rw [he₃, Sym2.mem_iff] at hwb
      rcases hwa with rfl | rfl <;> rcases hwb with h | h
      · exact absurd h huv
      · exact absurd h huv1
      · exact absurd h.symm hvu1
      · exact absurd h hu1v1
    · rw [he₃, Sym2.mem_iff] at hwa; rw [he₁, Sym2.mem_iff] at hwb
      rcases hwa with rfl | rfl <;> rcases hwb with h | h
      · exact absurd h.symm huv
      · exact absurd h hvu1
      · exact absurd h.symm huv1
      · exact absurd h.symm hu1v1
    · rfl
  refine ⟨hDcard, hDmatch, ?_⟩
  -- Get the other 2 edges at u₁ and v₁
  rcases cubic_other_two_edges G hsimp hcubic (by rw [he₁, Sym2.eq_swap] : G.endpoints e₁ = s(u₁, u)) with
    ⟨ea₁, eb₁, a₁, b₁, hea₁, heb₁, he1a1, he1b1, hea1b1, _, hu1a1, hu1b1, hua1, hub1, ha1b1, hinc_u1⟩
  rcases cubic_other_two_edges G hsimp hcubic (by rw [he₃, Sym2.eq_swap] : G.endpoints e₃ = s(v₁, v)) with
    ⟨ea₂, eb₂, a₂, b₂, hea₂, heb₂, he3a2, he3b2, hea2b2, _, hv1a2, hv1b2, hva2, hvb2, ha2b2, hinc_v1⟩
  -- Show a₁, b₁, a₂, b₂ are all outside {u, v, u₁, v₁}
  have ha1_ne_v : a₁ ≠ v := by
    rintro rfl; exact hnotri ⟨f, hf⟩ ⟨ea₁, by rw [hea₁, Sym2.eq_swap]⟩ ⟨e₁, by rw [he₁, Sym2.eq_swap]⟩
  have hb1_ne_v : b₁ ≠ v := by
    rintro rfl; exact hnotri ⟨f, hf⟩ ⟨eb₁, by rw [heb₁, Sym2.eq_swap]⟩ ⟨e₁, by rw [he₁, Sym2.eq_swap]⟩
  have ha1_ne_v1 : a₁ ≠ v₁ := by rintro rfl; exact hnadj ⟨ea₁, hea₁⟩
  have hb1_ne_v1 : b₁ ≠ v₁ := by rintro rfl; exact hnadj ⟨eb₁, heb₁⟩
  have ha2_ne_u : a₂ ≠ u := by
    rintro rfl; exact hnotri ⟨f, hf⟩ ⟨e₃, he₃⟩ ⟨ea₂, hea₂⟩
  have hb2_ne_u : b₂ ≠ u := by
    rintro rfl; exact hnotri ⟨f, hf⟩ ⟨e₃, he₃⟩ ⟨eb₂, heb₂⟩
  have ha2_ne_u1 : a₂ ≠ u₁ := by rintro rfl; exact hnadj ⟨ea₂, by rw [hea₂, Sym2.eq_swap]⟩
  have hb2_ne_u1 : b₂ ≠ u₁ := by rintro rfl; exact hnadj ⟨eb₂, by rw [heb₂, Sym2.eq_swap]⟩
  -- Retained degree characterization
  have hret := retainedDegree_of_pair G hcubic he₁ he₃ huv huu1 huv1 hvu1 hvv1 hu1v1
  let X : Finset (Fin n) := {u, v, u₁, v₁}
  have hret3 : ∀ w : Fin n, w ∉ X → mgRetainedDegree G {e₁, e₃} w = 3 := hret.2
  have hret2 : ∀ w : Fin n, w ∈ X → mgRetainedDegree G {e₁, e₃} w = 2 := hret.1
  have hu2_ret : mgRetainedDegree G {e₁, e₃} u₂ = 3 := hret3 u₂ (by simp [X, huu2.symm, hvu2.symm, hu1u2.symm, hu2v1])
  have hv2_ret : mgRetainedDegree G {e₁, e₃} v₂ = 3 := hret3 v₂ (by simp [X, huv2.symm, hvv2.symm, hu1v2.symm, hv1v2.symm])
  have ha1_ret : mgRetainedDegree G {e₁, e₃} a₁ = 3 := hret3 a₁ (by simp [X, hua1.symm, ha1_ne_v, hu1a1.symm, ha1_ne_v1])
  have hb1_ret : mgRetainedDegree G {e₁, e₃} b₁ = 3 := hret3 b₁ (by simp [X, hub1.symm, hb1_ne_v, hu1b1.symm, hb1_ne_v1])
  have ha2_ret : mgRetainedDegree G {e₁, e₃} a₂ = 3 := hret3 a₂ (by simp [X, ha2_ne_u, hva2.symm, ha2_ne_u1, hv1a2.symm])
  have hb2_ret : mgRetainedDegree G {e₁, e₃} b₂ = 3 := hret3 b₂ (by simp [X, hb2_ne_u, hvb2.symm, hb2_ne_u1, hv1b2.symm])
  -- Equivalence eV : Fin (n - 4) ≃ {w // mgRetainedDegree G {e₁, e₃} w = 3}
  have hcardV := card_retainedVertex_eq G hcubic hn he₁ he₃ huv huu1 huv1 hvu1 hvv1 hu1v1
  let eV : Fin (n - 4) ≃ {w : Fin n // mgRetainedDegree G {e₁, e₃} w = 3} :=
    Fintype.equivOfCardEq (by simp [hcardV])
  -- The 7 special retained edges: f, e₂, e₄, ea₁, eb₁, ea₂, eb₂
  let spec : Finset (Fin G.edgeCount) := {e₁, e₃, f, e₂, e₄, ea₁, eb₁, ea₂, eb₂}
  let E_ord : Finset (Fin G.edgeCount) := Finset.univ.filter (fun e => e ∉ spec)
  have hord_ret : ∀ e ∈ E_ord, ∀ w ∈ G.endpoints e, mgRetainedDegree G {e₁, e₃} w = 3 := by
    intro e he w hw
    have hns : e ∉ spec := (Finset.mem_filter.1 he).2
    apply hret3 w
    simp only [X, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl; rcases (hinc_u e).1 hw with rfl | rfl | rfl <;> exact hns (by simp [spec])
    · rintro rfl; rcases (hinc_v e).1 hw with rfl | rfl | rfl <;> exact hns (by simp [spec])
    · rintro rfl; rcases (hinc_u1 e).1 hw with rfl | rfl | rfl <;> exact hns (by simp [spec])
    · rintro rfl; rcases (hinc_v1 e).1 hw with rfl | rfl | rfl <;> exact hns (by simp [spec])
  -- Build equivalence for H's edges: Fin (E_ord.card + 3) ≃ E_ord ⊕ Fin 3
  let eE : Fin (E_ord.card + 3) ≃ {e : Fin G.edgeCount // e ∈ E_ord} ⊕ Fin 3 :=
    Fintype.equivOfCardEq (by simp)
  -- Helper to lift a vertex with retained degree 3 to Fin (n - 4)
  let liftV (w : Fin n) (hw : mgRetainedDegree G {e₁, e₃} w = 3) : Fin (n - 4) := eV.symm ⟨w, hw⟩
  -- For each ordinary edge e ∈ E_ord, choose an ordered pair of its endpoints
  let ordPair (e : {e : Fin G.edgeCount // e ∈ E_ord}) : Fin n × Fin n :=
    let p := Classical.choose (sym2_exists_eq (G.endpoints e.val))
    let q := Classical.choose (Classical.choose_spec (sym2_exists_eq (G.endpoints e.val)))
    (p, q)
  have hordPair : ∀ e : {e : Fin G.edgeCount // e ∈ E_ord},
      G.endpoints e.val = s((ordPair e).1, (ordPair e).2) := by
    intro e
    exact Classical.choose_spec (Classical.choose_spec (sym2_exists_eq (G.endpoints e.val)))
  -- Define H
  let H_end : Fin (E_ord.card + 3) → Sym2 (Fin (n - 4)) := fun j =>
    match eE j with
    | Sum.inl e =>
      s(liftV (ordPair e).1 (hord_ret e.val e.property (ordPair e).1 (by rw [hordPair e]; simp)),
        liftV (ordPair e).2 (hord_ret e.val e.property (ordPair e).2 (by rw [hordPair e]; simp)))
    | Sum.inr k =>
      if k.val = 0 then s(liftV u₂ hu2_ret, liftV v₂ hv2_ret)
      else if k.val = 1 then s(liftV a₁ ha1_ret, liftV b₁ hb1_ret)
      else s(liftV a₂ ha2_ret, liftV b₂ hb2_ret)
  let H : CubicMultigraph (n - 4) := ⟨E_ord.card + 3, H_end⟩
  -- Define routes
  let H_route : Fin H.edgeCount → MultigraphRoute G := fun j =>
    match eE j with
    | Sum.inl e => mkRoute1 G e.val (ordPair e).1 (ordPair e).2 (hordPair e)
    | Sum.inr k =>
      if k.val = 0 then mkRoute3 G e₂ f e₄ u₂ u v v₂ (by rw [he₂, Sym2.eq_swap]) hf he₄
      else if k.val = 1 then mkRoute2 G ea₁ eb₁ a₁ u₁ b₁ (by rw [hea₁, Sym2.eq_swap]) heb₁
      else mkRoute2 G ea₂ eb₂ a₂ v₁ b₂ (by rw [hea₂, Sym2.eq_swap]) heb₂
  -- Check pairwise distinctness of the 9 special edges in {e₁, e₃, f, e₂, e₄, ea₁, eb₁, ea₂, eb₂}
  have hf_ne_e1 : f ≠ e₁ := hpair_ne hf he₁ (Or.inr hvu1) (Or.inl huu1)
  have hf_ne_e2 : f ≠ e₂ := hpair_ne hf he₂ (Or.inr hvu2) (Or.inl huu2)
  have hf_ne_e3 : f ≠ e₃ := hpair_ne hf he₃ (Or.inl huv) (Or.inl huv1)
  have hf_ne_e4 : f ≠ e₄ := hpair_ne hf he₄ (Or.inl huv) (Or.inl huv2)
  have he2_ne_e1 : e₂ ≠ e₁ := hpair_ne he₂ he₁ (Or.inr hu1u2.symm) (Or.inl huu1)
  have he2_ne_e3 : e₂ ≠ e₃ := hpair_ne he₂ he₃ (Or.inl huv) (Or.inl huv1)
  have he2_ne_e4 : e₂ ≠ e₄ := hpair_ne he₂ he₄ (Or.inl huv) (Or.inl huv2)
  have he4_ne_e1 : e₄ ≠ e₁ := hpair_ne he₄ he₁ (Or.inl huv.symm) (Or.inl hvu1)
  have he4_ne_e3 : e₄ ≠ e₃ := hpair_ne he₄ he₃ (Or.inr hv1v2.symm) (Or.inl hvv1)
  have hea1_ne_f : ea₁ ≠ f := hpair_ne hea₁ hf (Or.inl huu1.symm) (Or.inl hvu1.symm)
  have heb1_ne_f : eb₁ ≠ f := hpair_ne heb₁ hf (Or.inl huu1.symm) (Or.inl hvu1.symm)
  have hea2_ne_f : ea₂ ≠ f := hpair_ne hea₂ hf (Or.inl huv1.symm) (Or.inl hvv1.symm)
  have heb2_ne_f : eb₂ ≠ f := hpair_ne heb₂ hf (Or.inl huv1.symm) (Or.inl hvv1.symm)
  have hea1_ne_e2 : ea₁ ≠ e₂ := hpair_ne hea₁ he₂ (Or.inl huu1.symm) (Or.inl hu1u2)
  have heb1_ne_e2 : eb₁ ≠ e₂ := hpair_ne heb₁ he₂ (Or.inl huu1.symm) (Or.inl hu1u2)
  have hea2_ne_e2 : ea₂ ≠ e₂ := hpair_ne hea₂ he₂ (Or.inl huv1.symm) (Or.inl hu2v1.symm)
  have heb2_ne_e2 : eb₂ ≠ e₂ := hpair_ne heb₂ he₂ (Or.inl huv1.symm) (Or.inl hu2v1.symm)
  have hea1_ne_e4 : ea₁ ≠ e₄ := hpair_ne hea₁ he₄ (Or.inl hvu1.symm) (Or.inl hu1v2)
  have heb1_ne_e4 : eb₁ ≠ e₄ := hpair_ne heb₁ he₄ (Or.inl hvu1.symm) (Or.inl hu1v2)
  have hea2_ne_e4 : ea₂ ≠ e₄ := hpair_ne hea₂ he₄ (Or.inl hvv1.symm) (Or.inl hv1v2)
  have heb2_ne_e4 : eb₂ ≠ e₄ := hpair_ne heb₂ he₄ (Or.inl hvv1.symm) (Or.inl hv1v2)
  have hea1_ne_e3 : ea₁ ≠ e₃ := hpair_ne hea₁ he₃ (Or.inl hvu1.symm) (Or.inl hu1v1)
  have heb1_ne_e3 : eb₁ ≠ e₃ := hpair_ne heb₁ he₃ (Or.inl hvu1.symm) (Or.inl hu1v1)
  have hea2_ne_e1 : ea₂ ≠ e₁ := hpair_ne hea₂ he₁ (Or.inl huv1.symm) (Or.inl hu1v1.symm)
  have heb2_ne_e1 : eb₂ ≠ e₁ := hpair_ne heb₂ he₁ (Or.inl huv1.symm) (Or.inl hu1v1.symm)
  have hea1_ne_ea2 : ea₁ ≠ ea₂ := hpair_ne hea₁ hea₂ (Or.inl hu1v1) (Or.inl ha2_ne_u1.symm)
  have hea1_ne_eb2 : ea₁ ≠ eb₂ := hpair_ne hea₁ heb₂ (Or.inl hu1v1) (Or.inl hb2_ne_u1.symm)
  have heb1_ne_ea2 : eb₁ ≠ ea₂ := hpair_ne heb₁ hea₂ (Or.inl hu1v1) (Or.inl ha2_ne_u1.symm)
  have heb1_ne_eb2 : eb₁ ≠ eb₂ := hpair_ne heb₁ heb₂ (Or.inl hu1v1) (Or.inl hb2_ne_u1.symm)
  have hroute_inl : ∀ e, H_route (eE.symm (Sum.inl e)) = mkRoute1 G e.val (ordPair e).1 (ordPair e).2 (hordPair e) :=
    fun e => by simp [H_route]
  have hroute_0 : H_route (eE.symm (Sum.inr ⟨0, by decide⟩)) = mkRoute3 G e₂ f e₄ u₂ u v v₂ (by rw [he₂, Sym2.eq_swap]) hf he₄ := by
    simp [H_route]
  have hroute_1 : H_route (eE.symm (Sum.inr ⟨1, by decide⟩)) = mkRoute2 G ea₁ eb₁ a₁ u₁ b₁ (by rw [hea₁, Sym2.eq_swap]) heb₁ := by
    simp [H_route]
  have hroute_2 : H_route (eE.symm (Sum.inr ⟨2, by decide⟩)) = mkRoute2 G ea₂ eb₂ a₂ v₁ b₂ (by rw [hea₂, Sym2.eq_swap]) heb₂ := by
    simp [H_route]
  -- Build DegreeTwoReduction G {e₁, e₃} H
  let red : DegreeTwoReduction G {e₁, e₃} H := {
    retainedVertex := eV
    route := H_route
    endpointsAgree := fun j => by
      obtain ⟨s, rfl⟩ : ∃ s, j = eE.symm s := ⟨eE j, (eE.symm_apply_apply j).symm⟩
      rcases s with e | k
      · rw [hroute_inl]; dsimp only [H, H_end]; rw [Equiv.apply_symm_apply]; simp [liftV, mkRoute1]
      · fin_cases k <;> dsimp only
        · rw [hroute_0]; dsimp only [H, H_end]; rw [Equiv.apply_symm_apply]; simp [liftV, mkRoute3]
        · rw [hroute_1]; dsimp only [H, H_end]; rw [Equiv.apply_symm_apply]; simp [liftV, mkRoute2]
        · rw [hroute_2]; dsimp only [H, H_end]; rw [Equiv.apply_symm_apply]; simp [liftV, mkRoute2]
    internalDegree := fun j => by
      obtain ⟨s, rfl⟩ : ∃ s, j = eE.symm s := ⟨eE j, (eE.symm_apply_apply j).symm⟩
      rcases s with e | k
      · rw [hroute_inl]; intro i hi0 hilast; simp [mkRoute1] at hi0 hilast; omega
      · fin_cases k <;> dsimp only
        · rw [hroute_0]; intro i hi0 hilast
          have hlt := i.isLt
          simp only [mkRoute3] at hlt hi0 hilast ⊢
          have hi : i.val = 1 ∨ i.val = 2 := by omega
          rcases hi with h1 | h2
          · simp [h1]; exact hret2 u (by simp [X])
          · simp [h2]; exact hret2 v (by simp [X])
        · rw [hroute_1]; intro i hi0 hilast
          have hlt := i.isLt
          simp only [mkRoute2] at hlt hi0 hilast ⊢
          have hi : i.val = 1 := by omega
          simp [hi]; exact hret2 u₁ (by simp [X])
        · rw [hroute_2]; intro i hi0 hilast
          have hlt := i.isLt
          simp only [mkRoute2] at hlt hi0 hilast ⊢
          have hi : i.val = 1 := by omega
          simp [hi]; exact hret2 v₁ (by simp [X])
    usesRetainedEdges := fun j => by
      obtain ⟨s, rfl⟩ : ∃ s, j = eE.symm s := ⟨eE j, (eE.symm_apply_apply j).symm⟩
      rcases s with e | k
      · rw [hroute_inl]; intro i
        have hns := (Finset.mem_filter.1 e.property).2
        simp only [mkRoute1, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun heq => hns (by rw [heq]; simp [spec]), fun heq => hns (by rw [heq]; simp [spec])⟩
      · fin_cases k <;> dsimp only
        · rw [hroute_0]; intro i
          simp only [mkRoute3, Finset.mem_insert, Finset.mem_singleton, not_or]
          fin_cases i <;> simp [he2_ne_e1, he2_ne_e3, hf_ne_e1, hf_ne_e3, he4_ne_e1, he4_ne_e3]
        · rw [hroute_1]; intro i
          simp only [mkRoute2, Finset.mem_insert, Finset.mem_singleton, not_or]
          fin_cases i <;> simp [he1a1.symm, hea1_ne_e3, he1b1.symm, heb1_ne_e3]
        · rw [hroute_2]; intro i
          simp only [mkRoute2, Finset.mem_insert, Finset.mem_singleton, not_or]
          fin_cases i <;> simp [hea2_ne_e1, he3a2.symm, heb2_ne_e1, he3b2.symm]
    partition := case1_partition G hf he₂ he₄ hea₁ heb₁ hea₂ heb₂
      hf_ne_e2 hf_ne_e4 he2_ne_e4
      hea1_ne_f heb1_ne_f hea2_ne_f heb2_ne_f
      hea1_ne_e2 heb1_ne_e2 hea2_ne_e2 heb2_ne_e2
      hea1_ne_e4 heb1_ne_e4 hea2_ne_e4 heb2_ne_e4
      hea1b1 hea2b2 hea1_ne_ea2 hea1_ne_eb2 heb1_ne_ea2 heb1_ne_eb2
      eE ordPair hordPair H_route hroute_inl hroute_0 hroute_1 hroute_2
  }
  -- Now prove mgSimple H ∅!
  have hlift_inj : ∀ {x y : Fin n} {hx : mgRetainedDegree G {e₁, e₃} x = 3}
      {hy : mgRetainedDegree G {e₁, e₃} y = 3}, liftV x hx = liftV y hy → x = y := by
    intro x y hx hy h
    have := eV.symm.injective h
    exact congrArg Subtype.val this
  have hno_loop : ∀ j : Fin H.edgeCount, ¬ (H.endpoints j).IsDiag := by
    intro j
    dsimp only [H, H_end]
    cases h : eE j with
    | inl e =>
      intro hdiag
      have hne := endpoints_ne_of_simple G hsimp (hordPair e)
      exact hne (hlift_inj hdiag)
    | inr k =>
      fin_cases k <;> intro hdiag
      · exact hu2v2 (hlift_inj hdiag)
      · exact ha1b1 (hlift_inj hdiag)
      · exact ha2b2 (hlift_inj hdiag)
  have hno_u2v2 : ¬ mgAdj G u₂ v₂ := case1_no_u2v2 G hn hsimp hcubic he4 hf he₂ he₄
    huv huu1 huu2 huv1 huv2 hvu1 hvu2 hvv1 hvv2 hu1u2 hu1v2 hu2v1 hu2v2 hv1v2
    hf_ne_e2 hf_ne_e4 he2_ne_e4 hnobad
  have hne_ab : s(a₁, b₁) ≠ s(a₂, b₂) := case1_ne_ab G hn hsimp hcubic he4 he₁ he₂ he₃ he₄ hea₁ heb₁ hea₂ heb₂
    huu1 huv1 hvu1 hvv1 hu1u2 hu1v1 hu1v2 hu2v1 hv1v2
    hua1 hub1 hu1a1 hu1b1 ha1b1 ha1_ne_v hb1_ne_v ha1_ne_v1 hb1_ne_v1
    hea1b1 hea2b2 hea1_ne_ea2 hea1_ne_eb2 heb1_ne_ea2 heb1_ne_eb2 hnobad
  have hHsimp : mgSimple H ∅ := by
    refine ⟨fun j _ => hno_loop j, ?_⟩
    intro j₁ _ j₂ _ heq
    have hmap_eq : Sym2.map (fun x => (eV x).val) (H.endpoints j₁) =
        Sym2.map (fun x => (eV x).val) (H.endpoints j₂) := by rw [heq]
    have hpair_val : ∀ j : Fin H.edgeCount,
        Sym2.map (fun x => (eV x).val) (H.endpoints j) =
        match eE j with
        | Sum.inl e => G.endpoints e.val
        | Sum.inr k => if k.val = 0 then s(u₂, v₂) else if k.val = 1 then s(a₁, b₁) else s(a₂, b₂) := by
      intro j; dsimp only [H, H_end]
      cases h : eE j with
      | inl e => simp [liftV, hordPair e]
      | inr k => fin_cases k <;> simp [liftV]
    rw [hpair_val j₁, hpair_val j₂] at hmap_eq
    apply eE.injective
    cases h1 : eE j₁ with
    | inl e01 =>
      cases h2 : eE j₂ with
      | inl e02 =>
        rw [h1, h2] at hmap_eq
        exact congrArg Sum.inl (Subtype.ext (mgSimple_inj G hsimp hmap_eq))
      | inr k2 =>
        rw [h1, h2] at hmap_eq
        exfalso
        fin_cases k2 <;> simp at hmap_eq
        · exact hno_u2v2 ⟨e01.val, hmap_eq⟩
        · exact hnotri ⟨ea₁, hea₁⟩ ⟨e01.val, hmap_eq⟩ ⟨eb₁, by rw [heb₁, Sym2.eq_swap]⟩
        · exact hnotri ⟨ea₂, hea₂⟩ ⟨e01.val, hmap_eq⟩ ⟨eb₂, by rw [heb₂, Sym2.eq_swap]⟩
    | inr k1 =>
      cases h2 : eE j₂ with
      | inl e02 =>
        rw [h1, h2] at hmap_eq
        exfalso
        fin_cases k1 <;> simp at hmap_eq
        · exact hno_u2v2 ⟨e02.val, hmap_eq.symm⟩
        · exact hnotri ⟨ea₁, hea₁⟩ ⟨e02.val, hmap_eq.symm⟩ ⟨eb₁, by rw [heb₁, Sym2.eq_swap]⟩
        · exact hnotri ⟨ea₂, hea₂⟩ ⟨e02.val, hmap_eq.symm⟩ ⟨eb₂, by rw [heb₂, Sym2.eq_swap]⟩
      | inr k2 =>
        rw [h1, h2] at hmap_eq
        apply congrArg Sum.inr
        fin_cases k1 <;> fin_cases k2 <;> simp only [Fin.isValue, show ((0 : Fin 3).val = 0) from rfl, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.one_ne_zero, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hmap_eq ⊢
        · exfalso; rw [Sym2.eq_iff] at hmap_eq
          rcases hmap_eq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hnotri ⟨e₁, he₁⟩ ⟨ea₁, hea₁⟩ ⟨e₂, by rw [he₂, Sym2.eq_swap]⟩
          · exact hnotri ⟨e₁, he₁⟩ ⟨eb₁, heb₁⟩ ⟨e₂, by rw [he₂, Sym2.eq_swap]⟩
        · exfalso; rw [Sym2.eq_iff] at hmap_eq
          rcases hmap_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hnotri ⟨e₃, he₃⟩ ⟨eb₂, heb₂⟩ ⟨e₄, by rw [he₄, Sym2.eq_swap]⟩
          · exact hnotri ⟨e₃, he₃⟩ ⟨ea₂, hea₂⟩ ⟨e₄, by rw [he₄, Sym2.eq_swap]⟩
        · exfalso; rw [Sym2.eq_iff] at hmap_eq
          rcases hmap_eq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hnotri ⟨e₁, he₁⟩ ⟨ea₁, hea₁⟩ ⟨e₂, by rw [he₂, Sym2.eq_swap]⟩
          · exact hnotri ⟨e₁, he₁⟩ ⟨eb₁, heb₁⟩ ⟨e₂, by rw [he₂, Sym2.eq_swap]⟩
        · exact absurd hmap_eq hne_ab
        · exfalso; rw [Sym2.eq_iff] at hmap_eq
          rcases hmap_eq with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hnotri ⟨e₃, he₃⟩ ⟨eb₂, heb₂⟩ ⟨e₄, by rw [he₄, Sym2.eq_swap]⟩
          · exact hnotri ⟨e₃, he₃⟩ ⟨ea₂, hea₂⟩ ⟨e₄, by rw [he₄, Sym2.eq_swap]⟩
        · exact absurd hmap_eq.symm hne_ab
  have hHcubic : mgCubic H := mgCubic_of_reduction red hno_loop
  -- Prove mgEdgeConnected H 3 via cut extension!
  have hHconn : mgEdgeConnected H 3 := case1_edgeConnected3 G H hn he4 hHsimp hHcubic
    hf he₁ he₂ he₃ he₄ hea₁ heb₁ hea₂ heb₂
    huv huu1 huu2 huv1 huv2 hvu1 hvu2 hvv1 hvv2 hu1u2 hu1v1 hu1v2 hu2v1 hv1v2
    hua1 hub1 hu1a1 hu1b1 ha1_ne_v hb1_ne_v ha1_ne_v1 hb1_ne_v1
    hva2 hvb2 hv1a2 hv1b2 ha2_ne_u hb2_ne_u ha2_ne_u1 hb2_ne_u1
    hnobad hret2 hu2_ret hv2_ret ha1_ret hb1_ret ha2_ret hb2_ret
    eV eE hord_ret ordPair hordPair
    (fun e => by simp [H, H_end, liftV])
    (by simp [H, H_end, liftV]) (by simp [H, H_end, liftV]) (by simp [H, H_end, liftV])
    hea1_ne_f heb1_ne_f hea2_ne_f heb2_ne_f
    hea1_ne_e2 heb1_ne_e2 hea2_ne_e2 heb2_ne_e2
    hea1_ne_e4 heb1_ne_e4 hea2_ne_e4 heb2_ne_e4
    hea1_ne_ea2 hea1_ne_eb2 heb1_ne_ea2 heb1_ne_eb2
  -- Shortcut count <= 3 and shortcut containing f
  refine ⟨H, hHcubic, hHsimp, hHconn, red, ?_, ?_⟩
  · have hsub : {j : Fin H.edgeCount | mgShortcut red j} ⊆
        {eE.symm (Sum.inr 0), eE.symm (Sum.inr 1), eE.symm (Sum.inr 2)} := by
      intro j hj
      simp only [Set.mem_setOf_eq, mgShortcut, red, H_route] at hj
      cases h : eE j with
      | inl e => simp [h, mkRoute1] at hj
      | inr k =>
        have hj_eq : j = eE.symm (Sum.inr k) := by rw [← h, Equiv.symm_apply_apply]
        subst hj_eq
        fin_cases k <;> simp
    calc ({j : Fin H.edgeCount | mgShortcut red j}).ncard
        ≤ ({eE.symm (Sum.inr 0), eE.symm (Sum.inr 1), eE.symm (Sum.inr 2)} : Set (Fin H.edgeCount)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 3 := by
          have : ({eE.symm (Sum.inr 0), eE.symm (Sum.inr 1), eE.symm (Sum.inr 2)} : Set (Fin H.edgeCount)) =
              ↑({eE.symm (Sum.inr 0), eE.symm (Sum.inr 1), eE.symm (Sum.inr 2)} : Finset (Fin H.edgeCount)) := by
            ext x; simp
          rw [this, Set.ncard_coe_finset]
          have h1 := Finset.card_insert_le (eE.symm (Sum.inr (0 : Fin 3))) {eE.symm (Sum.inr 1), eE.symm (Sum.inr 2)}
          have h2 := Finset.card_insert_le (eE.symm (Sum.inr (1 : Fin 3))) {eE.symm (Sum.inr 2)}
          rw [Finset.card_singleton] at h2; omega
  · refine ⟨eE.symm (Sum.inr ⟨0, by decide⟩), ?_, ?_⟩
    · simp only [mgShortcut, red]; rw [hroute_0]; simp [mkRoute3]
    · refine ⟨⟨1, by simp only [red]; rw [hroute_0]; simp [mkRoute3]⟩, ?_⟩
      simp only [red]
      have hlen0 : (H_route (eE.symm (Sum.inr ⟨0, by decide⟩))).length = 3 := by rw [hroute_0]; rfl
      have hedge_eq : ∀ {r₁ r₂ : MultigraphRoute G} (h : r₁ = r₂) (idx : ℕ)
          (h1 : idx < r₁.length) (h2 : idx < r₂.length), r₁.edge ⟨idx, h1⟩ = r₂.edge ⟨idx, h2⟩ := by
        rintro r _ rfl idx h1 h2; rfl
      exact hedge_eq hroute_0 1 (hlen0.symm ▸ (by decide : 1 < 3)) (by decide : 1 < 3)


private lemma case2_partition {n : ℕ} (G : CubicMultigraph n)
    {H : CubicMultigraph (n - 4)}
    {f e₁ e₂ e₃ e₄ g ea₁ ea₂ : Fin G.edgeCount}
    {u v u₁ u₂ v₁ v₂ a₁ a₂ : Fin n}
    (hf : G.endpoints f = s(u, v))
    (he₂ : G.endpoints e₂ = s(u, u₂)) (he₄ : G.endpoints e₄ = s(v, v₂))
    (hg : G.endpoints g = s(u₁, v₁))
    (hea₁ : G.endpoints ea₁ = s(u₁, a₁)) (hea₂ : G.endpoints ea₂ = s(v₁, a₂))
    (hf_ne_e2 : f ≠ e₂) (hf_ne_e4 : f ≠ e₄) (he2_ne_e4 : e₂ ≠ e₄)
    (hg_ne_f : g ≠ f) (hg_ne_e2 : g ≠ e₂) (hg_ne_e4 : g ≠ e₄)
    (hea1_ne_f : ea₁ ≠ f) (hea2_ne_f : ea₂ ≠ f)
    (hea1_ne_e2 : ea₁ ≠ e₂) (hea2_ne_e2 : ea₂ ≠ e₂)
    (hea1_ne_e4 : ea₁ ≠ e₄) (hea2_ne_e4 : ea₂ ≠ e₄)
    (hea1_ne_g : ea₁ ≠ g) (hea2_ne_g : ea₂ ≠ g) (hea1_ne_ea2 : ea₁ ≠ ea₂)
    (eE : Fin H.edgeCount ≃ {e : Fin G.edgeCount // e ∈ Finset.univ.filter (fun e => e ∉ ({e₁, e₃, f, e₂, e₄, g, ea₁, ea₂} : Finset (Fin G.edgeCount)))} ⊕ Fin 2)
    (ordPair : {e : Fin G.edgeCount // e ∈ Finset.univ.filter (fun e => e ∉ ({e₁, e₃, f, e₂, e₄, g, ea₁, ea₂} : Finset (Fin G.edgeCount)))} → Fin n × Fin n)
    (hordPair : ∀ e, G.endpoints e.val = s((ordPair e).1, (ordPair e).2))
    (H_route : Fin H.edgeCount → MultigraphRoute G)
    (hroute_inl : ∀ e, H_route (eE.symm (Sum.inl e)) = mkRoute1 G e.val (ordPair e).1 (ordPair e).2 (hordPair e))
    (hroute_0 : H_route (eE.symm (Sum.inr ⟨0, by decide⟩)) = mkRoute3 G e₂ f e₄ u₂ u v v₂ (by rw [he₂, Sym2.eq_swap]) hf he₄)
    (hroute_1 : H_route (eE.symm (Sum.inr ⟨1, by decide⟩)) = mkRoute3 G ea₁ g ea₂ a₁ u₁ v₁ a₂ (by rw [hea₁, Sym2.eq_swap]) hg hea₂) :
    ∀ e ∉ ({e₁, e₃} : Finset (Fin G.edgeCount)),
      ∃! position : Σ j : Fin H.edgeCount, Fin (H_route j).length, (H_route position.1).edge position.2 = e := by
  classical
  let spec : Finset (Fin G.edgeCount) := {e₁, e₃, f, e₂, e₄, g, ea₁, ea₂}
  let E_ord : Finset (Fin G.edgeCount) := Finset.univ.filter (fun e => e ∉ spec)
  intro e heD
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at heD
  have hpos_eq : ∀ (j : Fin H.edgeCount) (i : Fin (H_route j).length) (e' : Fin G.edgeCount),
      (H_route j).edge i = e' →
      (∃ e0 : {x // x ∈ E_ord}, eE j = Sum.inl e0 ∧ e' = e0.val) ∨
      (eE j = Sum.inr 0 ∧ (e' = e₂ ∨ e' = f ∨ e' = e₄)) ∨
      (eE j = Sum.inr 1 ∧ (e' = ea₁ ∨ e' = g ∨ e' = ea₂)) := by
    intro j
    obtain ⟨s, rfl⟩ : ∃ s, j = eE.symm s := ⟨eE j, (eE.symm_apply_apply j).symm⟩
    rcases s with e0 | k
    · rw [hroute_inl]; intro i e' hje
      simp only [mkRoute1] at hje
      exact Or.inl ⟨e0, by simp, hje.symm⟩
    · fin_cases k <;> dsimp only
      · rw [hroute_0]; intro i e' hje
        right; left; refine ⟨by simp, ?_⟩
        fin_cases i <;> simp [mkRoute3] at hje <;> simp [hje]
      · rw [hroute_1]; intro i e' hje
        right; right; refine ⟨by simp, ?_⟩
        fin_cases i <;> simp [mkRoute3] at hje <;> simp [hje]
  by_cases hord : e ∈ E_ord
  · refine ⟨⟨eE.symm (Sum.inl ⟨e, hord⟩), ⟨0, by rw [hroute_inl]; simp [mkRoute1]⟩⟩, ?_, ?_⟩
    · have : ∀ (i : Fin (H_route (eE.symm (Sum.inl ⟨e, hord⟩))).length),
          (H_route (eE.symm (Sum.inl ⟨e, hord⟩))).edge i = e := by
        rw [hroute_inl]; intro _; rfl
      exact this _
    · rintro ⟨j, i⟩ hji
      have hns := (Finset.mem_filter.1 hord).2
      rcases hpos_eq j i e hji with ⟨e0, hj, heq⟩ | ⟨hj, hcases⟩ | ⟨hj, hcases⟩
      · have he0 : e0 = ⟨e, hord⟩ := Subtype.ext heq.symm
        subst he0
        have hj_eq : j = eE.symm (Sum.inl ⟨e, hord⟩) := by rw [← hj, Equiv.symm_apply_apply]
        subst hj_eq
        have hi0 : i.val = 0 := by
          have hlen : (H_route (eE.symm (Sum.inl ⟨e, hord⟩))).length = 1 := by rw [hroute_inl]; rfl
          have hlt := i.isLt; omega
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hi0))
      · rcases hcases with rfl | rfl | rfl <;> exact absurd (by simp [spec]) hns
      · rcases hcases with rfl | rfl | rfl <;> exact absurd (by simp [spec]) hns
  · have hspec : e ∈ spec := by
      by_contra hns; exact hord (Finset.mem_filter.2 ⟨Finset.mem_univ _, hns⟩)
    simp only [spec, Finset.mem_insert, Finset.mem_singleton] at hspec
    have h6 : e = f ∨ e = e₂ ∨ e = e₄ ∨ e = g ∨ e = ea₁ ∨ e = ea₂ := by
      rcases hspec with rfl | rfl | hrest
      · exact absurd rfl heD.1
      · exact absurd rfl heD.2
      · exact hrest
    have huniq_spec : ∀ (e_t : Fin G.edgeCount) (hord_t : e_t ∉ E_ord)
        (k : Fin 2) (idx : ℕ) (hidx : idx < (H_route (eE.symm (Sum.inr k))).length),
        (H_route (eE.symm (Sum.inr k))).edge ⟨idx, hidx⟩ = e_t →
        (∀ (k' : Fin 2) (i' : Fin (H_route (eE.symm (Sum.inr k'))).length),
          (H_route (eE.symm (Sum.inr k'))).edge i' = e_t → k' = k ∧ i'.val = idx) →
        ∃! pos : Σ j : Fin H.edgeCount, Fin (H_route j).length, (H_route pos.1).edge pos.2 = e_t := by
      intro e_t hord_t k idx hidx hval hall
      refine ⟨⟨eE.symm (Sum.inr k), ⟨idx, hidx⟩⟩, hval, ?_⟩
      rintro ⟨j, i⟩ hji
      rcases hpos_eq j i e_t hji with ⟨e0, _, heq⟩ | ⟨hj, _⟩ | ⟨hj, _⟩
      · exact absurd (heq ▸ e0.property) hord_t
      · have hj_eq : j = eE.symm (Sum.inr ⟨0, by decide⟩) := by
          apply eE.injective; rw [Equiv.apply_symm_apply]; exact hj
        subst hj_eq; rcases hall ⟨0, by decide⟩ i hji with ⟨rfl, hi_val⟩
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hi_val))
      · have hj_eq : j = eE.symm (Sum.inr ⟨1, by decide⟩) := by
          apply eE.injective; rw [Equiv.apply_symm_apply]; exact hj
        subst hj_eq; rcases hall ⟨1, by decide⟩ i hji with ⟨rfl, hi_val⟩
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hi_val))
    have hcheck2 : ∀ (e_t : Fin G.edgeCount) (k : Fin 2) (idx : ℕ)
        (h0 : ∀ i' : Fin (mkRoute3 G e₂ f e₄ u₂ u v v₂ (by rw [he₂, Sym2.eq_swap]) hf he₄).length,
          (mkRoute3 G e₂ f e₄ u₂ u v v₂ (by rw [he₂, Sym2.eq_swap]) hf he₄).edge i' = e_t → (⟨0, by decide⟩ : Fin 2) = k ∧ i'.val = idx)
        (h1 : ∀ i' : Fin (mkRoute3 G ea₁ g ea₂ a₁ u₁ v₁ a₂ (by rw [hea₁, Sym2.eq_swap]) hg hea₂).length,
          (mkRoute3 G ea₁ g ea₂ a₁ u₁ v₁ a₂ (by rw [hea₁, Sym2.eq_swap]) hg hea₂).edge i' = e_t → (⟨1, by decide⟩ : Fin 2) = k ∧ i'.val = idx),
        ∀ (k' : Fin 2) (i' : Fin (H_route (eE.symm (Sum.inr k'))).length),
          (H_route (eE.symm (Sum.inr k'))).edge i' = e_t → k' = k ∧ i'.val = idx := by
      intro e_t k idx h0 h1 k'
      fin_cases k' <;> dsimp only
      · rw [hroute_0]; exact h0
      · rw [hroute_1]; exact h1
    have hlen0 : (H_route (eE.symm (Sum.inr ⟨0, by decide⟩))).length = 3 := by rw [hroute_0]; rfl
    have hlen1 : (H_route (eE.symm (Sum.inr ⟨1, by decide⟩))).length = 3 := by rw [hroute_1]; rfl
    have hedge_eq : ∀ {r₁ r₂ : MultigraphRoute G} (h : r₁ = r₂) (idx : ℕ)
        (h1 : idx < r₁.length) (h2 : idx < r₂.length), r₁.edge ⟨idx, h1⟩ = r₂.edge ⟨idx, h2⟩ := by
      rintro r _ rfl idx h1 h2; rfl
    have hlt0 : ∀ idx : ℕ, idx < 3 → idx < (mkRoute3 G e₂ f e₄ u₂ u v v₂ (by rw [he₂, Sym2.eq_swap]) hf he₄).length := fun _ h => h
    have hlt1 : ∀ idx : ℕ, idx < 3 → idx < (mkRoute3 G ea₁ g ea₂ a₁ u₁ v₁ a₂ (by rw [hea₁, Sym2.eq_swap]) hg hea₂).length := fun _ h => h
    have hl00 : 0 < (H_route (eE.symm (Sum.inr ⟨0, by decide⟩))).length := hlen0.symm ▸ (by decide : 0 < 3)
    have hl01 : 1 < (H_route (eE.symm (Sum.inr ⟨0, by decide⟩))).length := hlen0.symm ▸ (by decide : 1 < 3)
    have hl02 : 2 < (H_route (eE.symm (Sum.inr ⟨0, by decide⟩))).length := hlen0.symm ▸ (by decide : 2 < 3)
    have hl10 : 0 < (H_route (eE.symm (Sum.inr ⟨1, by decide⟩))).length := hlen1.symm ▸ (by decide : 0 < 3)
    have hl11 : 1 < (H_route (eE.symm (Sum.inr ⟨1, by decide⟩))).length := hlen1.symm ▸ (by decide : 1 < 3)
    have hl12 : 2 < (H_route (eE.symm (Sum.inr ⟨1, by decide⟩))).length := hlen1.symm ▸ (by decide : 2 < 3)
    rcases h6 with he | he | he | he | he | he
    · rw [he]; exact huniq_spec f (he ▸ hord) ⟨0, by decide⟩ 1 hl01 (hedge_eq hroute_0 1 hl01 (hlt0 1 (by decide)))
        (hcheck2 f ⟨0, by decide⟩ 1
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute3] at hv hi'; match v with | 0 => exact absurd hi'.symm hf_ne_e2 | 1 => exact ⟨rfl, rfl⟩ | 2 => exact absurd hi'.symm hf_ne_e4 | v+3 => omega)
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute3] at hv hi'; match v with | 0 => exact absurd hi' hea1_ne_f | 1 => exact absurd hi' hg_ne_f | 2 => exact absurd hi' hea2_ne_f | v+3 => omega))
    · rw [he]; exact huniq_spec e₂ (he ▸ hord) ⟨0, by decide⟩ 0 hl00 (hedge_eq hroute_0 0 hl00 (hlt0 0 (by decide)))
        (hcheck2 e₂ ⟨0, by decide⟩ 0
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute3] at hv hi'; match v with | 0 => exact ⟨rfl, rfl⟩ | 1 => exact absurd hi' hf_ne_e2 | 2 => exact absurd hi'.symm he2_ne_e4 | v+3 => omega)
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute3] at hv hi'; match v with | 0 => exact absurd hi' hea1_ne_e2 | 1 => exact absurd hi' hg_ne_e2 | 2 => exact absurd hi' hea2_ne_e2 | v+3 => omega))
    · rw [he]; exact huniq_spec e₄ (he ▸ hord) ⟨0, by decide⟩ 2 hl02 (hedge_eq hroute_0 2 hl02 (hlt0 2 (by decide)))
        (hcheck2 e₄ ⟨0, by decide⟩ 2
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute3] at hv hi'; match v with | 0 => exact absurd hi' he2_ne_e4 | 1 => exact absurd hi' hf_ne_e4 | 2 => exact ⟨rfl, rfl⟩ | v+3 => omega)
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute3] at hv hi'; match v with | 0 => exact absurd hi' hea1_ne_e4 | 1 => exact absurd hi' hg_ne_e4 | 2 => exact absurd hi' hea2_ne_e4 | v+3 => omega))
    · rw [he]; exact huniq_spec g (he ▸ hord) ⟨1, by decide⟩ 1 hl11 (hedge_eq hroute_1 1 hl11 (hlt1 1 (by decide)))
        (hcheck2 g ⟨1, by decide⟩ 1
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute3] at hv hi'; match v with | 0 => exact absurd hi'.symm hg_ne_e2 | 1 => exact absurd hi'.symm hg_ne_f | 2 => exact absurd hi'.symm hg_ne_e4 | v+3 => omega)
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute3] at hv hi'; match v with | 0 => exact absurd hi' hea1_ne_g | 1 => exact ⟨rfl, rfl⟩ | 2 => exact absurd hi' hea2_ne_g | v+3 => omega))
    · rw [he]; exact huniq_spec ea₁ (he ▸ hord) ⟨1, by decide⟩ 0 hl10 (hedge_eq hroute_1 0 hl10 (hlt1 0 (by decide)))
        (hcheck2 ea₁ ⟨1, by decide⟩ 0
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute3] at hv hi'; match v with | 0 => exact absurd hi'.symm hea1_ne_e2 | 1 => exact absurd hi'.symm hea1_ne_f | 2 => exact absurd hi'.symm hea1_ne_e4 | v+3 => omega)
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute3] at hv hi'; match v with | 0 => exact ⟨rfl, rfl⟩ | 1 => exact absurd hi'.symm hea1_ne_g | 2 => exact absurd hi'.symm hea1_ne_ea2 | v+3 => omega))
    · rw [he]; exact huniq_spec ea₂ (he ▸ hord) ⟨1, by decide⟩ 2 hl12 (hedge_eq hroute_1 2 hl12 (hlt1 2 (by decide)))
        (hcheck2 ea₂ ⟨1, by decide⟩ 2
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute3] at hv hi'; match v with | 0 => exact absurd hi'.symm hea2_ne_e2 | 1 => exact absurd hi'.symm hea2_ne_f | 2 => exact absurd hi'.symm hea2_ne_e4 | v+3 => omega)
          (fun i' hi' => by rcases i' with ⟨v, hv⟩; dsimp only [mkRoute3] at hv hi'; match v with | 0 => exact absurd hi' hea1_ne_ea2 | 1 => exact absurd hi'.symm hea2_ne_g | 2 => exact ⟨rfl, rfl⟩ | v+3 => omega))

private lemma case2_no_a1a2 {n : ℕ} (G : CubicMultigraph n)
    (hn : 8 ≤ n) (hsimp : mgSimple G ∅) (hcubic : mgCubic G) (he4 : mgEssentiallyFourEdgeConnected G)
    {g ea₁ ea₂ : Fin G.edgeCount} {u v u₁ u₂ v₁ v₂ a₁ a₂ : Fin n}
    (hg : G.endpoints g = s(u₁, v₁))
    (hea₁ : G.endpoints ea₁ = s(u₁, a₁)) (hea₂ : G.endpoints ea₂ = s(v₁, a₂))
    (huu1 : u ≠ u₁) (huv1 : u ≠ v₁) (hvu1 : v ≠ u₁) (hvv1 : v ≠ v₁)
    (hu1u2 : u₁ ≠ u₂) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂) (hu2v1 : u₂ ≠ v₁) (hv1v2 : v₁ ≠ v₂)
    (hua1 : u ≠ a₁) (hu1a1 : u₁ ≠ a₁) (ha1_ne_v : a₁ ≠ v) (ha1_ne_v1 : a₁ ≠ v₁)
    (hva2 : v ≠ a₂) (hv1a2 : v₁ ≠ a₂) (ha2_ne_u : a₂ ≠ u) (ha2_ne_u1 : a₂ ≠ u₁)
    (ha1a2 : a₁ ≠ a₂) (hu2a1 : u₂ ≠ a₁) (hu2a2 : u₂ ≠ a₂) (hv2a1 : v₂ ≠ a₁) (hv2a2 : v₂ ≠ a₂)
    (hea1_ne_g : ea₁ ≠ g) (hea2_ne_g : ea₂ ≠ g) (hea1_ne_ea2 : ea₁ ≠ ea₂)
    (hnobad : ¬ HasBadCut G u v u₂ v₂ u₁ v₁) : ¬ mgAdj G a₁ a₂ := by
  have hpair_ne : ∀ {x₁ y₁ x₂ y₂ : Fin n} {p q : Fin G.edgeCount},
      G.endpoints p = s(x₁, y₁) → G.endpoints q = s(x₂, y₂) →
      (x₁ ≠ x₂ ∨ y₁ ≠ y₂) → (x₁ ≠ y₂ ∨ y₁ ≠ x₂) → p ≠ q := by
    intro _ _ _ _ p q hp hq h1 h2 heq
    subst heq; rw [hp] at hq; rw [Sym2.eq_iff] at hq
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h1 with h | h <;> exact h rfl
    · rcases h2 with h | h <;> exact h rfl
  rintro ⟨e, he⟩
  apply hnobad
  let S' : Finset (Fin n) := {u₁, v₁, a₁, a₂}
  have hScard : S'.card = 4 := by
    repeat (rw [Finset.card_insert_of_notMem]; swap; · simp [hu1v1, hu1a1, ha2_ne_u1.symm, ha1_ne_v1.symm, hv1a2, ha1a2])
    simp
  have hne_e : e ≠ g ∧ e ≠ ea₁ ∧ e ≠ ea₂ := by
    refine ⟨hpair_ne he hg (Or.inl hu1a1.symm) (Or.inl ha1_ne_v1),
            hpair_ne he hea₁ (Or.inl hu1a1.symm) (Or.inr ha2_ne_u1),
            hpair_ne he hea₂ (Or.inl ha1_ne_v1) (Or.inl ha1a2)⟩
  have hsub : ({g, ea₁, ea₂, e} : Finset (Fin G.edgeCount)) ⊆ mgInternal G S' := by
    intro x hx; rw [mem_mgInternal_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · intro w hw; rw [hg, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [S']
    · intro w hw; rw [hea₁, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [S']
    · intro w hw; rw [hea₂, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [S']
    · intro w hw; rw [he, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [S']
  have h4int : 4 ≤ (mgInternal G S').card := by
    have hc : ({g, ea₁, ea₂, e} : Finset (Fin G.edgeCount)).card = 4 := by
      repeat (rw [Finset.card_insert_of_notMem]; swap; · simp [hea1_ne_g.symm, hea2_ne_g.symm, hea1_ne_ea2, hne_e.1.symm, hne_e.2.1.symm, hne_e.2.2.symm])
      simp
    rw [← hc]; exact Finset.card_le_card hsub
  have hbal := cut_add_two_internal G hsimp hcubic S'
  have hge4 := he4.2 S' (by omega) (by omega)
  have hcut4 : (mgCut G S'ᶜ).card = 4 := by rw [mgCut_compl]; omega
  have hSc_card : S'ᶜ.card = n - 4 := by rw [Finset.card_compl, Fintype.card_fin, hScard]
  refine ⟨S'ᶜ, by omega, by omega, hcut4,
    Finset.mem_compl.2 (by simp [S', huu1, huv1, hua1, ha2_ne_u.symm]),
    Finset.mem_compl.2 (by simp [S', hvu1, hvv1, ha1_ne_v.symm, hva2]),
    Finset.mem_compl.2 (by simp [S', hu1u2.symm, hu2v1, hu2a1, hu2a2]),
    Finset.mem_compl.2 (by simp [S', hu1v2.symm, hv1v2.symm, hv2a1, hv2a2]),
    by simp [S'], by simp [S']⟩

private lemma case2_compat_bound {n : ℕ} (G : CubicMultigraph n)
    (H : CubicMultigraph (n - 4))
    {f e₁ e₂ e₃ e₄ g ea₁ ea₂ : Fin G.edgeCount}
    {u v u₁ u₂ v₁ v₂ a₁ a₂ : Fin n}
    (hf : G.endpoints f = s(u, v))
    (he₁ : G.endpoints e₁ = s(u, u₁)) (he₂ : G.endpoints e₂ = s(u, u₂))
    (he₃ : G.endpoints e₃ = s(v, v₁)) (he₄ : G.endpoints e₄ = s(v, v₂))
    (hg : G.endpoints g = s(u₁, v₁))
    (hea₁ : G.endpoints ea₁ = s(u₁, a₁)) (hea₂ : G.endpoints ea₂ = s(v₁, a₂))
    (huu2 : u ≠ u₂) (huv2 : u ≠ v₂) (hvu2 : v ≠ u₂) (hvv2 : v ≠ v₂)
    (hu1u2 : u₁ ≠ u₂) (hu1v2 : u₁ ≠ v₂) (hu2v1 : u₂ ≠ v₁) (hv1v2 : v₁ ≠ v₂)
    (hua1 : u ≠ a₁) (hu1a1 : u₁ ≠ a₁) (ha1_ne_v : a₁ ≠ v) (ha1_ne_v1 : a₁ ≠ v₁)
    (hva2 : v ≠ a₂) (hv1a2 : v₁ ≠ a₂) (ha2_ne_u : a₂ ≠ u) (ha2_ne_u1 : a₂ ≠ u₁)
    (hret2 : ∀ w : Fin n, w ∈ ({u, v, u₁, v₁} : Finset (Fin n)) → mgRetainedDegree G {e₁, e₃} w = 2)
    (hu2_ret : mgRetainedDegree G {e₁, e₃} u₂ = 3) (hv2_ret : mgRetainedDegree G {e₁, e₃} v₂ = 3)
    (ha1_ret : mgRetainedDegree G {e₁, e₃} a₁ = 3) (ha2_ret : mgRetainedDegree G {e₁, e₃} a₂ = 3)
    (eV : Fin (n - 4) ≃ {w : Fin n // mgRetainedDegree G {e₁, e₃} w = 3})
    (eE : Fin H.edgeCount ≃ {e : Fin G.edgeCount // e ∈ Finset.univ.filter (fun e => e ∉ ({e₁, e₃, f, e₂, e₄, g, ea₁, ea₂} : Finset (Fin G.edgeCount)))} ⊕ Fin 2)
    (hord_ret : ∀ e ∈ Finset.univ.filter (fun e => e ∉ ({e₁, e₃, f, e₂, e₄, g, ea₁, ea₂} : Finset (Fin G.edgeCount))), ∀ w ∈ G.endpoints e, mgRetainedDegree G {e₁, e₃} w = 3)
    (ordPair : {e : Fin G.edgeCount // e ∈ Finset.univ.filter (fun e => e ∉ ({e₁, e₃, f, e₂, e₄, g, ea₁, ea₂} : Finset (Fin G.edgeCount)))} → Fin n × Fin n)
    (hordPair : ∀ e, G.endpoints e.val = s((ordPair e).1, (ordPair e).2))
    (hHend_inl : ∀ e, H.endpoints (eE.symm (Sum.inl e)) =
      s(eV.symm ⟨(ordPair e).1, hord_ret e.val e.property _ (by rw [hordPair e]; simp)⟩,
        eV.symm ⟨(ordPair e).2, hord_ret e.val e.property _ (by rw [hordPair e]; simp)⟩))
    (hHend_0 : H.endpoints (eE.symm (Sum.inr 0)) = s(eV.symm ⟨u₂, hu2_ret⟩, eV.symm ⟨v₂, hv2_ret⟩))
    (hHend_1 : H.endpoints (eE.symm (Sum.inr 1)) = s(eV.symm ⟨a₁, ha1_ret⟩, eV.symm ⟨a₂, ha2_ret⟩))
    (hea1_ne_f : ea₁ ≠ f) (hea2_ne_f : ea₂ ≠ f)
    (hea1_ne_e2 : ea₁ ≠ e₂) (hea2_ne_e2 : ea₂ ≠ e₂)
    (hea1_ne_e4 : ea₁ ≠ e₄) (hea2_ne_e4 : ea₂ ≠ e₄)
    (T : Finset (Fin (n - 4)))
    (extS : Bool → Bool → Finset (Fin n))
    (hext_mem_TG : ∀ buv b1 (w : Fin n), w ∉ ({u, v, u₁, v₁} : Finset (Fin n)) →
      (w ∈ extS buv b1 ↔ w ∈ T.image (fun x => (eV x).val)))
    (hext_u : ∀ buv b1, u ∈ extS buv b1 ↔ buv = true)
    (hext_v : ∀ buv b1, v ∈ extS buv b1 ↔ buv = true)
    (hext_u1 : ∀ buv b1, u₁ ∈ extS buv b1 ↔ b1 = true)
    (hext_v1 : ∀ buv b1, v₁ ∈ extS buv b1 ↔ b1 = true)
    (hTG_mem : ∀ (w : Fin n) (hw : mgRetainedDegree G {e₁, e₃} w = 3),
      w ∈ T.image (fun x => (eV x).val) ↔ eV.symm ⟨w, hw⟩ ∈ T) :
    ∀ buv b1 : Bool,
      ((u₂ ∈ T.image (fun x => (eV x).val) ∧ v₂ ∈ T.image (fun x => (eV x).val)) → buv = true) →
      ((u₂ ∉ T.image (fun x => (eV x).val) ∧ v₂ ∉ T.image (fun x => (eV x).val)) → buv = false) →
      ((a₁ ∈ T.image (fun x => (eV x).val) ∧ a₂ ∈ T.image (fun x => (eV x).val)) → b1 = true) →
      ((a₁ ∉ T.image (fun x => (eV x).val) ∧ a₂ ∉ T.image (fun x => (eV x).val)) → b1 = false) →
      (mgCut G (extS buv b1)).card ≤ (mgCut H T).card + (if buv ≠ b1 then 2 else 0) := by
  classical
  let X : Finset (Fin n) := {u, v, u₁, v₁}
  let spec : Finset (Fin G.edgeCount) := {e₁, e₃, f, e₂, e₄, g, ea₁, ea₂}
  let E_ord : Finset (Fin G.edgeCount) := Finset.univ.filter (fun e => e ∉ spec)
  let liftV (w : Fin n) (hw : mgRetainedDegree G {e₁, e₃} w = 3) : Fin (n - 4) := eV.symm ⟨w, hw⟩
  let TG : Finset (Fin n) := T.image (fun x => (eV x).val)
  intro buv b1 huvT huvF hb1T hb1F
  let S := extS buv b1
  let nonD := (mgCut G S) \ ({e₁, e₃} : Finset (Fin G.edgeCount))
  have hnonD_le : nonD.card ≤ (mgCut H T).card := by
    let toH : Fin G.edgeCount → Fin H.edgeCount := fun e =>
      if h : e ∈ E_ord then eE.symm (Sum.inl ⟨e, h⟩)
      else if e = e₂ ∨ e = f ∨ e = e₄ then eE.symm (Sum.inr 0)
      else eE.symm (Sum.inr 1)
    have hcross_pair : ∀ {e : Fin G.edgeCount} {x y : Fin n},
        G.endpoints e = s(x, y) → (e ∈ mgCut G S ↔ (x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S)) := by
      intro e x y hxy; rw [mem_mgCut_iff]; constructor
      · rintro ⟨p, q, hpq, hp, hq⟩; rw [hxy, Sym2.eq_iff] at hpq
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ⟨hp, hq⟩; exact Or.inr ⟨hp, hq⟩
      · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩); exact ⟨x, y, hxy, hx, hy⟩; exact ⟨y, x, by rw [hxy, Sym2.eq_swap], hy, hx⟩
    have hHcross : ∀ {j : Fin H.edgeCount} {x y : Fin (n - 4)},
        H.endpoints j = s(x, y) → (j ∈ mgCut H T ↔ (x ∈ T ∧ y ∉ T) ∨ (y ∈ T ∧ x ∉ T)) := by
      intro j x y hxy; rw [mem_mgCut_iff]; constructor
      · rintro ⟨p, q, hpq, hp, hq⟩; rw [hxy, Sym2.eq_iff] at hpq
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ⟨hp, hq⟩; exact Or.inr ⟨hp, hq⟩
      · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩); exact ⟨x, y, hxy, hx, hy⟩; exact ⟨y, x, by rw [hxy, Sym2.eq_swap], hy, hx⟩
    have hf_not : f ∉ mgCut G S := by rw [hcross_pair hf, hext_u, hext_v]; cases buv <;> simp
    have hg_not : g ∉ mgCut G S := by rw [hcross_pair hg, hext_u1, hext_v1]; cases b1 <;> simp
    have hu2S : u₂ ∈ S ↔ u₂ ∈ TG := hext_mem_TG buv b1 u₂ (by simp [X, huu2.symm, hvu2.symm, hu1u2.symm, hu2v1])
    have hv2S : v₂ ∈ S ↔ v₂ ∈ TG := hext_mem_TG buv b1 v₂ (by simp [X, huv2.symm, hvv2.symm, hu1v2.symm, hv1v2.symm])
    have ha1S : a₁ ∈ S ↔ a₁ ∈ TG := hext_mem_TG buv b1 a₁ (by simp [X, hua1.symm, ha1_ne_v, hu1a1.symm, ha1_ne_v1])
    have ha2S : a₂ ∈ S ↔ a₂ ∈ TG := hext_mem_TG buv b1 a₂ (by simp [X, ha2_ne_u, hva2.symm, ha2_ne_u1, hv1a2.symm])
    apply Finset.card_le_card_of_injOn toH
    · intro e he
      rw [Finset.mem_coe]
      simp only [Finset.mem_coe, nonD, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at he
      rcases he with ⟨hecut, hene1, hene3⟩
      by_cases hord : e ∈ E_ord
      · simp only [toH, dif_pos hord]
        have hHend : H.endpoints (eE.symm (Sum.inl ⟨e, hord⟩)) =
            s(liftV (ordPair ⟨e, hord⟩).1 (hord_ret e hord _ (by rw [hordPair ⟨e, hord⟩]; simp)),
              liftV (ordPair ⟨e, hord⟩).2 (hord_ret e hord _ (by rw [hordPair ⟨e, hord⟩]; simp))) := hHend_inl ⟨e, hord⟩
        rw [hHcross hHend, ← hTG_mem, ← hTG_mem]
        rw [hcross_pair (hordPair ⟨e, hord⟩)] at hecut
        have hp1 : (ordPair ⟨e, hord⟩).1 ∉ X := by
          intro hx; have h2 := hret2 _ hx; have h3 := hord_ret e hord _ (by rw [hordPair ⟨e, hord⟩, Sym2.mem_iff]; exact Or.inl rfl); omega
        have hp2 : (ordPair ⟨e, hord⟩).2 ∉ X := by
          intro hx; have h2 := hret2 _ hx; have h3 := hord_ret e hord _ (by rw [hordPair ⟨e, hord⟩, Sym2.mem_iff]; exact Or.inr rfl); omega
        rwa [hext_mem_TG buv b1 _ hp1, hext_mem_TG buv b1 _ hp2] at hecut
      · have hspec : e ∈ spec := by by_contra hns; exact hord (Finset.mem_filter.2 ⟨Finset.mem_univ _, hns⟩)
        simp only [spec, Finset.mem_insert, Finset.mem_singleton] at hspec
        have h6 : e = f ∨ e = e₂ ∨ e = e₄ ∨ e = g ∨ e = ea₁ ∨ e = ea₂ := by
          rcases hspec with rfl | rfl | hrest
          · exact absurd rfl hene1
          · exact absurd rfl hene3
          · exact hrest
        rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hecut hf_not
        · simp [toH, hord]
          have hHend : H.endpoints (eE.symm (Sum.inr 0)) = s(liftV u₂ hu2_ret, liftV v₂ hv2_ret) := hHend_0
          rw [hHcross hHend, ← hTG_mem, ← hTG_mem]
          rw [hcross_pair he₂, hext_u, hu2S] at hecut
          by_cases hu2 : u₂ ∈ TG <;> by_cases hv2 : v₂ ∈ TG
          · rw [huvT ⟨hu2, hv2⟩] at hecut; simp [hu2] at hecut
          · exact Or.inl ⟨hu2, hv2⟩
          · exact Or.inr ⟨hv2, hu2⟩
          · rw [huvF ⟨hu2, hv2⟩] at hecut; simp [hu2] at hecut
        · simp [toH, hord]
          have hHend : H.endpoints (eE.symm (Sum.inr 0)) = s(liftV u₂ hu2_ret, liftV v₂ hv2_ret) := hHend_0
          rw [hHcross hHend, ← hTG_mem, ← hTG_mem]
          rw [hcross_pair he₄, hext_v, hv2S] at hecut
          by_cases hu2 : u₂ ∈ TG <;> by_cases hv2 : v₂ ∈ TG
          · rw [huvT ⟨hu2, hv2⟩] at hecut; simp [hv2] at hecut
          · exact Or.inl ⟨hu2, hv2⟩
          · exact Or.inr ⟨hv2, hu2⟩
          · rw [huvF ⟨hu2, hv2⟩] at hecut; simp [hv2] at hecut
        · exact absurd hecut hg_not
        · simp [toH, hord, hea1_ne_e2, hea1_ne_f, hea1_ne_e4]
          have hHend : H.endpoints (eE.symm (Sum.inr 1)) = s(liftV a₁ ha1_ret, liftV a₂ ha2_ret) := hHend_1
          rw [hHcross hHend, ← hTG_mem, ← hTG_mem]
          rw [hcross_pair hea₁, hext_u1, ha1S] at hecut
          by_cases ha1 : a₁ ∈ TG <;> by_cases ha2 : a₂ ∈ TG
          · rw [hb1T ⟨ha1, ha2⟩] at hecut; simp [ha1] at hecut
          · exact Or.inl ⟨ha1, ha2⟩
          · exact Or.inr ⟨ha2, ha1⟩
          · rw [hb1F ⟨ha1, ha2⟩] at hecut; simp [ha1] at hecut
        · simp [toH, hord, hea2_ne_e2, hea2_ne_f, hea2_ne_e4]
          have hHend : H.endpoints (eE.symm (Sum.inr 1)) = s(liftV a₁ ha1_ret, liftV a₂ ha2_ret) := hHend_1
          rw [hHcross hHend, ← hTG_mem, ← hTG_mem]
          rw [hcross_pair hea₂, hext_v1, ha2S] at hecut
          by_cases ha1 : a₁ ∈ TG <;> by_cases ha2 : a₂ ∈ TG
          · rw [hb1T ⟨ha1, ha2⟩] at hecut; simp [ha2] at hecut
          · exact Or.inl ⟨ha1, ha2⟩
          · exact Or.inr ⟨ha2, ha1⟩
          · rw [hb1F ⟨ha1, ha2⟩] at hecut; simp [ha2] at hecut
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, nonD, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
      have hxy' : eE (toH x) = eE (toH y) := congrArg eE hxy
      by_cases hxord : x ∈ E_ord <;> by_cases hyord : y ∈ E_ord
      · simp [toH, hxord, hyord] at hxy'; exact hxy'
      · simp [toH, hxord, hyord] at hxy'; split_ifs at hxy' <;> simp at hxy'
      · simp [toH, hxord, hyord] at hxy'; split_ifs at hxy' <;> simp at hxy'
      · have hxspec : x ∈ spec := by by_contra hns; exact hxord (Finset.mem_filter.2 ⟨Finset.mem_univ _, hns⟩)
        have hyspec : y ∈ spec := by by_contra hns; exact hyord (Finset.mem_filter.2 ⟨Finset.mem_univ _, hns⟩)
        simp only [spec, Finset.mem_insert, Finset.mem_singleton] at hxspec hyspec
        have hx6 : x = f ∨ x = e₂ ∨ x = e₄ ∨ x = g ∨ x = ea₁ ∨ x = ea₂ := by
          rcases hxspec with rfl | rfl | hrest
          · exact absurd rfl hx.2.1
          · exact absurd rfl hx.2.2
          · exact hrest
        have hy6 : y = f ∨ y = e₂ ∨ y = e₄ ∨ y = g ∨ y = ea₁ ∨ y = ea₂ := by
          rcases hyspec with rfl | rfl | hrest
          · exact absurd rfl hy.2.1
          · exact absurd rfl hy.2.2
          · exact hrest
        have hnot_both_e2_e4 : ¬ (e₂ ∈ mgCut G S ∧ e₄ ∈ mgCut G S) := by
          rintro ⟨h2, h4⟩
          rw [hcross_pair he₂, hext_u, hu2S] at h2
          rw [hcross_pair he₄, hext_v, hv2S] at h4
          by_cases hu2 : u₂ ∈ TG <;> by_cases hv2 : v₂ ∈ TG
          · rw [huvT ⟨hu2, hv2⟩] at h2; simp [hu2] at h2
          · cases buv <;> simp [hu2, hv2] at h2 h4
          · cases buv <;> simp [hu2, hv2] at h2 h4
          · rw [huvF ⟨hu2, hv2⟩] at h2; simp [hu2] at h2
        have hnot_both_a1_a2 : ¬ (ea₁ ∈ mgCut G S ∧ ea₂ ∈ mgCut G S) := by
          rintro ⟨h1, h2⟩
          rw [hcross_pair hea₁, hext_u1, ha1S] at h1
          rw [hcross_pair hea₂, hext_v1, ha2S] at h2
          by_cases ha1 : a₁ ∈ TG <;> by_cases ha2 : a₂ ∈ TG
          · rw [hb1T ⟨ha1, ha2⟩] at h1; simp [ha1] at h1
          · cases b1 <;> simp [ha1, ha2] at h1 h2
          · cases b1 <;> simp [ha1, ha2] at h1 h2
          · rw [hb1F ⟨ha1, ha2⟩] at h1; simp [ha1] at h1
        rcases hx6 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hx.1 hf_not
        · rcases hy6 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hy.1 hf_not
          · rfl
          · exact absurd ⟨hx.1, hy.1⟩ hnot_both_e2_e4
          · exact absurd hy.1 hg_not
          · simp [toH, hxord, hyord, hea1_ne_e2, hea1_ne_f, hea1_ne_e4] at hxy'
          · simp [toH, hxord, hyord, hea2_ne_e2, hea2_ne_f, hea2_ne_e4] at hxy'
        · rcases hy6 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hy.1 hf_not
          · exact absurd ⟨hy.1, hx.1⟩ hnot_both_e2_e4
          · rfl
          · exact absurd hy.1 hg_not
          · simp [toH, hxord, hyord, hea1_ne_e2, hea1_ne_f, hea1_ne_e4] at hxy'
          · simp [toH, hxord, hyord, hea2_ne_e2, hea2_ne_f, hea2_ne_e4] at hxy'
        · exact absurd hx.1 hg_not
        · rcases hy6 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hy.1 hf_not
          · simp [toH, hxord, hyord, hea1_ne_e2, hea1_ne_f, hea1_ne_e4] at hxy'
          · simp [toH, hxord, hyord, hea1_ne_e2, hea1_ne_f, hea1_ne_e4] at hxy'
          · exact absurd hy.1 hg_not
          · rfl
          · exact absurd ⟨hx.1, hy.1⟩ hnot_both_a1_a2
        · rcases hy6 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hy.1 hf_not
          · simp [toH, hxord, hyord, hea2_ne_e2, hea2_ne_f, hea2_ne_e4] at hxy'
          · simp [toH, hxord, hyord, hea2_ne_e2, hea2_ne_f, hea2_ne_e4] at hxy'
          · exact absurd hy.1 hg_not
          · exact absurd ⟨hy.1, hx.1⟩ hnot_both_a1_a2
          · rfl
  have hcut_sub : mgCut G S ⊆ nonD ∪ (if buv ≠ b1 then ({e₁, e₃} : Finset _) else ∅) := by
    intro e he
    by_cases h1 : e = e₁
    · subst h1
      have hne : buv ≠ b1 := by
        intro heq; rw [mem_mgCut_iff] at he
        rcases he with ⟨p, q, hpq, hp, hq⟩; rw [he₁, Sym2.eq_iff] at hpq
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hext_u] at hp; rw [hext_u1] at hq; exact hq (heq ▸ hp)
        · rw [hext_u1] at hp; rw [hext_u] at hq; exact hq (heq.symm ▸ hp)
      simp [hne]
    · by_cases h3 : e = e₃
      · subst h3
        have hne : buv ≠ b1 := by
          intro heq; rw [mem_mgCut_iff] at he
          rcases he with ⟨p, q, hpq, hp, hq⟩; rw [he₃, Sym2.eq_iff] at hpq
          rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hext_v] at hp; rw [hext_v1] at hq; exact hq (heq ▸ hp)
          · rw [hext_v1] at hp; rw [hext_v] at hq; exact hq (heq.symm ▸ hp)
        simp [hne]
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨he, by simp [h1, h3]⟩)
  calc (mgCut G S).card
      ≤ (nonD ∪ (if buv ≠ b1 then ({e₁, e₃} : Finset _) else ∅)).card := Finset.card_le_card hcut_sub
    _ ≤ nonD.card + (if buv ≠ b1 then 2 else 0) := by
        by_cases c : buv = b1
        · rw [if_neg (not_not.2 c), if_neg (not_not.2 c)]; simp
        · rw [if_pos c, if_pos c]
          have h1 := Finset.card_union_le nonD ({e₁, e₃} : Finset _)
          have h2 : ({e₁, e₃} : Finset (Fin G.edgeCount)).card ≤ 2 := by
            have := Finset.card_insert_le e₁ ({e₃} : Finset _); rw [Finset.card_singleton] at this; exact this
          omega
    _ ≤ (mgCut H T).card + (if buv ≠ b1 then 2 else 0) := by omega

private lemma case2_edgeConnected3 {n : ℕ} (G : CubicMultigraph n)
    (H : CubicMultigraph (n - 4))
    (hn : 8 ≤ n) (he4 : mgEssentiallyFourEdgeConnected G)
    (hHsimp : mgSimple H ∅) (hHcubic : mgCubic H)
    {f e₁ e₂ e₃ e₄ g ea₁ ea₂ : Fin G.edgeCount}
    {u v u₁ u₂ v₁ v₂ a₁ a₂ : Fin n}
    (hf : G.endpoints f = s(u, v))
    (he₁ : G.endpoints e₁ = s(u, u₁)) (he₂ : G.endpoints e₂ = s(u, u₂))
    (he₃ : G.endpoints e₃ = s(v, v₁)) (he₄ : G.endpoints e₄ = s(v, v₂))
    (hg : G.endpoints g = s(u₁, v₁))
    (hea₁ : G.endpoints ea₁ = s(u₁, a₁)) (hea₂ : G.endpoints ea₂ = s(v₁, a₂))
    (huv : u ≠ v) (huu1 : u ≠ u₁) (huu2 : u ≠ u₂) (huv1 : u ≠ v₁) (huv2 : u ≠ v₂)
    (hvu1 : v ≠ u₁) (hvu2 : v ≠ u₂) (hvv1 : v ≠ v₁) (hvv2 : v ≠ v₂)
    (hu1u2 : u₁ ≠ u₂) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v1 : u₂ ≠ v₁) (hv1v2 : v₁ ≠ v₂)
    (hua1 : u ≠ a₁) (hu1a1 : u₁ ≠ a₁) (ha1_ne_v : a₁ ≠ v) (ha1_ne_v1 : a₁ ≠ v₁)
    (hva2 : v ≠ a₂) (hv1a2 : v₁ ≠ a₂) (ha2_ne_u : a₂ ≠ u) (ha2_ne_u1 : a₂ ≠ u₁)
    (hnobad : ¬ HasBadCut G u v u₂ v₂ u₁ v₁)
    (hret2 : ∀ w : Fin n, w ∈ ({u, v, u₁, v₁} : Finset (Fin n)) → mgRetainedDegree G {e₁, e₃} w = 2)
    (hu2_ret : mgRetainedDegree G {e₁, e₃} u₂ = 3) (hv2_ret : mgRetainedDegree G {e₁, e₃} v₂ = 3)
    (ha1_ret : mgRetainedDegree G {e₁, e₃} a₁ = 3) (ha2_ret : mgRetainedDegree G {e₁, e₃} a₂ = 3)
    (eV : Fin (n - 4) ≃ {w : Fin n // mgRetainedDegree G {e₁, e₃} w = 3})
    (eE : Fin H.edgeCount ≃ {e : Fin G.edgeCount // e ∈ Finset.univ.filter (fun e => e ∉ ({e₁, e₃, f, e₂, e₄, g, ea₁, ea₂} : Finset (Fin G.edgeCount)))} ⊕ Fin 2)
    (hord_ret : ∀ e ∈ Finset.univ.filter (fun e => e ∉ ({e₁, e₃, f, e₂, e₄, g, ea₁, ea₂} : Finset (Fin G.edgeCount))), ∀ w ∈ G.endpoints e, mgRetainedDegree G {e₁, e₃} w = 3)
    (ordPair : {e : Fin G.edgeCount // e ∈ Finset.univ.filter (fun e => e ∉ ({e₁, e₃, f, e₂, e₄, g, ea₁, ea₂} : Finset (Fin G.edgeCount)))} → Fin n × Fin n)
    (hordPair : ∀ e, G.endpoints e.val = s((ordPair e).1, (ordPair e).2))
    (hHend_inl : ∀ e, H.endpoints (eE.symm (Sum.inl e)) =
      s(eV.symm ⟨(ordPair e).1, hord_ret e.val e.property _ (by rw [hordPair e]; simp)⟩,
        eV.symm ⟨(ordPair e).2, hord_ret e.val e.property _ (by rw [hordPair e]; simp)⟩))
    (hHend_0 : H.endpoints (eE.symm (Sum.inr 0)) = s(eV.symm ⟨u₂, hu2_ret⟩, eV.symm ⟨v₂, hv2_ret⟩))
    (hHend_1 : H.endpoints (eE.symm (Sum.inr 1)) = s(eV.symm ⟨a₁, ha1_ret⟩, eV.symm ⟨a₂, ha2_ret⟩))
    (hea1_ne_f : ea₁ ≠ f) (hea2_ne_f : ea₂ ≠ f)
    (hea1_ne_e2 : ea₁ ≠ e₂) (hea2_ne_e2 : ea₂ ≠ e₂)
    (hea1_ne_e4 : ea₁ ≠ e₄) (hea2_ne_e4 : ea₂ ≠ e₄) :
    mgEdgeConnected H 3 := by
  classical
  let X : Finset (Fin n) := {u, v, u₁, v₁}
  apply edgeConnected3_of_cut_ge3 H (by omega)
  intro T hT1 hTlt
  by_contra hlt3
  have hTcut2 : (mgCut H T).card ≤ 2 := by omega
  have hTge2 : 2 ≤ T.card := by
    by_contra h1
    have hTeq1 : T.card = 1 := by omega
    have hbal := cut_add_two_internal H hHsimp hHcubic T
    have hint0 : (mgInternal H T).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj; rw [mem_mgInternal_iff] at hj
      rcases sym2_exists_eq (H.endpoints j) with ⟨x, y, hxy⟩
      have hne := endpoints_ne_of_simple H hHsimp hxy
      have hx := hj x (by rw [hxy]; simp)
      have hy := hj y (by rw [hxy]; simp)
      rcases Finset.card_eq_one.1 hTeq1 with ⟨z, hz⟩
      rw [hz, Finset.mem_singleton] at hx hy
      exact hne (hx.trans hy.symm)
    omega
  have hTle : T.card + 2 ≤ n - 4 := by
    by_contra h1
    have hTceq1 : Tᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin]; omega
    have hbal := cut_add_two_internal H hHsimp hHcubic Tᶜ
    have hint0 : (mgInternal H Tᶜ).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj; rw [mem_mgInternal_iff] at hj
      rcases sym2_exists_eq (H.endpoints j) with ⟨x, y, hxy⟩
      have hne := endpoints_ne_of_simple H hHsimp hxy
      have hx := hj x (by rw [hxy]; simp)
      have hy := hj y (by rw [hxy]; simp)
      rcases Finset.card_eq_one.1 hTceq1 with ⟨z, hz⟩
      rw [hz, Finset.mem_singleton] at hx hy
      exact hne (hx.trans hy.symm)
    rw [mgCut_compl] at hbal; omega
  let TG : Finset (Fin n) := T.image (fun x => (eV x).val)
  have hTG_mem : ∀ (w : Fin n) (hw : mgRetainedDegree G {e₁, e₃} w = 3),
      w ∈ TG ↔ eV.symm ⟨w, hw⟩ ∈ T := by
    intro w hw
    simp only [TG, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, hxw⟩
      have : x = eV.symm ⟨w, hw⟩ := by apply eV.injective; apply Subtype.ext; simpa using hxw
      rwa [← this]
    · intro h; exact ⟨eV.symm ⟨w, hw⟩, h, by simp⟩
  have hTG_disj : Disjoint TG X := by
    rw [Finset.disjoint_left]
    intro w hwTG hwX
    rcases Finset.mem_image.1 hwTG with ⟨x, _, rfl⟩
    have h3 := (eV x).property; have h2 := hret2 (eV x).val hwX; omega
  have hTG_card : TG.card = T.card := by
    rw [Finset.card_image_of_injective]; intro x y hxy; exact eV.injective (Subtype.ext hxy)
  let extS (buv b1 : Bool) : Finset (Fin n) :=
    TG ∪ (if buv then {u, v} else ∅) ∪ (if b1 then {u₁, v₁} else ∅)
  have hext_mem_TG : ∀ buv b1 (w : Fin n), w ∉ X → (w ∈ extS buv b1 ↔ w ∈ TG) := by
    intro buv b1 w hwX
    simp only [extS, Finset.mem_union]
    have h1 : w ∉ (if buv then ({u, v} : Finset (Fin n)) else ∅) := by
      split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, not_or, not_false_eq_true]
      exact ⟨fun h => hwX (by rw [h]; simp [X]), fun h => hwX (by rw [h]; simp [X])⟩
    have h2 : w ∉ (if b1 then ({u₁, v₁} : Finset (Fin n)) else ∅) := by
      split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, not_or, not_false_eq_true]
      exact ⟨fun h => hwX (by rw [h]; simp [X]), fun h => hwX (by rw [h]; simp [X])⟩
    simp [h1, h2]
  have hext_u : ∀ buv b1, u ∈ extS buv b1 ↔ buv = true := by
    intro buv b1
    have huTG : u ∉ TG := fun h => Finset.disjoint_left.1 hTG_disj h (by simp [X])
    simp only [extS, Finset.mem_union, huTG, false_or]
    cases buv <;> cases b1 <;> simp [huv, huu1, huv1]
  have hext_v : ∀ buv b1, v ∈ extS buv b1 ↔ buv = true := by
    intro buv b1
    have hvTG : v ∉ TG := fun h => Finset.disjoint_left.1 hTG_disj h (by simp [X])
    simp only [extS, Finset.mem_union, hvTG, false_or]
    cases buv <;> cases b1 <;> simp [huv.symm, hvu1, hvv1]
  have hext_u1 : ∀ buv b1, u₁ ∈ extS buv b1 ↔ b1 = true := by
    intro buv b1
    have hu1TG : u₁ ∉ TG := fun h => Finset.disjoint_left.1 hTG_disj h (by simp [X])
    simp only [extS, Finset.mem_union, hu1TG, false_or]
    cases buv <;> cases b1 <;> simp [huu1.symm, hvu1.symm, hu1v1]
  have hext_v1 : ∀ buv b1, v₁ ∈ extS buv b1 ↔ b1 = true := by
    intro buv b1
    have hv1TG : v₁ ∉ TG := fun h => Finset.disjoint_left.1 hTG_disj h (by simp [X])
    simp only [extS, Finset.mem_union, hv1TG, false_or]
    cases buv <;> cases b1 <;> simp [huv1.symm, hvv1.symm, hu1v1.symm]
  have hext_card : ∀ buv b1, 2 ≤ (extS buv b1).card ∧ (extS buv b1).card + 2 ≤ n := by
    intro buv b1
    have hge : TG.card ≤ (extS buv b1).card := Finset.card_le_card (by intro x hx; simp [extS, hx])
    have hle : (extS buv b1).card ≤ TG.card + 4 := by
      have hsub : extS buv b1 ⊆ TG ∪ X := by
        intro x hx; simp only [extS, Finset.mem_union] at hx
        rcases hx with (hx | hx) | hx
        · exact Finset.mem_union_left _ hx
        · apply Finset.mem_union_right; split_ifs at hx
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [X]
          · exact absurd hx (Finset.notMem_empty _)
        · apply Finset.mem_union_right; split_ifs at hx
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [X]
          · exact absurd hx (Finset.notMem_empty _)
      have hX4 : X.card = 4 := by
        repeat (rw [Finset.card_insert_of_notMem]; swap; · simp [huv, huu1, huv1, hvu1, hvv1, hu1v1])
        simp
      calc (extS buv b1).card ≤ (TG ∪ X).card := Finset.card_le_card hsub
        _ ≤ TG.card + X.card := Finset.card_union_le _ _
        _ = TG.card + 4 := by rw [hX4]
    omega
  have hcompat_bound := case2_compat_bound G H hf he₁ he₂ he₃ he₄ hg hea₁ hea₂
    huu2 huv2 hvu2 hvv2 hu1u2 hu1v2 hu2v1 hv1v2
    hua1 hu1a1 ha1_ne_v ha1_ne_v1 hva2 hv1a2 ha2_ne_u ha2_ne_u1
    hret2 hu2_ret hv2_ret ha1_ret ha2_ret
    eV eE hord_ret ordPair hordPair hHend_inl hHend_0 hHend_1
    hea1_ne_f hea2_ne_f hea1_ne_e2 hea2_ne_e2 hea1_ne_e4 hea2_ne_e4
    T extS hext_mem_TG hext_u hext_v hext_u1 hext_v1 hTG_mem
  have hforce : ∀ buv b1 : Bool,
      ((u₂ ∈ TG ∧ v₂ ∈ TG) → buv = true) → ((u₂ ∉ TG ∧ v₂ ∉ TG) → buv = false) →
      ((a₁ ∈ TG ∧ a₂ ∈ TG) → b1 = true) → ((a₁ ∉ TG ∧ a₂ ∉ TG) → b1 = false) →
      buv ≠ b1 ∧ (mgCut G (extS buv b1)).card = 4 := by
    intro buv b1 h1 h2 h3 h4
    have hbd := hcompat_bound buv b1 h1 h2 h3 h4
    have hcd := hext_card buv b1
    have hge4 := he4.2 (extS buv b1) hcd.1 hcd.2
    by_cases c : buv = b1
    · rw [if_neg (not_not.2 c)] at hbd; omega
    · rw [if_pos c] at hbd; exact ⟨c, by omega⟩
  obtain ⟨b1_0, hb1_0T, hb1_0F⟩ : ∃ b : Bool, ((a₁ ∈ TG ∧ a₂ ∈ TG) → b = true) ∧ ((a₁ ∉ TG ∧ a₂ ∉ TG) → b = false) := by
    by_cases h : a₁ ∈ TG ∧ a₂ ∈ TG
    · exact ⟨true, fun _ => rfl, fun hf => absurd h.1 hf.1⟩
    · exact ⟨false, fun ht => absurd ht h, fun _ => rfl⟩
  have huv_same : u₂ ∈ TG ↔ v₂ ∈ TG := by
    by_contra hdiff
    have hnt : ¬ (u₂ ∈ TG ∧ v₂ ∈ TG) := fun ⟨h1, h2⟩ => hdiff ⟨fun _ => h2, fun _ => h1⟩
    have hnf : ¬ (u₂ ∉ TG ∧ v₂ ∉ TG) := fun ⟨h1, h2⟩ => hdiff ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    exact (hforce b1_0 b1_0 (fun h => absurd h hnt) (fun h => absurd h hnf) hb1_0T hb1_0F).1 rfl
  by_cases hu2 : u₂ ∈ TG
  · have hv2 : v₂ ∈ TG := huv_same.1 hu2
    have hf := hforce true b1_0 (fun _ => rfl) (fun h => absurd hu2 h.1) hb1_0T hb1_0F
    have hb1f : b1_0 = false := by cases b1_0; rfl; exact absurd rfl hf.1
    have hcd := hext_card true b1_0
    apply hnobad
    refine ⟨extS true b1_0, hcd.1, hcd.2, hf.2,
      (hext_u _ _).2 rfl, (hext_v _ _).2 rfl,
      (hext_mem_TG _ _ u₂ (by simp [X, huu2.symm, hvu2.symm, hu1u2.symm, hu2v1])).2 hu2,
      (hext_mem_TG _ _ v₂ (by simp [X, huv2.symm, hvv2.symm, hu1v2.symm, hv1v2.symm])).2 hv2,
      by rw [hext_u1, hb1f]; simp, by rw [hext_v1, hb1f]; simp⟩
  · have hv2 : v₂ ∉ TG := fun h => hu2 (huv_same.2 h)
    obtain ⟨b1_1, hb1_1T, hb1_1F⟩ : ∃ b : Bool, ((a₁ ∈ TG ∧ a₂ ∈ TG) → b = true) ∧ ((a₁ ∉ TG ∧ a₂ ∉ TG) → b = false) := by
      by_cases h : a₁ ∈ TG ∨ a₂ ∈ TG
      · exact ⟨true, fun _ => rfl, fun hf => by rcases h with h | h; exact absurd h hf.1; exact absurd h hf.2⟩
      · exact ⟨false, fun ht => absurd (Or.inl ht.1) h, fun _ => rfl⟩
    have hf := hforce false b1_1 (fun h => absurd h.1 hu2) (fun _ => rfl) hb1_1T hb1_1F
    have hb1t : b1_1 = true := by cases b1_1; exact absurd rfl hf.1; rfl
    have hcd := hext_card false b1_1
    have hSc1 : 2 ≤ (extS false b1_1)ᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
    have hSc2 : (extS false b1_1)ᶜ.card + 2 ≤ n := by rw [Finset.card_compl, Fintype.card_fin]; omega
    have hSccut : (mgCut G (extS false b1_1)ᶜ).card = 4 := by rw [mgCut_compl]; exact hf.2
    apply hnobad
    refine ⟨(extS false b1_1)ᶜ, hSc1, hSc2, hSccut,
      Finset.mem_compl.2 (by rw [hext_u]; simp),
      Finset.mem_compl.2 (by rw [hext_v]; simp),
      Finset.mem_compl.2 (by rw [hext_mem_TG _ _ u₂ (by simp [X, huu2.symm, hvu2.symm, hu1u2.symm, hu2v1])]; exact hu2),
      Finset.mem_compl.2 (by rw [hext_mem_TG _ _ v₂ (by simp [X, huv2.symm, hvv2.symm, hu1v2.symm, hv1v2.symm])]; exact hv2),
      by simp [hext_u1, hb1t], by simp [hext_v1, hb1t]⟩

private lemma validPairReduction_of_adj_u1_v1 {n : ℕ} (G : CubicMultigraph n)
    (hn : 8 ≤ n) (hsimp : mgSimple G ∅) (hcubic : mgCubic G) (he4 : mgEssentiallyFourEdgeConnected G)
    {f e₁ e₂ e₃ e₄ : Fin G.edgeCount} {u v u₁ u₂ v₁ v₂ : Fin n}
    (hf : G.endpoints f = s(u, v))
    (he₁ : G.endpoints e₁ = s(u, u₁)) (he₂ : G.endpoints e₂ = s(u, u₂))
    (he₃ : G.endpoints e₃ = s(v, v₁)) (he₄ : G.endpoints e₄ = s(v, v₂))
    (huv : u ≠ v) (huu1 : u ≠ u₁) (huu2 : u ≠ u₂) (huv1 : u ≠ v₁) (huv2 : u ≠ v₂)
    (hvu1 : v ≠ u₁) (hvu2 : v ≠ u₂) (hvv1 : v ≠ v₁) (hvv2 : v ≠ v₂)
    (hu1u2 : u₁ ≠ u₂) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v1 : u₂ ≠ v₁) (hu2v2 : u₂ ≠ v₂) (hv1v2 : v₁ ≠ v₂)
    (hinc_u : ∀ e, u ∈ G.endpoints e ↔ e = f ∨ e = e₁ ∨ e = e₂)
    (hinc_v : ∀ e, v ∈ G.endpoints e ↔ e = f ∨ e = e₃ ∨ e = e₄)
    (hadj : mgAdj G u₁ v₁)
    (hnobad : ¬ HasBadCut G u v u₂ v₂ u₁ v₁) :
    mgValidPairReduction G f {e₁, e₃} := by
  classical
  have hnotri : ∀ {a b c : Fin n}, mgAdj G a b → mgAdj G b c → mgAdj G c a → False :=
    fun hab hbc hca => no_triangle G hsimp hcubic he4 hn hab hbc hca
  have hpair_ne : ∀ {x₁ y₁ x₂ y₂ : Fin n} {p q : Fin G.edgeCount},
      G.endpoints p = s(x₁, y₁) → G.endpoints q = s(x₂, y₂) →
      (x₁ ≠ x₂ ∨ y₁ ≠ y₂) → (x₁ ≠ y₂ ∨ y₁ ≠ x₂) → p ≠ q := by
    intro _ _ _ _ p q hp hq h1 h2 heq
    subst heq; rw [hp] at hq; rw [Sym2.eq_iff] at hq
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h1 with h | h <;> exact h rfl
    · rcases h2 with h | h <;> exact h rfl
  have he13 : e₁ ≠ e₃ := hpair_ne he₁ he₃ (Or.inl huv) (Or.inl huv1)
  have hDcard : ({e₁, e₃} : Finset (Fin G.edgeCount)).card = 2 := Finset.card_pair he13
  have hDmatch : mgMatching G {e₁, e₃} := by
    intro a ha b hb w hwa hwb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · rw [he₁, Sym2.mem_iff] at hwa; rw [he₃, Sym2.mem_iff] at hwb
      rcases hwa with rfl | rfl <;> rcases hwb with h | h
      · exact absurd h huv
      · exact absurd h huv1
      · exact absurd h hvu1.symm
      · exact absurd h hu1v1
    · rw [he₃, Sym2.mem_iff] at hwa; rw [he₁, Sym2.mem_iff] at hwb
      rcases hwa with rfl | rfl <;> rcases hwb with h | h
      · exact absurd h huv.symm
      · exact absurd h hvu1
      · exact absurd h huv1.symm
      · exact absurd h hu1v1.symm
    · rfl
  refine ⟨hDcard, hDmatch, ?_⟩
  rcases hadj with ⟨g, hg⟩
  have hg_ne_e1 : g ≠ e₁ := hpair_ne hg he₁ (Or.inl huu1.symm) (Or.inr huv1.symm)
  have hg_ne_e3 : g ≠ e₃ := hpair_ne hg he₃ (Or.inl hvu1.symm) (Or.inl hu1v1)
  rcases cubic_third_edge G hsimp hcubic (show G.endpoints e₁ = s(u₁, u) by rw [he₁, Sym2.eq_swap]) hg hg_ne_e1.symm with
    ⟨ea₁, a₁, hea₁, hea1_ne_e1, hea1_ne_g, hu1a1, hua1, hv1a1, hinc_u1⟩
  rcases cubic_third_edge G hsimp hcubic (show G.endpoints e₃ = s(v₁, v) by rw [he₃, Sym2.eq_swap]) (show G.endpoints g = s(v₁, u₁) by rw [hg, Sym2.eq_swap]) hg_ne_e3.symm with
    ⟨ea₂, a₂, hea₂, hea2_ne_e3, hea2_ne_g, hv1a2, hva2, hu1a2, hinc_v1⟩
  have ha1_ne_v : a₁ ≠ v := by rintro rfl; exact hnotri ⟨g, hg⟩ ⟨e₃, by rw [he₃, Sym2.eq_swap]⟩ ⟨ea₁, by rw [hea₁, Sym2.eq_swap]⟩
  have ha1_ne_v1 : a₁ ≠ v₁ := hv1a1.symm
  have ha2_ne_u : a₂ ≠ u := by rintro rfl; exact hnotri ⟨g, hg⟩ ⟨ea₂, hea₂⟩ ⟨e₁, he₁⟩
  have ha2_ne_u1 : a₂ ≠ u₁ := hu1a2.symm
  have ha1a2 : a₁ ≠ a₂ := by rintro rfl; exact hnotri ⟨g, hg⟩ ⟨ea₂, hea₂⟩ ⟨ea₁, by rw [hea₁, Sym2.eq_swap]⟩
  have hu2a1 : u₂ ≠ a₁ := by rintro rfl; exact hnotri ⟨e₁, he₁⟩ ⟨ea₁, hea₁⟩ ⟨e₂, by rw [he₂, Sym2.eq_swap]⟩
  have hv2a2 : v₂ ≠ a₂ := by rintro rfl; exact hnotri ⟨e₃, he₃⟩ ⟨ea₂, hea₂⟩ ⟨e₄, by rw [he₄, Sym2.eq_swap]⟩
  have hu2a2 : u₂ ≠ a₂ := by
    rintro rfl
    exact no_five_set_six_edges G hsimp hcubic he4 hn huv.symm hvv1 hvu1 hvu2 huv1 huu1 huu2 hu1v1.symm hu2v1.symm hu1u2
      ⟨f, by rw [hf, Sym2.eq_swap]⟩ ⟨e₃, he₃⟩ ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ⟨g, by rw [hg, Sym2.eq_swap]⟩ ⟨ea₂, hea₂⟩
  have hv2a1 : v₂ ≠ a₁ := by
    rintro rfl
    exact no_five_set_six_edges G hsimp hcubic he4 hn huv huu1 huv1 huv2 hvu1 hvv1 hvv2 hu1v1 hu1v2 hv1v2
      ⟨f, hf⟩ ⟨e₁, he₁⟩ ⟨e₃, he₃⟩ ⟨e₄, he₄⟩ ⟨g, hg⟩ ⟨ea₁, hea₁⟩
  have hret := retainedDegree_of_pair G hcubic he₁ he₃ huv huu1 huv1 hvu1 hvv1 hu1v1
  let X : Finset (Fin n) := {u, v, u₁, v₁}
  have hret3 : ∀ w : Fin n, w ∉ X → mgRetainedDegree G {e₁, e₃} w = 3 := hret.2
  have hret2 : ∀ w : Fin n, w ∈ X → mgRetainedDegree G {e₁, e₃} w = 2 := hret.1
  have hu2_ret : mgRetainedDegree G {e₁, e₃} u₂ = 3 := hret3 u₂ (by simp [X, huu2.symm, hvu2.symm, hu1u2.symm, hu2v1])
  have hv2_ret : mgRetainedDegree G {e₁, e₃} v₂ = 3 := hret3 v₂ (by simp [X, huv2.symm, hvv2.symm, hu1v2.symm, hv1v2.symm])
  have ha1_ret : mgRetainedDegree G {e₁, e₃} a₁ = 3 := hret3 a₁ (by simp [X, hua1.symm, ha1_ne_v, hu1a1.symm, ha1_ne_v1])
  have ha2_ret : mgRetainedDegree G {e₁, e₃} a₂ = 3 := hret3 a₂ (by simp [X, ha2_ne_u, hva2.symm, ha2_ne_u1, hv1a2.symm])
  have hcardV := card_retainedVertex_eq G hcubic hn he₁ he₃ huv huu1 huv1 hvu1 hvv1 hu1v1
  let eV : Fin (n - 4) ≃ {w : Fin n // mgRetainedDegree G {e₁, e₃} w = 3} :=
    Fintype.equivOfCardEq (by simp [hcardV])
  let spec : Finset (Fin G.edgeCount) := {e₁, e₃, f, e₂, e₄, g, ea₁, ea₂}
  let E_ord : Finset (Fin G.edgeCount) := Finset.univ.filter (fun e => e ∉ spec)
  have hord_ret : ∀ e ∈ E_ord, ∀ w ∈ G.endpoints e, mgRetainedDegree G {e₁, e₃} w = 3 := by
    intro e he w hw
    have hns := (Finset.mem_filter.1 he).2
    apply hret3 w
    simp only [X, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl; rcases (hinc_u e).1 hw with rfl | rfl | rfl <;> exact hns (by simp [spec])
    · rintro rfl; rcases (hinc_v e).1 hw with rfl | rfl | rfl <;> exact hns (by simp [spec])
    · rintro rfl; rcases (hinc_u1 e).1 hw with rfl | rfl | rfl <;> exact hns (by simp [spec])
    · rintro rfl; rcases (hinc_v1 e).1 hw with rfl | rfl | rfl <;> exact hns (by simp [spec])
  let eE : Fin (E_ord.card + 2) ≃ {e : Fin G.edgeCount // e ∈ E_ord} ⊕ Fin 2 :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sum])
  let liftV (w : Fin n) (hw : mgRetainedDegree G {e₁, e₃} w = 3) : Fin (n - 4) := eV.symm ⟨w, hw⟩
  let ordPair (e : {e : Fin G.edgeCount // e ∈ E_ord}) : Fin n × Fin n :=
    (Classical.choose (sym2_exists_eq (G.endpoints e.val)),
     Classical.choose (Classical.choose_spec (sym2_exists_eq (G.endpoints e.val))))
  have hordPair : ∀ e : {e : Fin G.edgeCount // e ∈ E_ord},
      G.endpoints e.val = s((ordPair e).1, (ordPair e).2) := by
    intro e
    exact Classical.choose_spec (Classical.choose_spec (sym2_exists_eq (G.endpoints e.val)))
  let H_end : Fin (E_ord.card + 2) → Sym2 (Fin (n - 4)) := fun j =>
    match eE j with
    | Sum.inl e =>
      s(liftV (ordPair e).1 (hord_ret e.val e.property _ (by rw [hordPair e]; simp)),
        liftV (ordPair e).2 (hord_ret e.val e.property _ (by rw [hordPair e]; simp)))
    | Sum.inr k =>
      if k.val = 0 then s(liftV u₂ hu2_ret, liftV v₂ hv2_ret)
      else s(liftV a₁ ha1_ret, liftV a₂ ha2_ret)
  let H : CubicMultigraph (n - 4) := ⟨E_ord.card + 2, H_end⟩
  let H_route : Fin H.edgeCount → MultigraphRoute G := fun j =>
    match eE j with
    | Sum.inl e => mkRoute1 G e.val (ordPair e).1 (ordPair e).2 (hordPair e)
    | Sum.inr k =>
      if k.val = 0 then mkRoute3 G e₂ f e₄ u₂ u v v₂ (by rw [he₂, Sym2.eq_swap]) hf he₄
      else mkRoute3 G ea₁ g ea₂ a₁ u₁ v₁ a₂ (by rw [hea₁, Sym2.eq_swap]) hg hea₂
  have hf_ne_e1 : f ≠ e₁ := hpair_ne hf he₁ (Or.inr hvu1) (Or.inl huu1)
  have hf_ne_e2 : f ≠ e₂ := hpair_ne hf he₂ (Or.inr hvu2) (Or.inl huu2)
  have hf_ne_e3 : f ≠ e₃ := hpair_ne hf he₃ (Or.inl huv) (Or.inl huv1)
  have hf_ne_e4 : f ≠ e₄ := hpair_ne hf he₄ (Or.inl huv) (Or.inl huv2)
  have he2_ne_e1 : e₂ ≠ e₁ := hpair_ne he₂ he₁ (Or.inr hu1u2.symm) (Or.inl huu1)
  have he2_ne_e3 : e₂ ≠ e₃ := hpair_ne he₂ he₃ (Or.inl huv) (Or.inl huv1)
  have he2_ne_e4 : e₂ ≠ e₄ := hpair_ne he₂ he₄ (Or.inl huv) (Or.inl huv2)
  have he4_ne_e1 : e₄ ≠ e₁ := hpair_ne he₄ he₁ (Or.inl huv.symm) (Or.inl hvu1)
  have he4_ne_e3 : e₄ ≠ e₃ := hpair_ne he₄ he₃ (Or.inr hv1v2.symm) (Or.inl hvv1)
  have hg_ne_f : g ≠ f := hpair_ne hg hf (Or.inl huu1.symm) (Or.inl hvu1.symm)
  have hg_ne_e2 : g ≠ e₂ := hpair_ne hg he₂ (Or.inl huu1.symm) (Or.inl hu1u2)
  have hg_ne_e4 : g ≠ e₄ := hpair_ne hg he₄ (Or.inl hvu1.symm) (Or.inl hu1v2)
  have hea1_ne_f : ea₁ ≠ f := hpair_ne hea₁ hf (Or.inl huu1.symm) (Or.inl hvu1.symm)
  have hea2_ne_f : ea₂ ≠ f := hpair_ne hea₂ hf (Or.inl huv1.symm) (Or.inl hvv1.symm)
  have hea1_ne_e2 : ea₁ ≠ e₂ := hpair_ne hea₁ he₂ (Or.inl huu1.symm) (Or.inl hu1u2)
  have hea2_ne_e2 : ea₂ ≠ e₂ := hpair_ne hea₂ he₂ (Or.inl huv1.symm) (Or.inl hu2v1.symm)
  have hea1_ne_e4 : ea₁ ≠ e₄ := hpair_ne hea₁ he₄ (Or.inl hvu1.symm) (Or.inl hu1v2)
  have hea2_ne_e4 : ea₂ ≠ e₄ := hpair_ne hea₂ he₄ (Or.inl hvv1.symm) (Or.inl hv1v2)
  have hea1_ne_e3 : ea₁ ≠ e₃ := hpair_ne hea₁ he₃ (Or.inl hvu1.symm) (Or.inl hu1v1)
  have hea2_ne_e1 : ea₂ ≠ e₁ := hpair_ne hea₂ he₁ (Or.inl huv1.symm) (Or.inl hu1v1.symm)
  have hea1_ne_ea2 : ea₁ ≠ ea₂ := hpair_ne hea₁ hea₂ (Or.inl hu1v1) (Or.inl ha2_ne_u1.symm)
  have hroute_inl : ∀ e, H_route (eE.symm (Sum.inl e)) = mkRoute1 G e.val (ordPair e).1 (ordPair e).2 (hordPair e) :=
    fun e => by simp [H_route]
  have hroute_0 : H_route (eE.symm (Sum.inr ⟨0, by decide⟩)) = mkRoute3 G e₂ f e₄ u₂ u v v₂ (by rw [he₂, Sym2.eq_swap]) hf he₄ := by
    simp [H_route]
  have hroute_1 : H_route (eE.symm (Sum.inr ⟨1, by decide⟩)) = mkRoute3 G ea₁ g ea₂ a₁ u₁ v₁ a₂ (by rw [hea₁, Sym2.eq_swap]) hg hea₂ := by
    simp [H_route]
  let red : DegreeTwoReduction G {e₁, e₃} H := {
    retainedVertex := eV
    route := H_route
    endpointsAgree := fun j => by
      obtain ⟨s, rfl⟩ : ∃ s, j = eE.symm s := ⟨eE j, (eE.symm_apply_apply j).symm⟩
      rcases s with e | k
      · rw [hroute_inl]; dsimp only [H, H_end]; rw [Equiv.apply_symm_apply]; simp [liftV, mkRoute1]
      · fin_cases k <;> dsimp only
        · rw [hroute_0]; dsimp only [H, H_end]; rw [Equiv.apply_symm_apply]; simp [liftV, mkRoute3]
        · rw [hroute_1]; dsimp only [H, H_end]; rw [Equiv.apply_symm_apply]; simp [liftV, mkRoute3]
    internalDegree := fun j => by
      obtain ⟨s, rfl⟩ : ∃ s, j = eE.symm s := ⟨eE j, (eE.symm_apply_apply j).symm⟩
      rcases s with e | k
      · rw [hroute_inl]; intro i hi0 hilast; simp [mkRoute1] at hi0 hilast; omega
      · fin_cases k <;> dsimp only
        · rw [hroute_0]; intro i hi0 hilast
          have hlt := i.isLt
          simp only [mkRoute3] at hlt hi0 hilast ⊢
          have hi : i.val = 1 ∨ i.val = 2 := by omega
          rcases hi with h1 | h2
          · simp [h1]; exact hret2 u (by simp [X])
          · simp [h2]; exact hret2 v (by simp [X])
        · rw [hroute_1]; intro i hi0 hilast
          have hlt := i.isLt
          simp only [mkRoute3] at hlt hi0 hilast ⊢
          have hi : i.val = 1 ∨ i.val = 2 := by omega
          rcases hi with h1 | h2
          · simp [h1]; exact hret2 u₁ (by simp [X])
          · simp [h2]; exact hret2 v₁ (by simp [X])
    usesRetainedEdges := fun j => by
      obtain ⟨s, rfl⟩ : ∃ s, j = eE.symm s := ⟨eE j, (eE.symm_apply_apply j).symm⟩
      rcases s with e | k
      · rw [hroute_inl]; intro i
        have hns := (Finset.mem_filter.1 e.property).2
        simp only [mkRoute1, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun heq => hns (by rw [heq]; simp [spec]), fun heq => hns (by rw [heq]; simp [spec])⟩
      · fin_cases k <;> dsimp only
        · rw [hroute_0]; intro i
          simp only [mkRoute3, Finset.mem_insert, Finset.mem_singleton, not_or]
          fin_cases i <;> simp [he2_ne_e1, he2_ne_e3, hf_ne_e1, hf_ne_e3, he4_ne_e1, he4_ne_e3]
        · rw [hroute_1]; intro i
          simp only [mkRoute3, Finset.mem_insert, Finset.mem_singleton, not_or]
          fin_cases i <;> simp [hea1_ne_e1, hea1_ne_e3, hg_ne_e1, hg_ne_e3, hea2_ne_e1, hea2_ne_e3]
    partition := case2_partition G hf he₂ he₄ hg hea₁ hea₂
      hf_ne_e2 hf_ne_e4 he2_ne_e4 hg_ne_f hg_ne_e2 hg_ne_e4
      hea1_ne_f hea2_ne_f hea1_ne_e2 hea2_ne_e2 hea1_ne_e4 hea2_ne_e4
      hea1_ne_g hea2_ne_g hea1_ne_ea2
      eE ordPair hordPair H_route hroute_inl hroute_0 hroute_1
  }
  have hlift_inj : ∀ {x y : Fin n} {hx : mgRetainedDegree G {e₁, e₃} x = 3}
      {hy : mgRetainedDegree G {e₁, e₃} y = 3}, liftV x hx = liftV y hy → x = y := by
    intro x y hx hy h; exact congrArg Subtype.val (eV.symm.injective h)
  have hno_loop : ∀ j : Fin H.edgeCount, ¬ (H.endpoints j).IsDiag := by
    intro j; dsimp only [H, H_end]
    cases h : eE j with
    | inl e => intro hdiag; exact endpoints_ne_of_simple G hsimp (hordPair e) (hlift_inj hdiag)
    | inr k => fin_cases k <;> intro hdiag; exact hu2v2 (hlift_inj hdiag); exact ha1a2 (hlift_inj hdiag)
  have hno_u2v2 : ¬ mgAdj G u₂ v₂ := case1_no_u2v2 G hn hsimp hcubic he4 hf he₂ he₄
    huv huu1 huu2 huv1 huv2 hvu1 hvu2 hvv1 hvv2 hu1u2 hu1v2 hu2v1 hu2v2 hv1v2
    hf_ne_e2 hf_ne_e4 he2_ne_e4 hnobad
  have hno_a1a2 : ¬ mgAdj G a₁ a₂ := case2_no_a1a2 G hn hsimp hcubic he4 hg hea₁ hea₂
    huu1 huv1 hvu1 hvv1 hu1u2 hu1v1 hu1v2 hu2v1 hv1v2
    hua1 hu1a1 ha1_ne_v ha1_ne_v1 hva2 hv1a2 ha2_ne_u ha2_ne_u1
    ha1a2 hu2a1 hu2a2 hv2a1 hv2a2 hea1_ne_g hea2_ne_g hea1_ne_ea2 hnobad
  have hHsimp : mgSimple H ∅ := by
    refine ⟨fun j _ => hno_loop j, ?_⟩
    intro j₁ _ j₂ _ heq
    have hmap_eq : Sym2.map (fun x => (eV x).val) (H.endpoints j₁) =
        Sym2.map (fun x => (eV x).val) (H.endpoints j₂) := by rw [heq]
    have hpair_val : ∀ j : Fin H.edgeCount,
        Sym2.map (fun x => (eV x).val) (H.endpoints j) =
        match eE j with
        | Sum.inl e => G.endpoints e.val
        | Sum.inr k => if k.val = 0 then s(u₂, v₂) else s(a₁, a₂) := by
      intro j; dsimp only [H, H_end]
      cases h : eE j with
      | inl e => simp [liftV, hordPair e]
      | inr k => fin_cases k <;> simp [liftV]
    rw [hpair_val j₁, hpair_val j₂] at hmap_eq
    apply eE.injective
    cases h1 : eE j₁ with
    | inl e01 =>
      cases h2 : eE j₂ with
      | inl e02 =>
        rw [h1, h2] at hmap_eq
        exact congrArg Sum.inl (Subtype.ext (mgSimple_inj G hsimp hmap_eq))
      | inr k2 =>
        rw [h1, h2] at hmap_eq
        exfalso
        fin_cases k2 <;> simp at hmap_eq
        · exact hno_u2v2 ⟨e01.val, hmap_eq⟩
        · exact hno_a1a2 ⟨e01.val, hmap_eq⟩
    | inr k1 =>
      cases h2 : eE j₂ with
      | inl e02 =>
        rw [h1, h2] at hmap_eq
        exfalso
        fin_cases k1 <;> simp at hmap_eq
        · exact hno_u2v2 ⟨e02.val, hmap_eq.symm⟩
        · exact hno_a1a2 ⟨e02.val, hmap_eq.symm⟩
      | inr k2 =>
        rw [h1, h2] at hmap_eq
        apply congrArg Sum.inr
        fin_cases k1 <;> fin_cases k2 <;> simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte] at hmap_eq ⊢
        · exfalso; rw [Sym2.eq_iff] at hmap_eq
          rcases hmap_eq with ⟨h, _⟩ | ⟨h, _⟩
          · exact hu2a1 h
          · exact hu2a2 h
        · exfalso; rw [Sym2.eq_iff] at hmap_eq
          rcases hmap_eq with ⟨h, _⟩ | ⟨_, h⟩
          · exact hu2a1 h.symm
          · exact hu2a2 h.symm
  have hHcubic : mgCubic H := mgCubic_of_reduction red hno_loop
  have hHconn : mgEdgeConnected H 3 := case2_edgeConnected3 G H hn he4 hHsimp hHcubic
    hf he₁ he₂ he₃ he₄ hg hea₁ hea₂
    huv huu1 huu2 huv1 huv2 hvu1 hvu2 hvv1 hvv2 hu1u2 hu1v1 hu1v2 hu2v1 hv1v2
    hua1 hu1a1 ha1_ne_v ha1_ne_v1 hva2 hv1a2 ha2_ne_u ha2_ne_u1
    hnobad hret2 hu2_ret hv2_ret ha1_ret ha2_ret
    eV eE hord_ret ordPair hordPair
    (fun e => by simp [H, H_end, liftV])
    (by simp [H, H_end, liftV]) (by simp [H, H_end, liftV])
    hea1_ne_f hea2_ne_f hea1_ne_e2 hea2_ne_e2 hea1_ne_e4 hea2_ne_e4
  refine ⟨H, hHcubic, hHsimp, hHconn, red, ?_, ?_⟩
  · have hsub : {j : Fin H.edgeCount | mgShortcut red j} ⊆
        {eE.symm (Sum.inr 0), eE.symm (Sum.inr 1)} := by
      intro j hj
      simp only [Set.mem_setOf_eq, mgShortcut, red, H_route] at hj
      cases h : eE j with
      | inl e => simp [h, mkRoute1] at hj
      | inr k =>
        have hj_eq : j = eE.symm (Sum.inr k) := by rw [← h, Equiv.symm_apply_apply]
        subst hj_eq
        fin_cases k <;> simp
    calc ({j : Fin H.edgeCount | mgShortcut red j}).ncard
        ≤ ({eE.symm (Sum.inr 0), eE.symm (Sum.inr 1)} : Set (Fin H.edgeCount)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 3 := by
          have : ({eE.symm (Sum.inr 0), eE.symm (Sum.inr 1)} : Set (Fin H.edgeCount)) =
              ↑({eE.symm (Sum.inr 0), eE.symm (Sum.inr 1)} : Finset (Fin H.edgeCount)) := by
            ext x; simp
          rw [this, Set.ncard_coe_finset]
          have h1 := Finset.card_insert_le (eE.symm (Sum.inr (0 : Fin 2))) {eE.symm (Sum.inr 1)}
          rw [Finset.card_singleton] at h1; omega
  · refine ⟨eE.symm (Sum.inr ⟨0, by decide⟩), ?_, ?_⟩
    · simp only [mgShortcut, red]; rw [hroute_0]; simp [mkRoute3]
    · refine ⟨⟨1, by simp only [red]; rw [hroute_0]; simp [mkRoute3]⟩, ?_⟩
      simp only [red]
      have hlen0 : (H_route (eE.symm (Sum.inr ⟨0, by decide⟩))).length = 3 := by rw [hroute_0]; rfl
      have hedge_eq : ∀ {r₁ r₂ : MultigraphRoute G} (h : r₁ = r₂) (idx : ℕ)
          (h1 : idx < r₁.length) (h2 : idx < r₂.length), r₁.edge ⟨idx, h1⟩ = r₂.edge ⟨idx, h2⟩ := by
        rintro r _ rfl idx h1 h2; rfl
      exact hedge_eq hroute_0 1 (hlen0.symm ▸ (by decide : 1 < 3)) (by decide : 1 < 3)

private lemma validPairReduction_of_no_bad_cut {n : ℕ} (G : CubicMultigraph n)
    (hn : 8 ≤ n) (hsimp : mgSimple G ∅) (hcubic : mgCubic G) (he4 : mgEssentiallyFourEdgeConnected G)
    {f e₁ e₂ e₃ e₄ : Fin G.edgeCount} {u v u₁ u₂ v₁ v₂ : Fin n}
    (hf : G.endpoints f = s(u, v))
    (he₁ : G.endpoints e₁ = s(u, u₁)) (he₂ : G.endpoints e₂ = s(u, u₂))
    (he₃ : G.endpoints e₃ = s(v, v₁)) (he₄ : G.endpoints e₄ = s(v, v₂))
    (huv : u ≠ v) (huu1 : u ≠ u₁) (huu2 : u ≠ u₂) (huv1 : u ≠ v₁) (huv2 : u ≠ v₂)
    (hvu1 : v ≠ u₁) (hvu2 : v ≠ u₂) (hvv1 : v ≠ v₁) (hvv2 : v ≠ v₂)
    (hu1u2 : u₁ ≠ u₂) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v1 : u₂ ≠ v₁) (hu2v2 : u₂ ≠ v₂) (hv1v2 : v₁ ≠ v₂)
    (hinc_u : ∀ e, u ∈ G.endpoints e ↔ e = f ∨ e = e₁ ∨ e = e₂)
    (hinc_v : ∀ e, v ∈ G.endpoints e ↔ e = f ∨ e = e₃ ∨ e = e₄)
    (hnobad : ¬ HasBadCut G u v u₂ v₂ u₁ v₁) :
    mgValidPairReduction G f {e₁, e₃} := by
  by_cases hadj : mgAdj G u₁ v₁
  · exact validPairReduction_of_adj_u1_v1 G hn hsimp hcubic he4 hf he₁ he₂ he₃ he₄
      huv huu1 huu2 huv1 huv2 hvu1 hvu2 hvv1 hvv2 hu1u2 hu1v1 hu1v2 hu2v1 hu2v2 hv1v2
      hinc_u hinc_v hadj hnobad
  · exact validPairReduction_of_not_adj_u1_v1 G hn hsimp hcubic he4 hf he₁ he₂ he₃ he₄
      huv huu1 huu2 huv1 huv2 hvu1 hvu2 hvv1 hvv2 hu1u2 hu1v1 hu1v2 hu2v1 hu2v2 hv1v2
      hinc_u hinc_v hadj hnobad

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n G hn hsimp hcubic he4 f
  rcases sym2_exists_eq (G.endpoints f) with ⟨u, v, hf⟩
  have huv : u ≠ v := endpoints_ne_of_simple G hsimp hf
  rcases cubic_other_two_edges G hsimp hcubic hf with
    ⟨e₁, e₂, u₁, u₂, he₁, he₂, hf1, hf2, he12, _, huu1, huu2, hvu1, hvu2, hu1u2, hinc_u⟩
  rcases cubic_other_two_edges G hsimp hcubic (show G.endpoints f = s(v, u) by rw [hf, Sym2.eq_swap]) with
    ⟨e₃, e₄, v₁, v₂, he₃, he₄, hf3, hf4, he34, _, hvv1, hvv2, huv1_s, huv2_s, hv1v2, hinc_v⟩
  have huv1 : u ≠ v₁ := huv1_s
  have huv2 : u ≠ v₂ := huv2_s
  have hnotri : ∀ {a b c : Fin n}, mgAdj G a b → mgAdj G b c → mgAdj G c a → False :=
    fun hab hbc hca => no_triangle G hsimp hcubic he4 hn hab hbc hca
  have hu1v1 : u₁ ≠ v₁ := by rintro rfl; exact hnotri ⟨f, hf⟩ ⟨e₃, he₃⟩ ⟨e₁, by rw [he₁, Sym2.eq_swap]⟩
  have hu1v2 : u₁ ≠ v₂ := by rintro rfl; exact hnotri ⟨f, hf⟩ ⟨e₄, he₄⟩ ⟨e₁, by rw [he₁, Sym2.eq_swap]⟩
  have hu2v1 : u₂ ≠ v₁ := by rintro rfl; exact hnotri ⟨f, hf⟩ ⟨e₃, he₃⟩ ⟨e₂, by rw [he₂, Sym2.eq_swap]⟩
  have hu2v2 : u₂ ≠ v₂ := by rintro rfl; exact hnotri ⟨f, hf⟩ ⟨e₄, he₄⟩ ⟨e₂, by rw [he₂, Sym2.eq_swap]⟩
  have hpair_ne : ∀ {x₁ y₁ x₂ y₂ : Fin n} {p q : Fin G.edgeCount},
      G.endpoints p = s(x₁, y₁) → G.endpoints q = s(x₂, y₂) →
      (x₁ ≠ x₂ ∨ y₁ ≠ y₂) → (x₁ ≠ y₂ ∨ y₁ ≠ x₂) → p ≠ q := by
    intro _ _ _ _ p q hp hq h1 h2 heq
    subst heq; rw [hp] at hq; rw [Sym2.eq_iff] at hq
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h1 with h | h <;> exact h rfl
    · rcases h2 with h | h <;> exact h rfl
  have he13 : e₁ ≠ e₃ := hpair_ne he₁ he₃ (Or.inl huv) (Or.inl huv1)
  have he14 : e₁ ≠ e₄ := hpair_ne he₁ he₄ (Or.inl huv) (Or.inl huv2)
  have he23 : e₂ ≠ e₃ := hpair_ne he₂ he₃ (Or.inl huv) (Or.inl huv1)
  have he24 : e₂ ≠ e₄ := hpair_ne he₂ he₄ (Or.inl huv) (Or.inl huv2)
  have hfour : (({e₁, e₂, e₃, e₄} : Finset (Fin G.edgeCount)) : Set (Fin G.edgeCount)) = itsFourAdjacentEdges G f := by
    ext e
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, itsFourAdjacentEdges, Set.mem_setOf_eq, mgSharesEndpoint]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨hf1.symm, u, by rw [he₁]; simp, by rw [hf]; simp⟩
      · exact ⟨hf2.symm, u, by rw [he₂]; simp, by rw [hf]; simp⟩
      · exact ⟨hf3.symm, v, by rw [he₃]; simp, by rw [hf]; simp⟩
      · exact ⟨hf4.symm, v, by rw [he₄]; simp, by rw [hf]; simp⟩
    · rintro ⟨hne, w, hwe, hwf⟩
      rw [hf, Sym2.mem_iff] at hwf
      rcases hwf with rfl | rfl
      · rcases (hinc_u e).1 hwe with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rcases (hinc_v e).1 hwe with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
  have hnot_P1_Q1 : ¬ (HasBadCut G u v u₂ v₂ u₁ v₁ ∧ HasBadCut G u v u₂ v₁ u₁ v₂) := fun ⟨h1, h2⟩ =>
    not_both_bad_cuts_core G hsimp hcubic he4 hn huv huu1 huu2 huv1 huv2 hvu1 hvu2 hvv1 hvv2 hu1u2 hu1v1 hu1v2 hu2v1 hu2v2 hv1v2
      ⟨f, hf⟩ ⟨e₁, he₁⟩ ⟨e₃, he₃⟩ ⟨e₄, he₄⟩ h1 h2
  have hnot_P2_Q2 : ¬ (HasBadCut G u v u₁ v₁ u₂ v₂ ∧ HasBadCut G u v u₁ v₂ u₂ v₁) := fun ⟨h1, h2⟩ =>
    not_both_bad_cuts_core G hsimp hcubic he4 hn huv huu2 huu1 huv2 huv1 hvu2 hvu1 hvv2 hvv1 hu1u2.symm hu2v2 hu2v1 hu1v2 hu1v1 hv1v2.symm
      ⟨f, hf⟩ ⟨e₂, he₂⟩ ⟨e₄, he₄⟩ ⟨e₃, he₃⟩ h1 h2
  have hbad_swap_uv : ∀ {a b c d : Fin n}, HasBadCut G u v a b c d → HasBadCut G v u b a d c := by
    intro a b c d ⟨S, h1, h2, h3, hu, hv, ha, hb, hc, hd⟩
    exact ⟨S, h1, h2, h3, hv, hu, hb, ha, hd, hc⟩
  have hnot_P1_Q2 : ¬ (HasBadCut G u v u₂ v₂ u₁ v₁ ∧ HasBadCut G u v u₁ v₂ u₂ v₁) := fun ⟨h1, h2⟩ =>
    not_both_bad_cuts_core G hsimp hcubic he4 hn huv.symm hvv1 hvv2 hvu1 hvu2 huv1 huv2 huu1 huu2 hv1v2 hu1v1.symm hu2v1.symm hu1v2.symm hu2v2.symm hu1u2
      ⟨f, by rw [hf, Sym2.eq_swap]⟩ ⟨e₃, he₃⟩ ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ (hbad_swap_uv h1) (hbad_swap_uv h2)
  have hnot_P2_Q1 : ¬ (HasBadCut G u v u₁ v₁ u₂ v₂ ∧ HasBadCut G u v u₂ v₁ u₁ v₂) := fun ⟨h1, h2⟩ =>
    not_both_bad_cuts_core G hsimp hcubic he4 hn huv.symm hvv2 hvv1 hvu2 hvu1 huv2 huv1 huu2 huu1 hv1v2.symm hu2v2.symm hu1v2.symm hu2v1.symm hu1v1.symm hu1u2.symm
      ⟨f, by rw [hf, Sym2.eq_swap]⟩ ⟨e₄, he₄⟩ ⟨e₂, he₂⟩ ⟨e₁, he₁⟩ (hbad_swap_uv h1) (hbad_swap_uv h2)
  by_cases hA : ¬ HasBadCut G u v u₂ v₂ u₁ v₁ ∧ ¬ HasBadCut G u v u₁ v₁ u₂ v₂
  · refine ⟨{e₁, e₃}, {e₂, e₄}, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact he12 h
      · exact he14 h
      · exact he23 h.symm
      · exact he34 h
    · rw [← hfour]; ext x; simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp, fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
    · exact validPairReduction_of_no_bad_cut G hn hsimp hcubic he4 hf he₁ he₂ he₃ he₄
        huv huu1 huu2 huv1 huv2 hvu1 hvu2 hvv1 hvv2 hu1u2 hu1v1 hu1v2 hu2v1 hu2v2 hv1v2
        hinc_u hinc_v hA.1
    · exact validPairReduction_of_no_bad_cut G hn hsimp hcubic he4 hf he₂ he₁ he₄ he₃
        huv huu2 huu1 huv2 huv1 hvu2 hvu1 hvv2 hvv1 hu1u2.symm hu2v2 hu2v1 hu1v2 hu1v1 hv1v2.symm
        (fun e => by rw [hinc_u e]; exact ⟨fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h), fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩) (fun e => by rw [hinc_v e]; exact ⟨fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h), fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩) hA.2
  · have hB : ¬ HasBadCut G u v u₂ v₁ u₁ v₂ ∧ ¬ HasBadCut G u v u₁ v₂ u₂ v₁ := by
      by_cases hP1 : HasBadCut G u v u₂ v₂ u₁ v₁
      · exact ⟨fun h => hnot_P1_Q1 ⟨hP1, h⟩, fun h => hnot_P1_Q2 ⟨hP1, h⟩⟩
      · have hP2 : HasBadCut G u v u₁ v₁ u₂ v₂ := by
          by_contra h; exact hA ⟨hP1, h⟩
        exact ⟨fun h => hnot_P2_Q1 ⟨hP2, h⟩, fun h => hnot_P2_Q2 ⟨hP2, h⟩⟩
    refine ⟨{e₁, e₄}, {e₂, e₃}, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact he12 h
      · exact he13 h
      · exact he24 h.symm
      · exact he34 h.symm
    · rw [← hfour]; ext x; simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp, fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
    · exact validPairReduction_of_no_bad_cut G hn hsimp hcubic he4 hf he₁ he₂ he₄ he₃
        huv huu1 huu2 huv2 huv1 hvu1 hvu2 hvv2 hvv1 hu1u2 hu1v2 hu1v1 hu2v2 hu2v1 hv1v2.symm
        hinc_u (fun e => by rw [hinc_v e]; exact ⟨fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h), fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩) hB.1
    · exact validPairReduction_of_no_bad_cut G hn hsimp hcubic he4 hf he₂ he₁ he₃ he₄
        huv huu2 huu1 huv1 huv2 hvu2 hvu1 hvv1 hvv2 hu1u2.symm hu2v1 hu2v2 hu1v1 hu1v2 hv1v2
        (fun e => by rw [hinc_u e]; exact ⟨fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h), fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩) hinc_v hB.2
