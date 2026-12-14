import Mathlib

open SimpleGraph

structure CubicMultigraph (n : ℕ) where
  edgeCount : ℕ
  endpoints : Fin edgeCount → Sym2 (Fin n)

def mgSimple {n : ℕ} (G : CubicMultigraph n)
    (deleted : Finset (Fin G.edgeCount)) : Prop :=
  (∀ e ∉ deleted, ¬ (G.endpoints e).IsDiag) ∧
    Set.InjOn G.endpoints {e | e ∉ deleted}

def mgDegree {n : ℕ} (G : CubicMultigraph n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun e => v ∈ G.endpoints e)).card

def mgCubic {n : ℕ} (G : CubicMultigraph n) : Prop :=
  ∀ v, mgDegree G v = 3

def mgRetainedGraph {n : ℕ} (G : CubicMultigraph n)
    (deleted : Finset (Fin G.edgeCount)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (G.endpoints '' {e | e ∉ deleted})

def mgEdgeConnected {n : ℕ} (G : CubicMultigraph n) (k : ℕ) : Prop :=
  ∀ deleted : Finset (Fin G.edgeCount), deleted.card < k →
    (mgRetainedGraph G deleted).Connected

def mgCrosses {n : ℕ} (G : CubicMultigraph n) (S : Finset (Fin n))
    (e : Fin G.edgeCount) : Prop :=
  ∃ u v : Fin n, G.endpoints e = s(u, v) ∧ u ∈ S ∧ v ∉ S

noncomputable def mgCut {n : ℕ} (G : CubicMultigraph n)
    (S : Finset (Fin n)) : Finset (Fin G.edgeCount) := by
  classical
  exact Finset.univ.filter (mgCrosses G S)

def mgEssentiallyFourEdgeConnected {n : ℕ} (G : CubicMultigraph n) : Prop :=
  mgEdgeConnected G 3 ∧
    ∀ S : Finset (Fin n), 2 ≤ S.card → S.card + 2 ≤ n → 4 ≤ (mgCut G S).card

def mgSharesEndpoint {n : ℕ} (G : CubicMultigraph n)
    (e f : Fin G.edgeCount) : Prop :=
  ∃ v : Fin n, v ∈ G.endpoints e ∧ v ∈ G.endpoints f

def itsFourAdjacentEdges {n : ℕ} (G : CubicMultigraph n)
    (f : Fin G.edgeCount) : Set (Fin G.edgeCount) :=
  {e | e ≠ f ∧ mgSharesEndpoint G e f}

def mgMatching {n : ℕ} (G : CubicMultigraph n)
    (M : Finset (Fin G.edgeCount)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, ∀ v : Fin n, v ∈ G.endpoints e → v ∈ G.endpoints f → e = f

def mgRetainedDegree {n : ℕ} (G : CubicMultigraph n)
    (deleted : Finset (Fin G.edgeCount)) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun e => e ∉ deleted ∧ v ∈ G.endpoints e).card

structure MultigraphRoute {n : ℕ} (G : CubicMultigraph n) where
  length : ℕ
  positive : 0 < length
  vertex : Fin (length + 1) → Fin n
  edge : Fin length → Fin G.edgeCount
  follows : ∀ i, G.endpoints (edge i) = s(vertex i.castSucc, vertex i.succ)

structure DegreeTwoReduction {n m : ℕ} (G : CubicMultigraph n)
    (D : Finset (Fin G.edgeCount)) (H : CubicMultigraph m) where
  retainedVertex : Fin m ≃ {v : Fin n // mgRetainedDegree G D v = 3}
  route : Fin H.edgeCount → MultigraphRoute G
  endpointsAgree : ∀ e,
    Sym2.map (fun v => (retainedVertex v).val) (H.endpoints e) =
      s((route e).vertex 0, (route e).vertex (Fin.last (route e).length))
  internalDegree : ∀ (e : Fin H.edgeCount) (i : Fin ((route e).length + 1)),
    i.val ≠ 0 → i.val ≠ (route e).length → mgRetainedDegree G D ((route e).vertex i) = 2
  usesRetainedEdges : ∀ e i, (route e).edge i ∉ D
  partition : ∀ e ∉ D, ∃! position : Σ j : Fin H.edgeCount, Fin (route j).length,
    (route position.1).edge position.2 = e

def mgShortcut {n m : ℕ} {G : CubicMultigraph n}
    {D : Finset (Fin G.edgeCount)} {H : CubicMultigraph m}
    (reduction : DegreeTwoReduction G D H) (e : Fin H.edgeCount) : Prop :=
  2 ≤ (reduction.route e).length

def mgRouteContains {n m : ℕ} {G : CubicMultigraph n}
    {D : Finset (Fin G.edgeCount)} {H : CubicMultigraph m}
    (reduction : DegreeTwoReduction G D H) (e : Fin H.edgeCount) (f : Fin G.edgeCount) : Prop :=
  ∃ i : Fin (reduction.route e).length, (reduction.route e).edge i = f

def mgValidPairReduction {n : ℕ} (G : CubicMultigraph n)
    (f : Fin G.edgeCount) (D : Finset (Fin G.edgeCount)) : Prop :=
  D.card = 2 ∧ mgMatching G D ∧
    ∃ H : CubicMultigraph (n - 4), mgCubic H ∧ mgSimple H ∅ ∧ mgEdgeConnected H 3 ∧
      ∃ reduction : DegreeTwoReduction G D H,
        ({e | mgShortcut reduction e} : Set (Fin H.edgeCount)).ncard ≤ 3 ∧
          ∃ e, mgShortcut reduction e ∧ mgRouteContains reduction e f

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : CubicMultigraph n), 8 ≤ n → mgSimple G ∅ → mgCubic G →
    mgEssentiallyFourEdgeConnected G → ∀ f : Fin G.edgeCount,
      ∃ D₁ D₂ : Finset (Fin G.edgeCount), Disjoint D₁ D₂ ∧
        ((D₁ ∪ D₂ : Finset (Fin G.edgeCount)) : Set (Fin G.edgeCount)) = itsFourAdjacentEdges G f ∧
        mgValidPairReduction G f D₁ ∧ mgValidPairReduction G f D₂
