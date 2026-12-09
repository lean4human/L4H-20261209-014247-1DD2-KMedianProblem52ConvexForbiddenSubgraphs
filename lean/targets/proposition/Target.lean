import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Maps

/-- On a connected graph, this is membership in the ambient shortest-path interval. -/
def KMedian52.InInterval {V : Type*} (G : SimpleGraph V) (x y z : V) : Prop :=
  G.dist x z + G.dist z y = G.dist x y

/-- A medico has a unique median with every pair of vertices. -/
def KMedian52.Medico {V : Type*} (G : SimpleGraph V) (μ : V) : Prop :=
  ∀ x y, ∃! z, InInterval G μ x z ∧ InInterval G μ y z ∧ InInterval G x y z

/-- The 3-cube on binary triples. -/
def KMedian52.cube : SimpleGraph (Fin 3 → Bool) where
  Adj x y := ∃! i : Fin 3, x i ≠ y i
  symm := ⟨by
    rintro x y ⟨i, hi, unique⟩
    exact ⟨i, hi.symm, fun j hj => unique j hj.symm⟩⟩
  loopless := ⟨by
    intro x h
    obtain ⟨i, hi, _⟩ := h
    exact hi rfl⟩

/-- An induced copy whose image is closed under all ambient shortest-path intervals. -/
def KMedian52.HasConvexCopy {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ f : H ↪g G,
    ∀ x y z, InInterval G (f x) (f y) z → z ∈ Set.range f

/-- Yan, Xie, Huang and Xu, Problem 5.2. The deleted cube vertex is `111`. -/
def wishpool_target_prop : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
    0 < k → G.Connected →
    Nonempty (Fin k ↪ {μ : Fin n // KMedian52.Medico G μ}) →
    (¬ ∀ μ, KMedian52.Medico G μ) →
    (¬ Nonempty (completeBipartiteGraph (Fin 2) (Fin 4) ↪g G)) →
    KMedian52.HasConvexCopy (KMedian52.cube.induce {x | x ≠ fun _ => true}) G ∨
    KMedian52.HasConvexCopy (completeBipartiteGraph (Fin 2) (Fin 3)) G
