-- trureturing-ref: e3ab2b21f893a8dff34fe87216b6b47138e7d229
import Mathlib
import Target
import D5.S3.Combinatorics.Graph.Distances.MedicoPartialCube

open SimpleGraph KMedian52

variable {V : Type*} {G : SimpleGraph V} {μ : V}

private theorem depth_step (hconn : G.Connected) (hμ : Medico G μ)
    {x y : V} (hxy : G.Adj x y) :
    G.dist μ x + 1 = G.dist μ y ∨ G.dist μ y + 1 = G.dist μ x := by
  have hdist : G.dist x y = 1 := dist_eq_one_iff_adj.mpr hxy
  obtain ⟨m, hm, _⟩ := hμ x y
  have hinterval := hm.2.2
  change G.dist x m + G.dist m y = G.dist x y at hinterval
  have hzero : G.dist x m = 0 ∨ G.dist m y = 0 := by omega
  rcases hzero with hx | hy
  · have h := hconn.dist_eq_zero_iff.mp hx
    subst m
    exact Or.inl (by simpa only [InInterval, hdist] using hm.2.1)
  · have h := hconn.dist_eq_zero_iff.mp hy
    subst m
    have hyx : G.dist y x = 1 := by rwa [dist_comm]
    exact Or.inr (by simpa only [InInterval, hyx] using hm.1)

private theorem unique_closer_neighbor (hμ : Medico G μ) {x y u v : V}
    (hxy : G.dist x y = 2) (hux : G.Adj u x) (huy : G.Adj u y)
    (hvx : G.Adj v x) (hvy : G.Adj v y)
    (huxDepth : G.dist μ u + 1 = G.dist μ x) (huyDepth : G.dist μ u + 1 = G.dist μ y)
    (hvxDepth : G.dist μ v + 1 = G.dist μ x) (hvyDepth : G.dist μ v + 1 = G.dist μ y) : u = v := by
  obtain ⟨m, _, huniq⟩ := hμ x y
  have hu : InInterval G μ x u ∧ InInterval G μ y u ∧ InInterval G x y u :=
    ⟨by simpa only [InInterval, dist_eq_one_iff_adj.mpr hux] using huxDepth,
      by simpa only [InInterval, dist_eq_one_iff_adj.mpr huy] using huyDepth,
      by rw [InInterval, dist_eq_one_iff_adj.mpr hux.symm, dist_eq_one_iff_adj.mpr huy, hxy]⟩
  have hv : InInterval G μ x v ∧ InInterval G μ y v ∧ InInterval G x y v :=
    ⟨by simpa only [InInterval, dist_eq_one_iff_adj.mpr hvx] using hvxDepth,
      by simpa only [InInterval, dist_eq_one_iff_adj.mpr hvy] using hvyDepth,
      by rw [InInterval, dist_eq_one_iff_adj.mpr hvx.symm, dist_eq_one_iff_adj.mpr hvy, hxy]⟩
  exact (huniq u hu).trans (huniq v hv).symm

private theorem not_adj_of_shared_neighbor (hconn : G.Connected) (hμ : Medico G μ)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) : ¬ G.Adj b c := by
  intro hbc
  have hp := depth_step hconn hμ hab
  have hq := depth_step hconn hμ hac
  have hr := depth_step hconn hμ hbc
  omega

private theorem dist_two_of_shared_neighbor (hconn : G.Connected) (hμ : Medico G μ)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hne : b ≠ c) : G.dist b c = 2 := by
  have hba : G.dist b a = 1 := dist_eq_one_iff_adj.mpr hab.symm
  have hca : G.dist a c = 1 := dist_eq_one_iff_adj.mpr hac
  have hle := hconn.dist_triangle (u := b) (v := a) (w := c)
  have hpos : G.dist b c ≠ 0 := fun eq => hne (hconn.dist_eq_zero_iff.mp eq)
  have hnot : G.dist b c ≠ 1 := fun eq =>
    not_adj_of_shared_neighbor hconn hμ hab hac (dist_eq_one_iff_adj.mp eq)
  omega

private theorem two_side_depth {u v : V} (hconn : G.Connected) (hμ : Medico G μ)
    (B : Fin 3 ↪ V) (huv : u ≠ v)
    (hu : ∀ j, G.Adj u (B j)) (hv : ∀ j, G.Adj v (B j)) :
    G.dist μ u ≠ G.dist μ v := by
  intro heq
  have hdist := dist_two_of_shared_neighbor hconn hμ (hu 0).symm (hv 0).symm huv
  have depth (j : Fin 3) := depth_step hconn hμ (hu j)
  have high_pair {a b : Fin 3} (hne : a ≠ b)
      (ha : G.dist μ u + 1 = G.dist μ (B a))
      (hb : G.dist μ u + 1 = G.dist μ (B b)) : False := by
    exact huv (unique_closer_neighbor hμ
      (dist_two_of_shared_neighbor hconn hμ (hu a) (hu b) (B.injective.ne hne))
      (hu a) (hu b) (hv a) (hv b) ha hb (by omega) (by omega))
  have low_pair {a b : Fin 3} (hne : a ≠ b)
      (ha : G.dist μ (B a) + 1 = G.dist μ u)
      (hb : G.dist μ (B b) + 1 = G.dist μ u) : False := by
    exact hne (B.injective (unique_closer_neighbor hμ hdist
      (hu a).symm (hv a).symm (hu b).symm (hv b).symm ha (by omega) hb (by omega)))
  rcases depth 0 with h0 | h0
  · rcases depth 1 with h1 | h1
    · exact high_pair (by decide : (0 : Fin 3) ≠ 1) h0 h1
    · rcases depth 2 with h2 | h2
      · exact high_pair (by decide : (0 : Fin 3) ≠ 2) h0 h2
      · exact low_pair (by decide : (1 : Fin 3) ≠ 2) h1 h2
  · rcases depth 1 with h1 | h1
    · rcases depth 2 with h2 | h2
      · exact high_pair (by decide : (1 : Fin 3) ≠ 2) h1 h2
      · exact low_pair (by decide : (0 : Fin 3) ≠ 2) h0 h2
    · exact low_pair (by decide : (0 : Fin 3) ≠ 1) h0 h1

private theorem common_neighbors_eq_ends (hconn : G.Connected) (hμ : Medico G μ)
    {u v a b z : V} (hab : a ≠ b)
    (hua : G.Adj u a) (hub : G.Adj u b) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hza : G.Adj z a) (hzb : G.Adj z b) (huv : G.dist μ u < G.dist μ v) :
    z = u ∨ z = v := by
  have haU := depth_step hconn hμ hua
  have hbU := depth_step hconn hμ hub
  have haV := depth_step hconn hμ hva
  have hbV := depth_step hconn hμ hvb
  have haLow : G.dist μ u + 1 = G.dist μ a := by omega
  have hbLow : G.dist μ u + 1 = G.dist μ b := by omega
  have haHigh : G.dist μ a + 1 = G.dist μ v := by omega
  have hbHigh : G.dist μ b + 1 = G.dist μ v := by omega
  rcases depth_step hconn hμ hza with hz | hz
  · exact Or.inl (unique_closer_neighbor hμ
      (dist_two_of_shared_neighbor hconn hμ hua hub hab) hza hzb hua hub
      hz (by omega) haLow hbLow)
  · by_cases hne : z = v
    · exact Or.inr hne
    · have hdist := dist_two_of_shared_neighbor hconn hμ hza.symm hva.symm hne
      exact (hab (unique_closer_neighbor hμ hdist hza.symm hva.symm hzb.symm hvb.symm
        hz haHigh (by omega) hbHigh)).elim

private theorem four_common_neighbors (hconn : G.Connected) (hμ : Medico G μ)
    (A : Fin 2 ↪ V) (B : Fin 4 ↪ V) (hadj : ∀ i j, G.Adj (A i) (B j)) :
    Nonempty (completeBipartiteGraph (Fin 2) (Fin 4) ↪g G) := by
  let f : Fin 2 ⊕ Fin 4 → V := Sum.elim A B
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (A.injective hab)
      | inr b => exact ((hadj a b).ne hab).elim
    | inr a =>
      cases b with
      | inl b => exact ((hadj b a).ne' hab).elim
      | inr b => exact congrArg Sum.inr (B.injective hab)
  · intro a b
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        exact iff_of_false (not_adj_of_shared_neighbor hconn hμ (hadj a 0).symm (hadj b 0).symm)
          (by simp [completeBipartiteGraph_adj])
      | inr b => exact iff_of_true (hadj a b) (by simp [completeBipartiteGraph_adj])
    | inr a =>
      cases b with
      | inl b => exact iff_of_true (hadj b a).symm (by simp [completeBipartiteGraph_adj])
      | inr b =>
        exact iff_of_false (not_adj_of_shared_neighbor hconn hμ (hadj 0 a) (hadj 0 b))
          (by simp [completeBipartiteGraph_adj])

private theorem no_extra_neighbor (hconn : G.Connected) (hμ : Medico G μ)
    (hno : ¬ Nonempty (completeBipartiteGraph (Fin 2) (Fin 4) ↪g G))
    (A : Fin 2 ↪ V) (B : Fin 3 ↪ V) (hadj : ∀ i j, G.Adj (A i) (B j))
    {z : V} (hz : ∀ i, G.Adj (A i) z) : z ∈ Set.range B := by
  classical
  by_contra hn
  let f : Fin 4 → V := Fin.lastCases z B
  have hf : Function.Injective f := by
    intro x y
    refine Fin.lastCases (motive := fun x => f x = f y → x = y) ?_ (fun x => ?_) x
    · refine Fin.lastCases (motive := fun y => f (Fin.last 3) = f y → Fin.last 3 = y)
        ?_ (fun y => ?_) y
      · intro _
        rfl
      · intro h
        simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact (hn ⟨y, h.symm⟩).elim
    · refine Fin.lastCases (motive := fun y => f x.castSucc = f y → x.castSucc = y)
        ?_ (fun y => ?_) y
      · intro h
        simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact (hn ⟨x, h⟩).elim
      · intro h
        simp only [f, Fin.lastCases_castSucc] at h
        exact congrArg Fin.castSucc (B.injective h)
  apply hno (four_common_neighbors hconn hμ A ⟨f, hf⟩ ?_)
  intro i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simpa only [Function.Embedding.coeFn_mk, f, Fin.lastCases_last] using hz i
  · simpa only [Function.Embedding.coeFn_mk, f, Fin.lastCases_castSucc] using hadj i j

private theorem convex_of_induced_K23 (hconn : G.Connected) (hμ : Medico G μ)
    (hno : ¬ Nonempty (completeBipartiteGraph (Fin 2) (Fin 4) ↪g G))
    (f : completeBipartiteGraph (Fin 2) (Fin 3) ↪g G) :
    HasConvexCopy (completeBipartiteGraph (Fin 2) (Fin 3)) G := by
  let A : Fin 2 ↪ V := ⟨fun i => f (Sum.inl i), fun _ _ h => Sum.inl.inj (f.injective h)⟩
  let B : Fin 3 ↪ V := ⟨fun i => f (Sum.inr i), fun _ _ h => Sum.inr.inj (f.injective h)⟩
  have hadj (i j) : G.Adj (A i) (B j) :=
    f.map_rel_iff.mpr (by simp [completeBipartiteGraph_adj])
  have hleft : A 0 ≠ A 1 := A.injective.ne (by decide)
  have hlevel := two_side_depth hconn hμ B hleft (hadj 0) (hadj 1)
  have hdiameter (x y : Fin 2 ⊕ Fin 3) : G.dist (f x) (f y) ≤ 2 := by
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        change G.dist (A i) (A j) ≤ 2
        have h := hconn.dist_triangle (u := A i) (v := B 0) (w := A j)
        rw [dist_eq_one_iff_adj.mpr (hadj i 0), dist_eq_one_iff_adj.mpr (hadj j 0).symm] at h
        exact h
      | inr j =>
        change G.dist (A i) (B j) ≤ 2
        rw [dist_eq_one_iff_adj.mpr (hadj i j)]
        decide
    | inr i =>
      cases y with
      | inl j =>
        change G.dist (B i) (A j) ≤ 2
        rw [dist_eq_one_iff_adj.mpr (hadj j i).symm]
        decide
      | inr j =>
        change G.dist (B i) (B j) ≤ 2
        have h := hconn.dist_triangle (u := B i) (v := A 0) (w := B j)
        rw [dist_eq_one_iff_adj.mpr (hadj 0 i).symm, dist_eq_one_iff_adj.mpr (hadj 0 j)] at h
        exact h
  refine ⟨f, ?_⟩
  intro x y z hz
  by_cases hx : f x = z
  · exact ⟨x, hx⟩
  by_cases hy : f y = z
  · exact ⟨y, hy⟩
  have hdistX : G.dist (f x) z ≠ 0 := fun h => hx (hconn.dist_eq_zero_iff.mp h)
  have hdistY : G.dist z (f y) ≠ 0 := fun h => hy (hconn.dist_eq_zero_iff.mp h).symm
  have hdist := hdiameter x y
  change G.dist (f x) z + G.dist z (f y) = G.dist (f x) (f y) at hz
  have hzx : G.Adj z (f x) := (dist_eq_one_iff_adj.mp (by omega : G.dist (f x) z = 1)).symm
  have hzy : G.Adj z (f y) := dist_eq_one_iff_adj.mp (by omega)
  have hne : f x ≠ f y := by
    intro eq
    rw [eq, dist_self] at hz
    omega
  have hn := not_adj_of_shared_neighbor hconn hμ hzx hzy
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      have hij : i ≠ j := fun eq => hne (congrArg (fun i => f (Sum.inl i)) eq)
      have hzall (a : Fin 2) : G.Adj (A a) z := by
        fin_cases i <;> fin_cases j <;> fin_cases a
        all_goals first | exact (hij rfl).elim | exact hzx.symm | exact hzy.symm
      obtain ⟨b, hb⟩ := no_extra_neighbor hconn hμ hno A B hadj hzall
      exact ⟨Sum.inr b, hb⟩
    | inr j => exact (hn (hadj i j)).elim
  | inr i =>
    cases y with
    | inl j => exact (hn (hadj j i).symm).elim
    | inr j =>
      by_cases hlt : G.dist μ (A 0) < G.dist μ (A 1)
      · rcases common_neighbors_eq_ends hconn hμ hne (hadj 0 i) (hadj 0 j)
          (hadj 1 i) (hadj 1 j) hzx hzy hlt with heq | heq
        · exact ⟨Sum.inl 0, heq.symm⟩
        · exact ⟨Sum.inl 1, heq.symm⟩
      · have hgt : G.dist μ (A 1) < G.dist μ (A 0) := by omega
        rcases common_neighbors_eq_ends hconn hμ hne (hadj 1 i) (hadj 1 j)
          (hadj 0 i) (hadj 0 j) hzx hzy hgt with heq | heq
        · exact ⟨Sum.inl 1, heq.symm⟩
        · exact ⟨Sum.inl 0, heq.symm⟩

open Finset
open scoped symmDiff

variable {α : Type*} [finiteAlpha : Fintype α] [DecidableEq α]

private theorem symmDiff_card_interval (A B Z : Finset α) :
    (A ∆ Z).card + (Z ∆ B).card = (A ∆ B).card ↔ A ∩ B ⊆ Z ∧ Z ⊆ A ∪ B := by
  classical
  let wrong (x : α) := (x ∈ A ↔ x ∈ B) ∧ (x ∈ A ↔ x ∉ Z)
  let bad := Finset.univ.filter wrong
  have hfilter (D : Finset α) : Finset.univ.filter (fun x => x ∈ D) = D := by
    ext x
    simp
  have hcount : (A ∆ Z).card + (Z ∆ B).card = (A ∆ B).card + bad.card * 2 := by
    calc
      _ = ∑ x : α, ((if x ∈ A ∆ Z then 1 else 0) + (if x ∈ Z ∆ B then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter, hfilter, hfilter]
      _ = ∑ x : α, ((if x ∈ A ∆ B then 1 else 0) + if wrong x then 2 else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> by_cases hz : x ∈ Z <;>
          simp [ha, hb, hz, wrong, Finset.mem_symmDiff]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.card_filter, hfilter]
        congr 1
        have he (x : α) : (if wrong x then (2 : ℕ) else 0) = (if wrong x then 1 else 0) * 2 := by
          by_cases h : wrong x <;> simp [h]
        calc
          (∑ x : α, if wrong x then 2 else 0) =
              ∑ x : α, (if wrong x then 1 else 0) * 2 := Finset.sum_congr rfl fun x _ => he x
          _ = bad.card * 2 := by rw [← Finset.sum_mul, ← Finset.card_filter]
  constructor
  · intro hv
    have hz : bad.card = 0 := by omega
    have he : ∀ x, ¬ wrong x := fun x hx => by
      have hm : x ∈ bad := mem_filter.mpr ⟨mem_univ _, hx⟩
      simp [Finset.card_eq_zero.mp hz] at hm
    constructor
    · intro x hx
      obtain ⟨ha, hb⟩ := mem_inter.mp hx
      by_contra hZ
      exact he x (by simp [wrong, ha, hb, hZ])
    · intro x hx
      by_contra hAB
      have ha : x ∉ A := fun h => hAB (mem_union.mpr (Or.inl h))
      have hb : x ∉ B := fun h => hAB (mem_union.mpr (Or.inr h))
      exact he x (by simp [wrong, ha, hb, hx])
  · rintro ⟨h1, h2⟩
    have hz : bad = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hw := (mem_filter.mp hx).2
      by_cases ha : x ∈ A
      · have hb : x ∈ B := hw.1.mp ha
        exact hw.2.mp ha (h1 (mem_inter.mpr ⟨ha, hb⟩))
      · have hb : x ∉ B := fun hb => ha (hw.1.mpr hb)
        have hxZ : x ∈ Z := by by_contra h; exact ha (hw.2.mpr h)
        exact (mem_union.mp (h2 hxZ)).elim ha hb
    simpa [hz] using hcount

open Finset


private def Predecessors (family : Finset α → Prop) : Prop :=
  ∀ {A B}, family A → family B → A ⊂ B →
    ∃ j ∈ B, j ∉ A ∧ family (B.erase j)

private def MissingSquare (family : Finset α → Prop) (i : α) (C : Finset α) (j : α) : Prop :=
  i ∉ C ∧ j ∉ C ∧ i ≠ j ∧ family C ∧ family (insert j C) ∧
    family (insert i (insert j C)) ∧ ¬ family (insert i C)

private theorem missing_square_of_failed_insert (family : Finset α → Prop)
    (hprev : Predecessors family) {A X : Finset α} {i : α}
    (hA : family A) (hX : family X) (hAX : A ⊆ X) (hiX : i ∈ X)
    (hn : ¬ family (insert i A)) : ∃ C j, MissingSquare family i C j := by
  classical
  have hiA : i ∉ A := fun hi => hn (by simpa [insert_eq_of_mem hi] using hA)
  let eligible (n : ℕ) := ∃ Y, family Y ∧ A ⊆ Y ∧ i ∈ Y ∧ Y.card = n
  have hExists : ∃ n, eligible n := ⟨X.card, X, hX, hAX, hiX, rfl⟩
  obtain ⟨Y, hY, hAY, hiY, hcard⟩ := Nat.find_spec hExists
  have hlt : A ⊂ Y := Finset.ssubset_iff_subset_ne.mpr ⟨hAY, fun he => hiA (he ▸ hiY)⟩
  obtain ⟨j, hjY, hjA, hYj⟩ := hprev hA hY hlt
  have hji : j = i := by
    by_contra hne
    have hlead : eligible (Y.erase j).card :=
      ⟨Y.erase j, hYj, fun x hx => mem_erase.mpr ⟨fun eq => hjA (eq ▸ hx), hAY hx⟩,
        mem_erase.mpr ⟨Ne.symm hne, hiY⟩, rfl⟩
    have hm := Nat.find_min' hExists hlead
    have hc := card_erase_add_one hjY
    omega
  subst j
  let B := Y.erase i
  have hBi : i ∉ B := notMem_erase _ _
  have hAB : A ⊆ B := fun x hx => mem_erase.mpr ⟨fun eq => hiA (eq ▸ hx), hAY hx⟩
  have hYB : insert i B = Y := insert_erase hiY
  have hltB : A ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hAB, fun eq => hn (by rwa [eq, hYB])⟩
  obtain ⟨j, hjB, hjA, hBj⟩ := hprev hA hYj hltB
  let C := B.erase j
  have hji : i ≠ j := fun he => hBi (he.symm ▸ hjB)
  have hBC : insert j C = B := insert_erase hjB
  have hCY : insert i C ⊂ Y := by
    rw [← hYB, ← hBC]
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · exact insert_subset_insert _ (subset_insert _ _)
    · intro eq
      have hmem : j ∈ insert i (insert j C) := mem_insert_of_mem (mem_insert_self _ _)
      rw [← eq] at hmem
      rcases mem_insert.mp hmem with he | he
      · exact hji he.symm
      · exact notMem_erase _ _ he
  refine ⟨C, j, fun hi => hBi (mem_of_mem_erase hi), notMem_erase _ _, hji, hBj,
    hBC.symm ▸ hYj, hBC.symm ▸ hYB.symm ▸ hY, ?_⟩
  intro he
  have hlead : eligible (insert i C).card :=
    ⟨insert i C, he, fun x hx => mem_insert_of_mem (mem_erase.mpr ⟨fun eq => hjA (eq ▸ hx), hAB hx⟩),
      mem_insert_self _ _, rfl⟩
  have hm := Nat.find_min' hExists hlead
  have hc := card_lt_card hCY
  omega

private def MissingCube (family : Finset α → Prop) : Prop :=
  ∃ (P : Finset α) (i j k : α),
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ i ∉ P ∧ j ∉ P ∧ k ∉ P ∧
    family P ∧ family (insert i P) ∧ family (insert j P) ∧ family (insert k P) ∧
    family (insert i (insert j P)) ∧ family (insert j (insert k P)) ∧
    family (insert i (insert j (insert k P))) ∧ ¬ family (insert i (insert k P))

private theorem missing_cube_of_missing_square (family : Finset α → Prop)
    (hprev : Predecessors family)
    (hinter : ∀ {A B}, family A → family B → family (A ∩ B))
    {i : α} (hi : family {i}) (hex : ∃ C j, MissingSquare family i C j) :
    MissingCube family := by
  classical
  let eligible (n : ℕ) := ∃ C j, C.card = n ∧ MissingSquare family i C j
  have hExists : ∃ n, eligible n := by
    obtain ⟨C, j, hs⟩ := hex
    exact ⟨C.card, C, j, rfl, hs⟩
  obtain ⟨C, j, hCcard, hiC, hjC, hij, hC, hj, hijC, hmiss⟩ := Nat.find_spec hExists
  let Y := insert i (insert j C)
  have hsub : ({i} : Finset α) ⊂ Y := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr (mem_insert_self _ _), ?_⟩
    intro eq
    have hm : j ∈ Y := mem_insert_of_mem (mem_insert_self _ _)
    rw [← eq, mem_singleton] at hm
    exact hij hm.symm
  obtain ⟨k, hkY, hki', hk⟩ := hprev hi hijC hsub
  have hki : k ≠ i := by simpa only [mem_singleton] using hki'
  have hkj : k ≠ j := by
    intro he
    subst k
    apply hmiss
    simpa only [Y, erase_insert_of_ne hij, erase_insert hjC] using hk
  have hkC : k ∈ C := by
    simpa only [Y, mem_insert, hki, hkj, false_or] using hkY
  let P := C.erase k
  have hP : insert k P = C := insert_erase hkC
  have hPj : family (insert j P) := by
    have heq : (Y.erase k) ∩ insert j C = insert j P := by
      dsimp only [Y]
      rw [erase_insert_of_ne hki.symm, erase_insert_of_ne hkj.symm]
      ext x
      simp [P, mem_erase, hiC, hjC]
    exact heq ▸ hinter hk hj
  have hP0 : family P := by
    have heq : (Y.erase k) ∩ C = P := by
      dsimp only [Y]
      rw [erase_insert_of_ne hki.symm, erase_insert_of_ne hkj.symm]
      ext x
      simp [P, mem_erase, hiC, hjC]
    exact heq ▸ hinter hk hC
  have hPij : family (insert i (insert j P)) := by
    simpa only [Y, erase_insert_of_ne hki.symm, erase_insert_of_ne hkj.symm] using hk
  have hiP : i ∉ P := fun hm => hiC (mem_of_mem_erase hm)
  have hjP : j ∉ P := fun hm => hjC (mem_of_mem_erase hm)
  have hf : family (insert i P) := by
    by_contra hf
    have hsmall : eligible P.card := ⟨P, j, rfl, hiP, hjP, hij, hP0, hPj, hPij, hf⟩
    have hm := Nat.find_min' hExists hsmall
    have hc := card_erase_add_one hkC
    change P.card + 1 = C.card at hc
    omega
  exact ⟨P, i, j, k, hij, hki.symm, hkj.symm, hiP, hjP, notMem_erase _ _,
    hP0, hf, hPj, hP.symm ▸ hC, hPij, hP.symm ▸ hj, hP.symm ▸ hijC, hP.symm ▸ hmiss⟩

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private def Realized (label : V → Finset α) (A : Finset α) : Prop :=
  ∃ v, label v = A

private def RootedMedian (G : SimpleGraph V) (w : V) : Prop :=
  ∀ x y, ∃! z, G.dist w z + G.dist z x = G.dist w x ∧
    G.dist w z + G.dist z y = G.dist w y ∧ G.dist x z + G.dist z y = G.dist x y

include finiteAlpha in
private theorem labels_intersection {label : V → Finset α}
    (hlabel : ∀ x y, G.dist x y = (label x ∆ label y).card) {w : V} (hw : label w = ∅)
    {x y z : V} :
    (G.dist w z + G.dist z x = G.dist w x ∧
      G.dist w z + G.dist z y = G.dist w y ∧
      G.dist x z + G.dist z y = G.dist x y) ↔ label z = label x ∩ label y := by
  simp only [hlabel, symmDiff_card_interval, hw, empty_inter, empty_union, empty_subset,
    true_and]
  constructor
  · rintro ⟨hx, hy, hxy, _⟩
    exact subset_antisymm (subset_inter hx hy) hxy
  · intro hz
    rw [hz]
    exact ⟨inter_subset_left, inter_subset_right, Subset.rfl,
      inter_subset_left.trans subset_union_left⟩

include finiteAlpha in
private theorem medico_iff_intersection_closed (hconn : G.Connected)
    {label : V → Finset α} (hlabel : ∀ x y, G.dist x y = (label x ∆ label y).card)
    {w : V} (hw : label w = ∅) : RootedMedian G w ↔
    ∀ {A B}, Realized label A → Realized label B → Realized label (A ∩ B) := by
  constructor
  · rintro h A B ⟨x, rfl⟩ ⟨y, rfl⟩
    obtain ⟨z, hz, _⟩ := h x y
    exact ⟨z, (labels_intersection hlabel hw).mp hz⟩
  · intro h x y
    obtain ⟨z, hz⟩ := h (A := label x) (B := label y) ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨z, (labels_intersection hlabel hw).mpr hz, ?_⟩
    intro s hs
    apply hconn.dist_eq_zero_iff.mp
    rw [hlabel, (labels_intersection hlabel hw).mp hs, ← hz, symmDiff_self]
    rfl

private theorem minus_one_of_distance_one {X Y : Finset α} (hYX : Y ⊆ X)
    (h : (X ∆ Y).card = 1) : ∃ j ∈ X, j ∉ Y ∧ X.erase j = Y := by
  rw [symmDiff_comm X Y, symmDiff_of_le hYX] at h
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h
  have hmem : j ∈ X \ Y := by simp [hj]
  obtain ⟨hjX, hjY⟩ := mem_sdiff.mp hmem
  refine ⟨j, hjX, hjY, subset_antisymm ?_ ?_⟩
  · intro a ha
    obtain ⟨hne, hX⟩ := mem_erase.mp ha
    by_contra hY
    have q := mem_sdiff.mpr ⟨hX, hY⟩
    exact hne (by simpa only [hj, mem_singleton] using q)
  · intro a ha
    exact mem_erase.mpr ⟨fun he => hjY (he ▸ ha), hYX ha⟩

include finiteAlpha in
private theorem realized_predecessors (hconn : G.Connected)
    {label : V → Finset α} (hlabel : ∀ x y, G.dist x y = (label x ∆ label y).card) :
    Predecessors (Realized label) := by
  classical
  rintro A B ⟨a, rfl⟩ ⟨b, rfl⟩ hlt
  have hba : b ≠ a := by
    intro eq
    subst b
    exact (lt_irrefl _ hlt)
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist b a
  cases p with
  | nil => exact (hba rfl).elim
  | @cons _ x _ hby tail =>
    have hdist : G.dist b x = 1 := dist_eq_one_iff_adj.mpr hby
    have hrest : G.dist x a ≤ tail.length := G.dist_le tail
    rw [Walk.length_cons] at hp
    have htriangle := hconn.dist_triangle (u := b) (v := x) (w := a)
    have hbetween : G.dist b x + G.dist x a = G.dist b a := by omega
    have hinter := (symmDiff_card_interval (label b) (label a) (label x)).mp
      (by simpa only [hlabel] using hbetween)
    have hab : label a ⊆ label b := hlt.subset
    have hax : label a ⊆ label x := by simpa only [inter_eq_right.mpr hab] using hinter.1
    have hxb : label x ⊆ label b := by simpa only [union_eq_left.mpr hab] using hinter.2
    obtain ⟨j, hjB, hjX, hj⟩ := minus_one_of_distance_one hxb (by simpa only [hlabel] using hdist)
    exact ⟨j, hjB, fun hjA => hjX (hax hjA), x, hj.symm⟩

private theorem symmDiff_translate (A X Y : Finset α) :
    (A ∆ X) ∆ (A ∆ Y) = X ∆ Y := by
  rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, bot_symmDiff]

include finiteAlpha in
private theorem medico_transfer (hconn : G.Connected)
    {label : V → Finset α} (hlabel : ∀ x y, G.dist x y = (label x ∆ label y).card)
    {w v : V} (hw : label w = ∅) (hmed : RootedMedian G w) (hadj : G.Adj w v)
    (hnoCube : ¬ MissingCube (Realized label)) : RootedMedian G v := by
  classical
  have hVCard : (label v).card = 1 := by
    have h := dist_eq_one_iff_adj.mpr hadj
    rw [hlabel, hw, show (∅ : Finset α) ∆ label v = label v from bot_symmDiff (label v)] at h
    exact h
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hVCard
  have hV : Realized label {i} := ⟨v, hi⟩
  have hInter : ∀ {A B : Finset α}, Realized label A → Realized label B →
      Realized label (A ∩ B) := (medico_iff_intersection_closed hconn hlabel hw).mp hmed
  have hPrev : Predecessors (Realized label) := realized_predecessors hconn hlabel
  have hLift {A X} (hA : Realized label A) (hX : Realized label X) (hAX : A ⊆ X)
      (hiX : i ∈ X) : Realized label (insert i A) := by
    by_contra hmiss
    exact hnoCube (missing_cube_of_missing_square _ hPrev hInter hV
      (missing_square_of_failed_insert _ hPrev hA hX hAX hiX hmiss))
  let shifted (x : V) := {i} ∆ label x
  have hShift : ∀ x y, G.dist x y = (shifted x ∆ shifted y).card := by
    intro x y
    change G.dist x y = (({i} ∆ label x) ∆ ({i} ∆ label y)).card
    rw [hlabel, symmDiff_translate]
  have hShiftV : shifted v = ∅ := by rw [show shifted v = {i} ∆ label v from rfl, hi, symmDiff_self]; rfl
  apply (medico_iff_intersection_closed hconn hShift hShiftV).mpr
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  have hI : Realized label (label x ∩ label y) := hInter ⟨x, rfl⟩ ⟨y, rfl⟩
  have hWant : Realized label
      (if i ∈ label x ∨ i ∈ label y then insert i (label x ∩ label y) else label x ∩ label y) := by
    split
    · rename_i h
      rcases h with hx | hy
      · exact hLift hI ⟨x, rfl⟩ inter_subset_left hx
      · exact hLift hI ⟨y, rfl⟩ inter_subset_right hy
    · exact hI
  obtain ⟨z, hz⟩ := hWant
  refine ⟨z, ?_⟩
  change {i} ∆ label z = ({i} ∆ label x) ∩ ({i} ∆ label y)
  rw [hz]
  ext a
  by_cases ha : a = i
  · subst a
    by_cases hx : i ∈ label x <;> by_cases hy : i ∈ label y <;>
      simp [hx, hy, Finset.mem_symmDiff]
  · by_cases hx : i ∈ label x <;> by_cases hy : i ∈ label y <;>
      simp [ha, hx, hy, Finset.mem_symmDiff]

private def bitSupport {ι : Type*} [Fintype ι] (p : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i => p i = true

private theorem bitSupport_dist {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → Bool) :
    (bitSupport p ∆ bitSupport q).card = hammingDist p q := by
  unfold hammingDist
  congr 1
  ext i
  cases hp : p i <;> cases hq : q i <;> simp [bitSupport, mem_symmDiff, hp, hq]

omit finiteAlpha in
private theorem symmDiff_map_embedding {ι : Type*} [DecidableEq ι] (e : ι ↪ α) (S T : Finset ι) :
    (S.map e) ∆ (T.map e) = (S ∆ T).map e := by
  classical
  ext x
  by_cases hr : x ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hr
    simp [mem_symmDiff]
  · simp only [mem_symmDiff, mem_map]
    constructor <;> intro h
    · rcases h with ⟨⟨i, _, hi⟩, _⟩ | ⟨⟨i, _, hi⟩, _⟩ <;> exact (hr ⟨i, hi⟩).elim
    · obtain ⟨i, _, hi⟩ := h
      exact (hr ⟨i, hi⟩).elim

private def threeCoords (i j k : α) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Fin 3 ↪ α :=
  ⟨![i,j,k], by simp [Function.Injective, Fin.forall_fin_succ, hij, hik, hjk,
    Ne.symm hij, Ne.symm hik, Ne.symm hjk]⟩

private def corner (P : Finset α) (e : Fin 3 ↪ α) (p : Fin 3 → Bool) : Finset α :=
  (P ∆ {e 1}) ∆ (bitSupport p).map e

private theorem corner_dist (P : Finset α) (e : Fin 3 ↪ α) (p q : Fin 3 → Bool) :
    (corner P e p ∆ corner P e q).card = hammingDist p q := by
  rw [corner, corner, symmDiff_translate, symmDiff_map_embedding, Finset.card_map, bitSupport_dist]

omit finiteAlpha in
private theorem corner_values (P : Finset α) (i j k : α) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hiP : i ∉ P) (hjP : j ∉ P) (hkP : k ∉ P) (p : Fin 3 → Bool) :
    corner P (threeCoords i j k hij hik hjk) p =
      (if p 0 then insert i else id) ((if p 1 then id else insert j)
        ((if p 2 then insert k else id) P)) := by
  classical
  ext a
  let e := threeCoords i j k hij hik hjk
  have e0 : e 0 = i := rfl
  have e1 : e 1 = j := rfl
  have e2 : e 2 = k := rfl
  have hmap : a ∈ (bitSupport p).map e ↔
      (a = i ∧ p 0 = true) ∨ (a = j ∧ p 1 = true) ∨ (a = k ∧ p 2 = true) := by
    constructor
    · intro h
      obtain ⟨x, hx, he⟩ := mem_map.mp h
      have hv := (mem_filter.mp hx).2
      fin_cases x
      · exact Or.inl ⟨he.symm, hv⟩
      · exact Or.inr (Or.inl ⟨he.symm, hv⟩)
      · exact Or.inr (Or.inr ⟨he.symm, hv⟩)
    · rintro (⟨he, hv⟩ | ⟨he, hv⟩ | ⟨he, hv⟩)
      · exact mem_map.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, hv⟩, e0.trans he.symm⟩
      · exact mem_map.mpr ⟨1, mem_filter.mpr ⟨mem_univ _, hv⟩, e1.trans he.symm⟩
      · exact mem_map.mpr ⟨2, mem_filter.mpr ⟨mem_univ _, hv⟩, e2.trans he.symm⟩
  change a ∈ (P ∆ {e 1}) ∆ (bitSupport p).map e ↔ _
  simp only [mem_symmDiff, hmap, e1, mem_singleton]
  by_cases hi : a = i
  · subst a
    cases hp0 : p 0 <;> cases hp1 : p 1 <;> cases hp2 : p 2 <;>
      simp [hiP, hij, hik]
  · by_cases hj : a = j
    · subst a
      cases hp0 : p 0 <;> cases hp1 : p 1 <;> cases hp2 : p 2 <;>
        simp [hjP, hi, hjk]
    · by_cases hk : a = k
      · subst a
        cases hp0 : p 0 <;> cases hp1 : p 1 <;> cases hp2 : p 2 <;>
          simp [hkP, hi, hj]
      · cases hp0 : p 0 <;> cases hp1 : p 1 <;> cases hp2 : p 2 <;>
          simp [hi, hj, hk]

open KMedian52

include finiteAlpha in
private theorem missing_cube_gives_convex (hconn : G.Connected) {label : V → Finset α}
    (hlabel : ∀ x y, G.dist x y = (label x ∆ label y).card)
    (hCube : MissingCube (Realized label)) :
    HasConvexCopy (cube.induce {p | p ≠ fun _ => true}) G := by
  classical
  obtain ⟨P, i, j, k, hij, hik, hjk, hiP, hjP, hkP,
    h0, hi, hj, hk, hijP, hjkP, hall, hmiss⟩ := hCube
  let e := threeCoords i j k hij hik hjk
  let points := {p : Fin 3 → Bool | p ≠ fun _ => true}
  have hvalues := corner_values P i j k hij hik hjk hiP hjP hkP
  have realized (p : points) : Realized label (corner P e p.val) := by
    change Realized label (corner P (threeCoords i j k hij hik hjk) p.val)
    rw [hvalues]
    cases h1 : p.val 0 <;> cases h2 : p.val 1 <;> cases h3 : p.val 2
    all_goals simp only [Bool.false_eq_true, ite_false, ite_true, id_eq]
    all_goals first | exact h0 | exact hi | exact hj | exact hk | exact hijP | exact hjkP | exact hall |
      (apply (p.property ?_).elim; funext n; fin_cases n <;> assumption)
  let f (p : points) : V := Classical.choose (realized p)
  have hf (p : points) : label (f p) = corner P e p.val := Classical.choose_spec (realized p)
  have hfDist (p q : points) : G.dist (f p) (f q) = hammingDist p.val q.val := by
    rw [hlabel, hf, hf, corner_dist]
  have hInjective : Function.Injective f := by
    intro p q heq
    apply Subtype.ext
    apply hammingDist_eq_zero.mp
    rw [← hfDist, heq, SimpleGraph.dist_self]
  refine ⟨⟨⟨f, hInjective⟩, ?_⟩, ?_⟩
  · intro p q
    change G.Adj (f p) (f q) ↔ ∃! i : Fin 3, p.val i ≠ q.val i
    rw [← dist_eq_one_iff_adj, hfDist, hammingDist, card_eq_one_iff_existsUnique]
    simp only [mem_filter, mem_univ, true_and]
  · intro p q v hv
    change InInterval G (f p) (f q) v at hv
    have heq : (corner P e p.val ∆ label v).card +
        (label v ∆ corner P e q.val).card = (corner P e p.val ∆ corner P e q.val).card := by
      simpa only [InInterval, hlabel, hf] using hv
    obtain ⟨hlo, hhi⟩ := (symmDiff_card_interval _ _ _).mp heq
    have hBounds (b : Fin 3 → Bool) : P ⊆ corner P e b ∧
        corner P e b ⊆ insert i (insert j (insert k P)) := by
      change P ⊆ corner P (threeCoords i j k hij hik hjk) b ∧
        corner P (threeCoords i j k hij hik hjk) b ⊆ _
      rw [hvalues]
      cases h1 : b 0 <;> cases h2 : b 1 <;> cases h3 : b 2
      all_goals simp only [Bool.false_eq_true, ite_false, ite_true, id_eq]
      all_goals constructor <;> intro a ha <;> (try simp only [mem_insert] at ha ⊢) <;> tauto
    have hPV : P ⊆ label v := (subset_inter (hBounds p.val).1 (hBounds q.val).1).trans hlo
    have hVP : label v ⊆ insert i (insert j (insert k P)) :=
      hhi.trans (union_subset (hBounds p.val).2 (hBounds q.val).2)
    let b : Fin 3 → Bool := ![decide (i ∈ label v), !decide (j ∈ label v), decide (k ∈ label v)]
    have hb0 : b 0 = decide (i ∈ label v) := rfl
    have hb1 : b 1 = !decide (j ∈ label v) := rfl
    have hb2 : b 2 = decide (k ∈ label v) := rfl
    have hbLabel : corner P e b = label v := by
      change corner P (threeCoords i j k hij hik hjk) b = label v
      rw [hvalues, hb0, hb1, hb2]
      ext a
      have hp : a ∈ P → a ∈ label v := fun h => hPV h
      have hv' : a ∈ label v → a = i ∨ a = j ∨ a = k ∨ a ∈ P := by
        intro h
        simpa only [mem_insert] using hVP h
      by_cases hiV : i ∈ label v <;> by_cases hjV : j ∈ label v <;> by_cases hkV : k ∈ label v
      all_goals simp [hiV, hjV, hkV]; grind
    have hb : b ∈ points := by
      intro hEq
      apply hmiss
      refine ⟨v, hbLabel.symm.trans ?_⟩
      change corner P (threeCoords i j k hij hik hjk) b = _
      simp only [hvalues, hEq, ite_true, id_eq]
    refine ⟨⟨b, hb⟩, ?_⟩
    change f ⟨b, hb⟩ = v
    have hd := hlabel (f ⟨b, hb⟩) v
    rw [hf, hbLabel, symmDiff_self] at hd
    exact hconn.dist_eq_zero_iff.mp hd

private theorem all_medico_of_no_cube (hconn : G.Connected)
    {label : V → Finset α} (hlabel : ∀ x y, G.dist x y = (label x ∆ label y).card)
    {w : V} (hmed : RootedMedian G w)
    (hno : ¬ HasConvexCopy (cube.induce {p | p ≠ fun _ => true}) G) :
    ∀ v, RootedMedian G v := by
  classical
  have adjacent {a b : V} (hm : RootedMedian G a) (hab : G.Adj a b) : RootedMedian G b := by
    let rooted (v : V) := label a ∆ label v
    have hroot : rooted a = ∅ := by dsimp [rooted]; rw [symmDiff_self]; rfl
    have hdist (x y : V) : G.dist x y = (rooted x ∆ rooted y).card := by
      dsimp only [rooted]
      rw [symmDiff_translate, hlabel]
    refine medico_transfer hconn hdist hroot hm hab (fun hc => hno ?_)
    exact missing_cube_gives_convex hconn hdist hc
  have propagate {a b : V} (p : G.Walk a b) : RootedMedian G a → RootedMedian G b := by
    induction p with
    | nil => exact id
    | cons he _ ih => exact fun hm => ih (adjacent hm he)
  intro v
  obtain ⟨p⟩ := hconn w v
  exact propagate p hmed

open D5.S3.Combinatorics.Graph.Hypercube (hypercube)

-- Move along the cube by updating one of the coordinates on which the endpoints disagree.
private theorem concrete_cube_walk {n : ℕ} (x y : Fin n → Bool) :
    ∃ p : (hypercube n).Walk x y, p.length = hammingDist x y := by
  generalize hn : hammingDist x y = m
  induction m generalizing x with
  | zero =>
    rw [hammingDist_eq_zero.mp hn]
    exact ⟨.nil, rfl⟩
  | succ m ih =>
    classical
    let S := Finset.univ.filter (fun i => x i ≠ y i)
    change S.card = m + 1 at hn
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hS
    have hix := (mem_filter.mp hi).2
    let z := Function.update x i (y i)
    have step : Finset.univ.filter (fun j => x j ≠ z j) = {i} := by
      ext j
      by_cases he : j = i
      · subst j
        simp [z, hix]
      · simp [z, he]
    have remaining : Finset.univ.filter (fun j => z j ≠ y j) = S.erase i := by
      ext j
      by_cases he : j = i
      · subst j
        simp [z]
      · simp [S, z, he]
    have edge : (hypercube n).Adj x z := by
      change (Finset.univ.filter (fun j => x j ≠ z j)).card = 1
      simp [step]
    have hrem : hammingDist z y = m := by
      change (Finset.univ.filter (fun j => z j ≠ y j)).card = m
      rw [remaining, Finset.card_erase_of_mem hi, hn, Nat.add_sub_cancel]
    obtain ⟨p, hp⟩ := ih z hrem
    exact ⟨.cons edge p, by simp [hp]⟩

private theorem concrete_cube_dist {n : ℕ} (x y : Fin n → Bool) :
    (hypercube n).dist x y = hammingDist x y := by
  obtain ⟨p, hp⟩ := concrete_cube_walk x y
  have hmin := (hypercube n).dist_le p
  obtain ⟨q, hq⟩ := (show (hypercube n).Reachable x y from ⟨p⟩).exists_walk_length_eq_dist
  have lower {a b : Fin n → Bool} (path : (hypercube n).Walk a b) :
      hammingDist a b ≤ path.length := by
    induction path with
    | nil => simp
    | @cons a b c e t ih =>
      have h := hammingDist_triangle a b c
      have edgeLength : hammingDist a b = 1 := e
      rw [Walk.length_cons]
      omega
  have h := lower q
  omega

theorem wishpool_solution : wishpool_target_prop := by
  intro n k G hk hconn hnonempty hNotMedian hNo24
  obtain ⟨embedding⟩ := hnonempty
  let root := embedding ⟨0, hk⟩
  have hm : KMedian52.Medico G root.val := root.property
  by_cases h23 : Nonempty (completeBipartiteGraph (Fin 2) (Fin 3) ↪g G)
  · obtain ⟨f⟩ := h23
    exact Or.inr (convex_of_induced_K23 hconn hm hNo24 f)
  · left
    by_contra hnocube
    apply hNotMedian
    have hRoot : D5.S3.Combinatorics.Graph.Distances.MedicoConvexSubgraph.Medico G root.val :=
      fun {_ _} _ _ _ => hm _ _
    obtain ⟨m, code, hdist⟩ :=
      D5.S3.Combinatorics.Graph.Distances.MedicoPartialCube.exists_isometric_hypercube_embedding_of_medico
        hconn hRoot h23
    let label (x : Fin n) := bitSupport (code x)
    have hl (x y : Fin n) : G.dist x y = (label x ∆ label y).card := by
      rw [← hdist, concrete_cube_dist]
      exact (bitSupport_dist (code x) (code y)).symm
    exact all_medico_of_no_cube hconn hl (show RootedMedian G root.val from hm) hnocube
