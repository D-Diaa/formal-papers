module

public import PaperLib.Probability.GraphicalModel.FactorGraph.Basic
public import Mathlib.Data.Finset.Max

/-!
# Bucket Elimination and Mini-Bucket Upper Bounds on Binary Factor Potentials

Exact variable elimination (bucket elimination) and mini-bucket relaxation for lists of scoped
binary potentials over `V → ZMod 2`, together with the sum-product-to-sum-max algebraic
inequality, the mini-bucket partition-function upper bound, a bridge to `FactorGraph`, and
concrete `[Nontrivial]` witnesses on `Fin 3`.

## Main declarations

- `ProbabilityTheory.potentialsPartition`, `ProbabilityTheory.potentialsPartition_def`.
- `ProbabilityTheory.bucketElimStep`, `ProbabilityTheory.bucketElim`,
  `ProbabilityTheory.bucketElim_nil`, `ProbabilityTheory.bucketElim_cons`,
  `ProbabilityTheory.potentialsPartition_bucketElimStep`,
  `ProbabilityTheory.potentialsPartition_bucketElim`.
- `ProbabilityTheory.miniBucketElimStep`, `ProbabilityTheory.miniBucketElim`,
  `ProbabilityTheory.miniBucketElim_nil`, `ProbabilityTheory.miniBucketElim_cons`,
  `ProbabilityTheory.sum_prod_le_sum_mul_prod_max`,
  `ProbabilityTheory.potentialsPartition_le_miniBucketElimStep`,
  `ProbabilityTheory.potentialsPartition_le_miniBucketElim`,
  `ProbabilityTheory.singletonMiniBuckets`, `ProbabilityTheory.singletonMiniBuckets_apply`.
- `ProbabilityTheory.factorGraphPotentials`, `ProbabilityTheory.factorGraphPotentials_def`,
  `ProbabilityTheory.potentialsPartition_factorGraphPotentials`, and concrete `Fin 3` witnesses
  `ProbabilityTheory.finThreeChainPotentials`, `ProbabilityTheory.finThreeTrianglePotentials`.
-/

@[expose] public section

open scoped BigOperators

namespace ProbabilityTheory

section BucketElimination

variable {V : Type*}

/-- Partition function of a list of scoped binary potentials
`Φ : List (Finset V × ((V → ZMod 2) → ℝ))`. -/
noncomputable def potentialsPartition [Fintype V]
    (Φ : List (Finset V × ((V → ZMod 2) → ℝ))) : ℝ := by
  classical exact ∑ u : V → ZMod 2, (Φ.map fun p ↦ p.2 u).prod

/-- Definitional sum-product formula for `potentialsPartition`. -/
lemma potentialsPartition_def [Fintype V] [Fintype (V → ZMod 2)]
    (Φ : List (Finset V × ((V → ZMod 2) → ℝ))) :
    potentialsPartition Φ = ∑ u : V → ZMod 2, (Φ.map fun p ↦ p.2 u).prod :=
  congrArg (fun i ↦ @Finset.sum _ ℝ _ (@Finset.univ _ i) _) (Subsingleton.elim _ _)

private lemma mem_foldl_union [DecidableEq V] {α : Type*} (L : List (Finset V × α))
    (s₀ : Finset V) (w : V) :
    w ∈ L.foldl (fun s p ↦ s ∪ p.1) s₀ ↔ w ∈ s₀ ∨ ∃ p ∈ L, w ∈ p.1 := by
  induction L generalizing s₀ with
  | nil => simp
  | cons p L ih =>
    simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    tauto

/-- Single variable-elimination step (bucket elimination) on `v : V`: partitions `Φ` into
`v`-mentioning factors and remaining factors, multiplies the bucket, sums over `u v ∈ ZMod 2`,
and prepends the resulting factor with scope `(⋃ p ∈ bucket, p.1).erase v`. -/
def bucketElimStep [DecidableEq V] (v : V)
    (Φ : List (Finset V × ((V → ZMod 2) → ℝ))) :
    List (Finset V × ((V → ZMod 2) → ℝ)) :=
  let bucket := Φ.filter (fun p ↦ v ∈ p.1)
  let rest := Φ.filter (fun p ↦ v ∉ p.1)
  let scope := (bucket.foldl (fun (s : Finset V) p ↦ s ∪ p.1) ∅).erase v
  let elimFun : (V → ZMod 2) → ℝ := fun u ↦
    ∑ x : ZMod 2, (bucket.map fun p ↦ p.2 (Function.update u v x)).prod
  (scope, elimFun) :: rest

/-- Iterated bucket elimination along a variable elimination ordering `order : List V`. -/
def bucketElim [DecidableEq V] :
    List V → List (Finset V × ((V → ZMod 2) → ℝ)) →
    List (Finset V × ((V → ZMod 2) → ℝ))
  | [], Φ => Φ
  | v :: vs, Φ => bucketElim vs (bucketElimStep v Φ)

@[simp, grind =]
lemma bucketElim_nil [DecidableEq V] (Φ : List (Finset V × ((V → ZMod 2) → ℝ))) :
    bucketElim [] Φ = Φ :=
  rfl

@[simp, grind =]
lemma bucketElim_cons [DecidableEq V] (v : V) (vs : List V)
    (Φ : List (Finset V × ((V → ZMod 2) → ℝ))) :
    bucketElim (v :: vs) Φ = bucketElim vs (bucketElimStep v Φ) :=
  rfl

private lemma dependsOn_sum_bucket [DecidableEq V] (v : V)
    (b : List (Finset V × ((V → ZMod 2) → ℝ)))
    (hb : ∀ p ∈ b, DependsOn p.2 (p.1 : Set V)) :
    DependsOn (fun u ↦ ∑ x : ZMod 2, (b.map fun p ↦ p.2 (Function.update u v x)).prod)
      (((b.foldl (fun (s : Finset V) p ↦ s ∪ p.1) ∅).erase v : Finset V) : Set V) := by
  intro u₁ u₂ hu
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  refine List.map_congr_left fun p hp ↦ hb p hp fun w hw ↦ ?_
  by_cases hwv : w = v
  · subst hwv; simp
  · have hmem : w ∈ (b.foldl (fun (s : Finset V) p ↦ s ∪ p.1) ∅).erase v :=
      Finset.mem_erase.mpr
        ⟨hwv, (mem_foldl_union b ∅ w).mpr (Or.inr ⟨p, hp, hw⟩)⟩
    rw [Function.update_of_ne hwv, Function.update_of_ne hwv]
    exact hu w hmem

/-- `bucketElimStep` preserves coordinate locality `DependsOn p.2 (p.1 : Set V)`. -/
lemma dependsOn_bucketElimStep [DecidableEq V] (v : V)
    {Φ : List (Finset V × ((V → ZMod 2) → ℝ))}
    (hdep : ∀ p ∈ Φ, DependsOn p.2 (p.1 : Set V)) :
    ∀ p ∈ bucketElimStep v Φ, DependsOn p.2 (p.1 : Set V) := by
  intro p hp
  simp only [bucketElimStep, List.mem_cons, List.mem_filter,
    decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at hp
  rcases hp with rfl | ⟨hpΦ, _⟩
  · exact dependsOn_sum_bucket v _ fun q hq ↦
      hdep q (List.mem_filter.mp hq).1
  · exact hdep p hpΦ

/-- After `bucketElimStep v Φ`, no factor scope contains `v`. -/
lemma notMem_scope_bucketElimStep [DecidableEq V] (v : V)
    (Φ : List (Finset V × ((V → ZMod 2) → ℝ))) :
    ∀ p ∈ bucketElimStep v Φ, v ∉ p.1 := by
  intro p hp
  simp only [bucketElimStep, List.mem_cons, List.mem_filter,
    decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at hp
  rcases hp with rfl | ⟨_, hv⟩
  · exact Finset.notMem_erase v _
  · exact hv

private noncomputable def restrictedPartition [Fintype V] [DecidableEq V] (S : Finset V)
    (Φ : List (Finset V × ((V → ZMod 2) → ℝ))) : ℝ :=
  ∑ u : V → ZMod 2, if ∀ w ∈ S, u w = 0 then (Φ.map fun p ↦ p.2 u).prod else 0

private lemma restrictedPartition_empty [Fintype V] [DecidableEq V]
    (Φ : List (Finset V × ((V → ZMod 2) → ℝ))) :
    restrictedPartition ∅ Φ = potentialsPartition Φ := by
  rw [restrictedPartition, potentialsPartition_def]
  simp

private lemma restrictedPartition_univ [Fintype V] [DecidableEq V]
    (Φ : List (Finset V × ((V → ZMod 2) → ℝ))) :
    restrictedPartition Finset.univ Φ = (Φ.map fun p ↦ p.2 0).prod := by
  rw [restrictedPartition, Finset.sum_eq_single (0 : V → ZMod 2)]
  · simp
  · intro u _ hu
    have hex : ∃ w : V, u w ≠ 0 := by
      by_contra! hall
      exact hu (funext hall)
    rcases hex with ⟨w, hw⟩
    split_ifs with h
    · exact False.elim (hw (h w (Finset.mem_univ w)))
    · rfl
  · simp

private lemma prod_map_update_of_notMem [DecidableEq V] {v : V}
    (L : List (Finset V × ((V → ZMod 2) → ℝ)))
    (hnot : ∀ p ∈ L, v ∉ p.1) (hdep : ∀ p ∈ L, DependsOn p.2 (p.1 : Set V))
    (u : V → ZMod 2) (x : ZMod 2) :
    (L.map fun p ↦ p.2 (Function.update u v x)).prod = (L.map fun p ↦ p.2 u).prod := by
  congr 1
  refine List.map_congr_left fun p hp ↦ hdep p hp fun w hw ↦ ?_
  have hne : w ≠ v := fun h ↦ hnot p hp (h ▸ hw)
  exact Function.update_of_ne hne x u

private lemma prod_filter_mul_prod_filter_not {α : Type*} (L : List α) (p : α → Bool)
    (f : α → ℝ) :
    ((L.filter p).map f).prod * ((L.filter (fun a ↦ !p a)).map f).prod = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases hpa : p a
    · simp [hpa, ← ih, mul_left_comm]
    · simp [hpa, ← ih, mul_assoc]

private lemma zmodTwo_eq_zero_or_one (s : ZMod 2) : s = 0 ∨ s = 1 :=
  match s with
  | ⟨0, _⟩ => .inl rfl
  | ⟨1, _⟩ => .inr rfl

private lemma sum_zmodTwo (g : ZMod 2 → ℝ) : (∑ b : ZMod 2, g b) = g 0 + g 1 := by
  have hz : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rw [hz, Finset.sum_pair h01]

private lemma sum_restricted_split [Fintype V] [DecidableEq V] {v : V} {S : Finset V}
    (hvS : v ∉ S) (F : (V → ZMod 2) → ℝ) :
    (∑ u : V → ZMod 2, if ∀ w ∈ S, u w = 0 then F u else 0) =
      ∑ u : V → ZMod 2,
        if ∀ w ∈ insert v S, u w = 0 then F u + F (Function.update u v 1) else 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  let flip : (V → ZMod 2) ≃ (V → ZMod 2) :=
    { toFun := fun u ↦ Function.update u v (u v + 1)
      invFun := fun u ↦ Function.update u v (u v + 1)
      left_inv := fun u ↦ funext fun w ↦ by
        by_cases hw : w = v
        · subst hw
          simp only [Function.update_self]
          rcases zmodTwo_eq_zero_or_one (u w) with h | h <;> simp [h, h11]
        · simp [hw]
      right_inv := fun u ↦ funext fun w ↦ by
        by_cases hw : w = v
        · subst hw
          simp only [Function.update_self]
          rcases zmodTwo_eq_zero_or_one (u w) with h | h <;> simp [h, h11]
        · simp [hw] }
  have hsplit : (∑ u : V → ZMod 2, if ∀ w ∈ S, u w = 0 then F u else 0) =
      (∑ u : V → ZMod 2, if u v = 0 ∧ ∀ w ∈ S, u w = 0 then F u else 0) +
        (∑ u : V → ZMod 2, if u v ≠ 0 ∧ ∀ w ∈ S, u w = 0 then F u else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases huv : u v = 0 <;> by_cases hS : ∀ w ∈ S, u w = 0 <;> simp [huv, hS]
  have hsecond : (∑ u : V → ZMod 2, if u v ≠ 0 ∧ ∀ w ∈ S, u w = 0 then F u else 0) =
      ∑ u : V → ZMod 2, if u v = 0 ∧ ∀ w ∈ S, u w = 0 then F (Function.update u v 1) else 0 := by
    rw [← flip.sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hflip_S : ∀ x : ZMod 2,
        (∀ w ∈ S, Function.update u v x w = 0) ↔ ∀ w ∈ S, u w = 0 := fun x ↦
      forall₂_congr fun w hw ↦ by
        have hwv : w ≠ v := fun h ↦ hvS (h ▸ hw)
        rw [Function.update_of_ne hwv]
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    simp only [flip, Equiv.coe_fn_mk, hflip_S]
    rcases zmodTwo_eq_zero_or_one (u v) with huv | huv
    · simp [huv, hne]
    · simp [huv, h11]
  rw [hsplit, hsecond, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hP : u v = 0 ∧ ∀ w ∈ S, u w = 0
  · have hP' : ∀ w ∈ insert v S, u w = 0 := by rw [Finset.forall_mem_insert]; exact hP
    simp only [eq_true hP, eq_true hP', ↓reduceIte]
  · have hP' : ¬ ∀ w ∈ insert v S, u w = 0 := by rw [Finset.forall_mem_insert]; exact hP
    simp only [eq_false hP, eq_false hP', ↓reduceIte, add_zero]

private lemma restrictedPartition_insert_bucketElimStep [Fintype V] [DecidableEq V]
    {v : V} {S : Finset V} (hvS : v ∉ S)
    {Φ : List (Finset V × ((V → ZMod 2) → ℝ))}
    (hdep : ∀ p ∈ Φ, DependsOn p.2 (p.1 : Set V)) :
    restrictedPartition (insert v S) (bucketElimStep v Φ) = restrictedPartition S Φ := by
  rw [restrictedPartition, restrictedPartition]
  dsimp only [bucketElimStep]
  rw [sum_restricted_split hvS (fun u ↦ (Φ.map fun p ↦ p.2 u).prod)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs with hu
  · have huv0 : u v = 0 := hu v (Finset.mem_insert_self v S)
    simp only [List.map_cons, List.prod_cons, sum_zmodTwo]
    have hupd0 : Function.update u v 0 = u := by rw [← huv0, Function.update_eq_self]
    have hrest_not : ∀ p ∈ Φ.filter (fun p ↦ v ∉ p.1), v ∉ p.1 := fun p hp ↦ by
      simpa using (List.mem_filter.mp hp).2
    have hrest_dep : ∀ p ∈ Φ.filter (fun p ↦ v ∉ p.1), DependsOn p.2 (p.1 : Set V) :=
      fun p hp ↦ hdep p (List.mem_filter.mp hp).1
    have hrest1 := prod_map_update_of_notMem (Φ.filter (fun p ↦ v ∉ p.1)) hrest_not hrest_dep u 1
    have hsplit0 := prod_filter_mul_prod_filter_not Φ (fun p ↦ decide (v ∈ p.1)) (fun p ↦ p.2 u)
    have hsplit1 := prod_filter_mul_prod_filter_not Φ (fun p ↦ decide (v ∈ p.1))
      (fun p ↦ p.2 (Function.update u v 1))
    have hfilt_not :
        Φ.filter (fun a ↦ !decide (v ∈ a.1)) = Φ.filter (fun p ↦ v ∉ p.1) :=
      List.filter_congr fun p _ ↦ by simp
    rw [hfilt_not] at hsplit0 hsplit1
    rw [add_mul, hupd0, hsplit0, ← hrest1, hsplit1]
  · rfl

private lemma potentialsPartition_eq_two_pow_mul_restrictedPartition
    [Fintype V] [DecidableEq V] (S : Finset V)
    {Φ : List (Finset V × ((V → ZMod 2) → ℝ))}
    (hdep : ∀ p ∈ Φ, DependsOn p.2 (p.1 : Set V))
    (hdisj : ∀ p ∈ Φ, Disjoint p.1 S) :
    potentialsPartition Φ = (2 : ℝ) ^ S.card * restrictedPartition S Φ := by
  induction S using Finset.induction with
  | empty => simp [restrictedPartition_empty]
  | insert v S hvS ih =>
    have hdisjS : ∀ p ∈ Φ, Disjoint p.1 S :=
      fun p hp ↦ Finset.disjoint_of_subset_right (Finset.subset_insert v S) (hdisj p hp)
    have hvnot : ∀ p ∈ Φ, v ∉ p.1 :=
      fun p hp ↦ Finset.disjoint_right.mp (hdisj p hp) (Finset.mem_insert_self v S)
    have hstep : restrictedPartition S Φ = 2 * restrictedPartition (insert v S) Φ := by
      rw [restrictedPartition, restrictedPartition]
      rw [sum_restricted_split hvS (fun u ↦ (Φ.map fun p ↦ p.2 u).prod), two_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs with hu
      · rw [prod_map_update_of_notMem Φ hvnot hdep u 1]
      · simp
    rw [ih hdisjS, hstep, Finset.card_insert_of_notMem hvS, pow_succ']
    ring

/-- **Single-step bucket elimination exactness**: eliminating `v` doubles `potentialsPartition`
(since the eliminated factor no longer varies with `u v`). -/
theorem potentialsPartition_bucketElimStep [Fintype V] [DecidableEq V] (v : V)
    {Φ : List (Finset V × ((V → ZMod 2) → ℝ))}
    (hdep : ∀ p ∈ Φ, DependsOn p.2 (p.1 : Set V)) :
    potentialsPartition (bucketElimStep v Φ) = 2 * potentialsPartition Φ := by
  have hdisj : ∀ p ∈ bucketElimStep v Φ, Disjoint p.1 ({v} : Finset V) :=
    fun p hp ↦ Finset.disjoint_singleton_right.mpr (notMem_scope_bucketElimStep v Φ p hp)
  rw [potentialsPartition_eq_two_pow_mul_restrictedPartition {v}
    (dependsOn_bucketElimStep v hdep) hdisj]
  have h1 : restrictedPartition ({v} : Finset V) (bucketElimStep v Φ) = potentialsPartition Φ := by
    rw [← insert_empty_eq v, restrictedPartition_insert_bucketElimStep (Finset.notMem_empty v) hdep,
      restrictedPartition_empty]
  simp [h1]

private lemma restrictedPartition_bucketElim_aux [Fintype V] [DecidableEq V]
    (order : List V) (hnodup : order.Nodup) (S : Finset V)
    (hdisjOrder : ∀ v ∈ order, v ∉ S)
    (Φ : List (Finset V × ((V → ZMod 2) → ℝ)))
    (hdep : ∀ p ∈ Φ, DependsOn p.2 (p.1 : Set V)) :
    restrictedPartition (S ∪ order.toFinset) (bucketElim order Φ) = restrictedPartition S Φ := by
  induction order generalizing S Φ with
  | nil => simp
  | cons v vs ih =>
    rw [List.nodup_cons] at hnodup
    have hvS : v ∉ S := hdisjOrder v (by simp)
    have hdisj_vs : ∀ w ∈ vs, w ∉ insert v S := by
      intro w hw
      rw [Finset.mem_insert]
      rintro (rfl | hwS)
      · exact hnodup.1 hw
      · exact hdisjOrder w (by simp [hw]) hwS
    have hunion : S ∪ (v :: vs).toFinset = insert v S ∪ vs.toFinset := by
      ext w
      simp [Finset.mem_insert]
    rw [bucketElim_cons, hunion, ih hnodup.2 (insert v S) hdisj_vs (bucketElimStep v Φ)
      (dependsOn_bucketElimStep v hdep), restrictedPartition_insert_bucketElimStep hvS hdep]

/-- **Full bucket elimination exactness**: if `order` is duplicate-free and covers all variables
of `V`, and every potential in `Φ` depends only on its scope, then `potentialsPartition Φ` equals
the product of the eliminated constant factors evaluated at `0`. -/
theorem potentialsPartition_bucketElim [Fintype V] [DecidableEq V]
    (order : List V) (hnodup : order.Nodup) (hcov : ∀ v, v ∈ order)
    (Φ : List (Finset V × ((V → ZMod 2) → ℝ)))
    (hdep : ∀ p ∈ Φ, DependsOn p.2 (p.1 : Set V)) :
    potentialsPartition Φ = ((bucketElim order Φ).map fun p ↦ p.2 0).prod := by
  have huniv : ∅ ∪ order.toFinset = Finset.univ := by
    ext v
    simp [hcov v]
  rw [← restrictedPartition_empty Φ,
    ← restrictedPartition_bucketElim_aux order hnodup ∅ (fun _ _ ↦ Finset.notMem_empty _) Φ hdep,
    huniv, restrictedPartition_univ]

end BucketElimination

section MiniBucketElimination

variable {V : Type*}

/-- Single mini-bucket elimination step on `v : V`: given a partition `parts` of the
`v`-mentioning factors into mini-buckets and the remaining factors `rest`, sums the head
mini-bucket over `u v ∈ ZMod 2` and maximizes each remaining mini-bucket over `u v ∈ ZMod 2`. -/
def miniBucketElimStep [DecidableEq V] (v : V)
    (parts : List (List (Finset V × ((V → ZMod 2) → ℝ))))
    (rest : List (Finset V × ((V → ZMod 2) → ℝ))) :
    List (Finset V × ((V → ZMod 2) → ℝ)) :=
  match parts with
  | [] => (∅, fun _ ↦ 2) :: rest
  | b₀ :: bs =>
    let sumScope := (b₀.foldl (fun (s : Finset V) p ↦ s ∪ p.1) ∅).erase v
    let sumFun : (V → ZMod 2) → ℝ := fun u ↦
      ∑ x : ZMod 2, (b₀.map fun p ↦ p.2 (Function.update u v x)).prod
    let maxFactors := bs.map fun b ↦
      ((b.foldl (fun (s : Finset V) p ↦ s ∪ p.1) ∅).erase v,
       fun u : V → ZMod 2 ↦
         Finset.univ.sup' Finset.univ_nonempty
           (fun x : ZMod 2 ↦ (b.map fun p ↦ p.2 (Function.update u v x)).prod))
    (sumScope, sumFun) :: (maxFactors ++ rest)

/-- Iterated mini-bucket elimination along `order : List V` using partitioning strategy
`split`. -/
def miniBucketElim [DecidableEq V]
    (split : V → List (Finset V × ((V → ZMod 2) → ℝ)) →
      List (List (Finset V × ((V → ZMod 2) → ℝ)))) :
    List V → List (Finset V × ((V → ZMod 2) → ℝ)) →
    List (Finset V × ((V → ZMod 2) → ℝ))
  | [], Φ => Φ
  | v :: vs, Φ =>
    let bucket := Φ.filter (fun p ↦ v ∈ p.1)
    let rest := Φ.filter (fun p ↦ v ∉ p.1)
    miniBucketElim split vs (miniBucketElimStep v (split v bucket) rest)

@[simp, grind =]
lemma miniBucketElim_nil [DecidableEq V]
    (split : V → List (Finset V × ((V → ZMod 2) → ℝ)) →
      List (List (Finset V × ((V → ZMod 2) → ℝ))))
    (Φ : List (Finset V × ((V → ZMod 2) → ℝ))) :
    miniBucketElim split [] Φ = Φ :=
  rfl

@[simp, grind =]
lemma miniBucketElim_cons [DecidableEq V]
    (split : V → List (Finset V × ((V → ZMod 2) → ℝ)) →
      List (List (Finset V × ((V → ZMod 2) → ℝ))))
    (v : V) (vs : List V) (Φ : List (Finset V × ((V → ZMod 2) → ℝ))) :
    miniBucketElim split (v :: vs) Φ =
      miniBucketElim split vs
        (miniBucketElimStep v (split v (Φ.filter (fun p ↦ v ∈ p.1)))
          (Φ.filter (fun p ↦ v ∉ p.1))) :=
  rfl

private lemma prod_map_apply_le_prod_map_sup' {α : Type*} [Fintype α] [Nonempty α]
    (gs : List (α → ℝ)) (hgs : ∀ g ∈ gs, ∀ x, 0 ≤ g x) (x : α) :
    (gs.map (fun g ↦ g x)).prod ≤
      (gs.map (fun g ↦ Finset.univ.sup' Finset.univ_nonempty g)).prod := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.prod_cons]
    have hg_mem : g ∈ g :: gs := by simp
    have hgs_mem : ∀ g' ∈ gs, ∀ y, 0 ≤ g' y := fun g' hg' ↦ hgs g' (by simp [hg'])
    refine mul_le_mul (Finset.le_sup' g (Finset.mem_univ x)) (ih hgs_mem)
      (List.prod_nonneg fun y hy ↦ by
        rcases List.mem_map.mp hy with ⟨g', hg', rfl⟩
        exact hgs_mem g' hg' x)
      (le_trans (hgs g hg_mem x) (Finset.le_sup' g (Finset.mem_univ x)))

/-- **Key Algebraic Inequality for Mini-Bucket Elimination**: for pointwise nonnegative functions
`g₀` and `gs` on a finite nonempty type `α`, summing the product is bounded above by the sum of
`g₀` times the product of the maxima of `gs`. -/
theorem sum_prod_le_sum_mul_prod_max {α : Type*} [Fintype α] [Nonempty α]
    (g₀ : α → ℝ) (gs : List (α → ℝ))
    (hg₀ : ∀ x, 0 ≤ g₀ x) (hgs : ∀ g ∈ gs, ∀ x, 0 ≤ g x) :
    (∑ x : α, g₀ x * (gs.map (fun g ↦ g x)).prod) ≤
      (∑ x : α, g₀ x) * (gs.map (fun g ↦ Finset.univ.sup' Finset.univ_nonempty g)).prod := by
  calc (∑ x : α, g₀ x * (gs.map (fun g ↦ g x)).prod)
      ≤ ∑ x : α, g₀ x * (gs.map (fun g ↦ Finset.univ.sup' Finset.univ_nonempty g)).prod :=
        Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (prod_map_apply_le_prod_map_sup' gs hgs x) (hg₀ x)
    _ = (∑ x : α, g₀ x) * (gs.map (fun g ↦ Finset.univ.sup' Finset.univ_nonempty g)).prod :=
        (Finset.sum_mul _ _ _).symm

private lemma nonneg_miniBucketElimStep [DecidableEq V] (v : V)
    (parts : List (List (Finset V × ((V → ZMod 2) → ℝ))))
    (rest : List (Finset V × ((V → ZMod 2) → ℝ)))
    (hparts : ∀ b ∈ parts, ∀ p ∈ b, ∀ u, 0 ≤ p.2 u)
    (hrest : ∀ p ∈ rest, ∀ u, 0 ≤ p.2 u) :
    ∀ p ∈ miniBucketElimStep v parts rest, ∀ u, 0 ≤ p.2 u := by
  cases parts with
  | nil =>
    intro p hp u
    simp only [miniBucketElimStep, List.mem_cons] at hp
    rcases hp with rfl | hp
    · norm_num
    · exact hrest p hp u
  | cons b₀ bs =>
    intro p hp u
    simp only [miniBucketElimStep, List.mem_cons, List.mem_append, List.mem_map] at hp
    rcases hp with rfl | ⟨b, hb, rfl⟩ | hp
    · dsimp only
      refine Finset.sum_nonneg fun x _ ↦ ?_
      have hmem : ∀ y ∈ b₀.map (fun p : Finset V × ((V → ZMod 2) → ℝ) ↦
          p.2 (Function.update u v x)), 0 ≤ y := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
        exact hparts b₀ (by simp) q hq _
      exact List.prod_nonneg hmem
    · dsimp only
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : ZMod 2)))
      have hmem : ∀ y ∈ b.map (fun p : Finset V × ((V → ZMod 2) → ℝ) ↦
          p.2 (Function.update u v (0 : ZMod 2))), 0 ≤ y := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
        exact hparts b (by simp [hb]) q hq _
      exact List.prod_nonneg hmem
    · exact hrest p hp u

private lemma dependsOn_miniBucketElimStep [DecidableEq V] (v : V)
    (parts : List (List (Finset V × ((V → ZMod 2) → ℝ))))
    (rest : List (Finset V × ((V → ZMod 2) → ℝ)))
    (hparts : ∀ b ∈ parts, ∀ p ∈ b, DependsOn p.2 (p.1 : Set V))
    (hrest : ∀ p ∈ rest, DependsOn p.2 (p.1 : Set V)) :
    ∀ p ∈ miniBucketElimStep v parts rest, DependsOn p.2 (p.1 : Set V) := by
  cases parts with
  | nil =>
    intro p hp
    simp only [miniBucketElimStep, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact fun _ _ _ ↦ rfl
    · exact hrest p hp
  | cons b₀ bs =>
    intro p hp
    simp only [miniBucketElimStep, List.mem_cons, List.mem_append, List.mem_map] at hp
    rcases hp with rfl | ⟨b, hb, rfl⟩ | hp
    · exact dependsOn_sum_bucket v b₀ (hparts b₀ (by simp))
    · intro u₁ u₂ hu
      dsimp only
      congr 1
      funext x
      congr 1
      refine List.map_congr_left fun q hq ↦ hparts b (by simp [hb]) q hq fun w hw ↦ ?_
      by_cases hwv : w = v
      · subst hwv; simp
      · have hmem : w ∈ (b.foldl (fun (s : Finset V) p ↦ s ∪ p.1) ∅).erase v :=
          Finset.mem_erase.mpr ⟨hwv, (mem_foldl_union b ∅ w).mpr (Or.inr ⟨q, hq, hw⟩)⟩
        rw [Function.update_of_ne hwv, Function.update_of_ne hwv]
        exact hu w hmem
    · exact hrest p hp

private lemma notMem_scope_miniBucketElimStep [DecidableEq V] (v : V)
    (parts : List (List (Finset V × ((V → ZMod 2) → ℝ))))
    (rest : List (Finset V × ((V → ZMod 2) → ℝ)))
    (hrest : ∀ p ∈ rest, v ∉ p.1) :
    ∀ p ∈ miniBucketElimStep v parts rest, v ∉ p.1 := by
  cases parts with
  | nil =>
    intro p hp
    simp only [miniBucketElimStep, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp
    · exact hrest p hp
  | cons b₀ bs =>
    intro p hp
    simp only [miniBucketElimStep, List.mem_cons, List.mem_append, List.mem_map] at hp
    rcases hp with rfl | ⟨b, _, rfl⟩ | hp
    · exact Finset.notMem_erase v _
    · exact Finset.notMem_erase v _
    · exact hrest p hp

private lemma restrictedPartition_le_miniBucketElimStep [Fintype V] [DecidableEq V]
    {v : V} {S : Finset V} (hvS : v ∉ S)
    {Φ : List (Finset V × ((V → ZMod 2) → ℝ))}
    (hnonneg : ∀ p ∈ Φ, ∀ u, 0 ≤ p.2 u)
    (hdep : ∀ p ∈ Φ, DependsOn p.2 (p.1 : Set V))
    (parts : List (List (Finset V × ((V → ZMod 2) → ℝ))))
    (hperm : parts.flatten.Perm (Φ.filter (fun p ↦ v ∈ p.1))) :
    restrictedPartition S Φ ≤
      restrictedPartition (insert v S)
        (miniBucketElimStep v parts (Φ.filter (fun p ↦ v ∉ p.1))) := by
  set rest := Φ.filter (fun p ↦ v ∉ p.1)
  have hrest_not : ∀ p ∈ rest, v ∉ p.1 := fun p hp ↦ by
    simpa [rest] using (List.mem_filter.mp hp).2
  have hrest_dep : ∀ p ∈ rest, DependsOn p.2 (p.1 : Set V) :=
    fun p hp ↦ hdep p (List.mem_filter.mp hp).1
  have hrest_nonneg : ∀ u : V → ZMod 2, 0 ≤ (rest.map fun p ↦ p.2 u).prod :=
    fun u ↦ List.prod_nonneg fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
      exact hnonneg p (List.mem_filter.mp hp).1 u
  rw [restrictedPartition,
    sum_restricted_split hvS (fun u ↦ (Φ.map fun p ↦ p.2 u).prod),
    restrictedPartition]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  split_ifs with hu
  · have huv0 : u v = 0 := hu v (Finset.mem_insert_self v S)
    have hupd0 : Function.update u v 0 = u := by rw [← huv0, Function.update_eq_self]
    have hrest1 := prod_map_update_of_notMem rest hrest_not hrest_dep u 1
    have hsplit0 := prod_filter_mul_prod_filter_not Φ (fun p ↦ decide (v ∈ p.1)) (fun p ↦ p.2 u)
    have hsplit1 := prod_filter_mul_prod_filter_not Φ (fun p ↦ decide (v ∈ p.1))
      (fun p ↦ p.2 (Function.update u v 1))
    have hfilt_not : Φ.filter (fun a ↦ !decide (v ∈ a.1)) = rest :=
      List.filter_congr fun p _ ↦ by simp
    rw [hfilt_not] at hsplit0 hsplit1
    have hperm_prod : ∀ u' : V → ZMod 2,
        ((Φ.filter (fun p ↦ v ∈ p.1)).map fun p ↦ p.2 u').prod =
          (parts.map fun b ↦ (b.map fun p ↦ p.2 u').prod).prod := by
      intro u'
      rw [(hperm.symm.map _).prod_eq, List.map_flatten, List.prod_flatten, List.map_map,
        Function.comp_def]
    cases parts with
    | nil =>
      have hfilt_nil : Φ.filter (fun p ↦ v ∈ p.1) = [] := (List.Perm.nil_eq hperm).symm
      have h0 : ((Φ.filter (fun p ↦ v ∈ p.1)).map fun p ↦ p.2 u).prod = 1 := by
        simp [hfilt_nil]
      have h1 :
          ((Φ.filter (fun p ↦ v ∈ p.1)).map fun p ↦ p.2 (Function.update u v 1)).prod = 1 := by
        simp [hfilt_nil]
      simp only [miniBucketElimStep, List.map_cons, List.prod_cons]
      rw [← hsplit0, ← hsplit1, h0, h1, hrest1]
      linarith
    | cons b₀ bs =>
      let g₀ : ZMod 2 → ℝ := fun x ↦ (b₀.map fun p ↦ p.2 (Function.update u v x)).prod
      let gs : List (ZMod 2 → ℝ) :=
        bs.map fun b x ↦ (b.map fun p ↦ p.2 (Function.update u v x)).prod
      have hg₀ : ∀ x, 0 ≤ g₀ x := fun x ↦ List.prod_nonneg fun y hy ↦ by
        rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
        have hp_filt : p ∈ Φ.filter (fun p ↦ v ∈ p.1) :=
          hperm.subset (List.mem_flatten.mpr ⟨b₀, by simp, hp⟩)
        exact hnonneg p (List.mem_filter.mp hp_filt).1 _
      have hgs : ∀ g ∈ gs, ∀ x, 0 ≤ g x := by
        intro g hg x
        rcases List.mem_map.mp hg with ⟨b, hb, rfl⟩
        exact List.prod_nonneg fun y hy ↦ by
          rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
          have hp_filt : p ∈ Φ.filter (fun p ↦ v ∈ p.1) :=
            hperm.subset (List.mem_flatten.mpr ⟨b, by simp [hb], hp⟩)
          exact hnonneg p (List.mem_filter.mp hp_filt).1 _
      have hineq := sum_prod_le_sum_mul_prod_max g₀ gs hg₀ hgs
      have hlhs : (∑ x : ZMod 2, g₀ x * (gs.map (fun g ↦ g x)).prod) *
            (rest.map fun p ↦ p.2 u).prod =
          (Φ.map fun p ↦ p.2 u).prod + (Φ.map fun p ↦ p.2 (Function.update u v 1)).prod := by
        rw [sum_zmodTwo]
        have h0_eq : g₀ 0 * (gs.map (fun g ↦ g (0 : ZMod 2))).prod =
            ((Φ.filter (fun p ↦ v ∈ p.1)).map fun p ↦ p.2 u).prod := by
          rw [hperm_prod u]
          simp only [g₀, gs, List.map_cons, List.prod_cons, List.map_map, Function.comp_def, hupd0]
        have h1_eq : g₀ 1 * (gs.map (fun g ↦ g (1 : ZMod 2))).prod =
            ((Φ.filter (fun p ↦ v ∈ p.1)).map fun p ↦ p.2 (Function.update u v 1)).prod := by
          rw [hperm_prod (Function.update u v 1)]
          simp only [g₀, gs, List.map_cons, List.prod_cons, List.map_map, Function.comp_def]
        rw [h0_eq, h1_eq, add_mul, hsplit0, ← hrest1, hsplit1]
      have hrhs : ((∑ x : ZMod 2, g₀ x) *
            (gs.map (fun g ↦ Finset.univ.sup' Finset.univ_nonempty g)).prod) *
            (rest.map fun p ↦ p.2 u).prod =
          ((miniBucketElimStep v (b₀ :: bs) rest).map fun p ↦ p.2 u).prod := by
        simp only [miniBucketElimStep, List.map_cons, List.prod_cons, List.map_append,
          List.prod_append, List.map_map, Function.comp_def, g₀, gs]
        ring
      rw [← hlhs, ← hrhs]
      exact mul_le_mul_of_nonneg_right hineq (hrest_nonneg u)
  · exact le_rfl

/-- **Single-step mini-bucket elimination upper bound**: for any nonnegative `DependsOn`
potentials `Φ` and any partition `parts` of the `v`-mentioning factors,
`2 * potentialsPartition Φ ≤ potentialsPartition (miniBucketElimStep v parts rest)`. -/
theorem potentialsPartition_le_miniBucketElimStep [Fintype V] [DecidableEq V] (v : V)
    {Φ : List (Finset V × ((V → ZMod 2) → ℝ))}
    (hnonneg : ∀ p ∈ Φ, ∀ u, 0 ≤ p.2 u)
    (hdep : ∀ p ∈ Φ, DependsOn p.2 (p.1 : Set V))
    (parts : List (List (Finset V × ((V → ZMod 2) → ℝ))))
    (hperm : parts.flatten.Perm (Φ.filter (fun p ↦ v ∈ p.1))) :
    2 * potentialsPartition Φ ≤
      potentialsPartition (miniBucketElimStep v parts (Φ.filter (fun p ↦ v ∉ p.1))) := by
  set rest := Φ.filter (fun p ↦ v ∉ p.1)
  have hdep_step : ∀ p ∈ miniBucketElimStep v parts rest, DependsOn p.2 (p.1 : Set V) :=
    dependsOn_miniBucketElimStep v parts rest
      (fun b hb p hp ↦
        hdep p (List.mem_filter.mp (hperm.subset (List.mem_flatten.mpr ⟨b, hb, hp⟩))).1)
      (fun p hp ↦ hdep p (List.mem_filter.mp hp).1)
  have hdisj : ∀ p ∈ miniBucketElimStep v parts rest, Disjoint p.1 ({v} : Finset V) :=
    fun p hp ↦ Finset.disjoint_singleton_right.mpr
      (notMem_scope_miniBucketElimStep v parts rest
        (fun q hq ↦ by simpa [rest] using (List.mem_filter.mp hq).2) p hp)
  rw [potentialsPartition_eq_two_pow_mul_restrictedPartition {v} hdep_step hdisj]
  simp only [Finset.card_singleton, pow_one]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← restrictedPartition_empty Φ, ← insert_empty_eq v]
  exact restrictedPartition_le_miniBucketElimStep (Finset.notMem_empty v) hnonneg hdep parts hperm

private lemma restrictedPartition_le_miniBucketElim_aux [Fintype V] [DecidableEq V]
    (split : V → List (Finset V × ((V → ZMod 2) → ℝ)) →
      List (List (Finset V × ((V → ZMod 2) → ℝ))))
    (hsplit : ∀ v bucket, (split v bucket).flatten.Perm bucket)
    (order : List V) (hnodup : order.Nodup) (S : Finset V)
    (hdisjOrder : ∀ v ∈ order, v ∉ S)
    (Φ : List (Finset V × ((V → ZMod 2) → ℝ)))
    (hnonneg : ∀ p ∈ Φ, ∀ u, 0 ≤ p.2 u)
    (hdep : ∀ p ∈ Φ, DependsOn p.2 (p.1 : Set V)) :
    restrictedPartition S Φ ≤
      restrictedPartition (S ∪ order.toFinset) (miniBucketElim split order Φ) := by
  induction order generalizing S Φ with
  | nil => simp [miniBucketElim]
  | cons v vs ih =>
    rw [List.nodup_cons] at hnodup
    have hvS : v ∉ S := hdisjOrder v (by simp)
    have hdisj_vs : ∀ w ∈ vs, w ∉ insert v S := by
      intro w hw
      rw [Finset.mem_insert]
      rintro (rfl | hwS)
      · exact hnodup.1 hw
      · exact hdisjOrder w (by simp [hw]) hwS
    have hunion : S ∪ (v :: vs).toFinset = insert v S ∪ vs.toFinset := by
      ext w
      simp [Finset.mem_insert]
    set bucket := Φ.filter (fun p ↦ v ∈ p.1)
    set rest := Φ.filter (fun p ↦ v ∉ p.1)
    have hperm := hsplit v bucket
    have hnonneg' : ∀ p ∈ miniBucketElimStep v (split v bucket) rest, ∀ u, 0 ≤ p.2 u :=
      nonneg_miniBucketElimStep v (split v bucket) rest
        (fun b hb p hp ↦
          hnonneg p (List.mem_filter.mp (hperm.subset (List.mem_flatten.mpr ⟨b, hb, hp⟩))).1)
        (fun p hp ↦ hnonneg p (List.mem_filter.mp hp).1)
    have hdep' : ∀ p ∈ miniBucketElimStep v (split v bucket) rest, DependsOn p.2 (p.1 : Set V) :=
      dependsOn_miniBucketElimStep v (split v bucket) rest
        (fun b hb p hp ↦
          hdep p (List.mem_filter.mp (hperm.subset (List.mem_flatten.mpr ⟨b, hb, hp⟩))).1)
        (fun p hp ↦ hdep p (List.mem_filter.mp hp).1)
    have hstep := restrictedPartition_le_miniBucketElimStep hvS hnonneg hdep (split v bucket) hperm
    have hrest_ih := ih hnodup.2 (insert v S) hdisj_vs
      (miniBucketElimStep v (split v bucket) rest) hnonneg' hdep'
    rw [miniBucketElim_cons, hunion]
    exact hstep.trans hrest_ih

/-- **Mini-Bucket Elimination Upper Bound**: for any pointwise nonnegative `DependsOn` potentials
`Φ`, any valid mini-bucket partitioning strategy `split`, and any duplicate-free variable ordering
`order` covering `V`, `potentialsPartition Φ` is bounded above by the product of the eliminated
constant factors evaluated at `0`. -/
theorem potentialsPartition_le_miniBucketElim [Fintype V] [DecidableEq V]
    (split : V → List (Finset V × ((V → ZMod 2) → ℝ)) →
      List (List (Finset V × ((V → ZMod 2) → ℝ))))
    (hsplit : ∀ v bucket, (split v bucket).flatten.Perm bucket)
    (order : List V) (hnodup : order.Nodup) (hcov : ∀ v, v ∈ order)
    (Φ : List (Finset V × ((V → ZMod 2) → ℝ)))
    (hnonneg : ∀ p ∈ Φ, ∀ u, 0 ≤ p.2 u)
    (hdep : ∀ p ∈ Φ, DependsOn p.2 (p.1 : Set V)) :
    potentialsPartition Φ ≤ ((miniBucketElim split order Φ).map fun p ↦ p.2 0).prod := by
  have huniv : ∅ ∪ order.toFinset = Finset.univ := by
    ext v
    simp [hcov v]
  rw [← restrictedPartition_empty Φ, ← restrictedPartition_univ (miniBucketElim split order Φ),
    ← huniv]
  exact restrictedPartition_le_miniBucketElim_aux split hsplit order hnodup ∅
    (fun _ _ ↦ Finset.notMem_empty _) Φ hnonneg hdep

/-- Singleton mini-bucket partitioning strategy (bound-1 MBE), placing each factor in its own
singleton mini-bucket. -/
def singletonMiniBuckets {V : Type*} :
    V → List (Finset V × ((V → ZMod 2) → ℝ)) →
      List (List (Finset V × ((V → ZMod 2) → ℝ))) :=
  fun _ bucket ↦ bucket.map fun p ↦ [p]

@[simp, grind =]
lemma singletonMiniBuckets_apply {V : Type*} (v : V)
    (bucket : List (Finset V × ((V → ZMod 2) → ℝ))) :
    singletonMiniBuckets v bucket = bucket.map fun p ↦ [p] :=
  rfl

/-- `singletonMiniBuckets` is a valid partition of every bucket. -/
lemma flatten_singletonMiniBuckets {V : Type*} (v : V)
    (bucket : List (Finset V × ((V → ZMod 2) → ℝ))) :
    (singletonMiniBuckets v bucket).flatten = bucket := by
  induction bucket with
  | nil => rfl
  | cons p bs ih =>
    rw [singletonMiniBuckets, List.map_cons, List.flatten_cons, List.singleton_append]
    exact congrArg (p :: ·) ih

end MiniBucketElimination

section FactorGraphBridgeAndWitnesses

/-- Convert a finite binary parity-check factor graph `(G, r, w)` into its list of scoped
potentials for bucket and mini-bucket elimination. -/
noncomputable def factorGraphPotentials {V F : Type*} [Fintype F]
    (G : FactorGraph V F) (r : F → ZMod 2) (w : ℝ) :
    List (Finset V × ((V → ZMod 2) → ℝ)) := by
  classical exact (Finset.univ : Finset F).toList.map fun a ↦
    (G.factorNbrs a, parityFactor G r w a)

@[simp, grind =]
lemma factorGraphPotentials_def {V F : Type*} [Fintype F]
    (G : FactorGraph V F) (r : F → ZMod 2) (w : ℝ) :
    factorGraphPotentials G r w =
      (Finset.univ : Finset F).toList.map fun a ↦
        (G.factorNbrs a, parityFactor G r w a) :=
  rfl

/-- `potentialsPartition` of `factorGraphPotentials G r w` equals `factorPartition` of `G`. -/
theorem potentialsPartition_factorGraphPotentials {V F : Type*} [Fintype V] [Fintype F]
    (G : FactorGraph V F) (r : F → ZMod 2) (w : ℝ) :
    potentialsPartition (factorGraphPotentials G r w) =
      factorPartition (fun _ ↦ ZMod 2) (parityFactor G r w) := by
  classical
  rw [potentialsPartition_def, factorPartition_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [factorGraphPotentials_def, Finset.prod_eq_multiset_prod, ← Finset.coe_toList,
    Multiset.map_coe, Multiset.prod_coe]
  simp [Function.comp_def]

/-- A concrete nontrivial list of scoped binary potentials on `Fin 3` (`Nontrivial (Fin 3)`):
a 2-factor chain coupling `{0, 1}` and `{1, 2}` with positive asymmetric weights. -/
def finThreeChainPotentials : List (Finset (Fin 3) × ((Fin 3 → ZMod 2) → ℝ)) :=
  [({0, 1}, fun u ↦ if u 0 + u 1 = 0 then 3 else 1),
   ({1, 2}, fun u ↦ if u 1 + u 2 = 0 then 2 else 1)]

/-- Every factor in `finThreeChainPotentials` depends only on its scope. -/
lemma dependsOn_finThreeChainPotentials :
    ∀ p ∈ finThreeChainPotentials, DependsOn p.2 (p.1 : Set (Fin 3)) := by
  intro p hp u₁ u₂ hu
  simp only [finThreeChainPotentials, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · have h0 : u₁ 0 = u₂ 0 := hu 0 (by simp)
    have h1 : u₁ 1 = u₂ 1 := hu 1 (by simp)
    simp [h0, h1]
  · have h1 : u₁ 1 = u₂ 1 := hu 1 (by simp)
    have h2 : u₁ 2 = u₂ 2 := hu 2 (by simp)
    simp [h1, h2]

/-- A concrete loopy triangle of scoped binary potentials on `Fin 3` (`{0, 1}`, `{1, 2}`,
`{0, 2}`) demonstrating exact bucket elimination and strict mini-bucket upper bounding. -/
def finThreeTrianglePotentials : List (Finset (Fin 3) × ((Fin 3 → ZMod 2) → ℝ)) :=
  [({0, 1}, fun u ↦ if u 0 = u 1 then 2 else 1),
   ({1, 2}, fun u ↦ if u 1 = u 2 then 2 else 1),
   ({0, 2}, fun u ↦ if u 0 = u 2 then 2 else 1)]

/-- Every factor in `finThreeTrianglePotentials` is nonnegative and depends only on its scope. -/
lemma nonneg_and_dependsOn_finThreeTrianglePotentials :
    (∀ p ∈ finThreeTrianglePotentials, ∀ u, 0 ≤ p.2 u) ∧
      (∀ p ∈ finThreeTrianglePotentials, DependsOn p.2 (p.1 : Set (Fin 3))) := by
  refine ⟨?_, ?_⟩
  · intro p hp u
    simp only [finThreeTrianglePotentials, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> dsimp only <;> split_ifs <;> norm_num
  · intro p hp u₁ u₂ hu
    simp only [finThreeTrianglePotentials, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · simp [hu 0 (by simp), hu 1 (by simp)]
    · simp [hu 1 (by simp), hu 2 (by simp)]
    · simp [hu 0 (by simp), hu 2 (by simp)]

/-- Concrete `[Nontrivial]` witness on `Fin 3` verifying exact bucket elimination on
`finThreeChainPotentials` and the mini-bucket upper bound on `finThreeTrianglePotentials`. -/
theorem exists_finThree_bucketElim_witnesses :
    Nontrivial (Fin 3) ∧
      (potentialsPartition finThreeChainPotentials =
        ((bucketElim [0, 1, 2] finThreeChainPotentials).map fun p ↦ p.2 0).prod) ∧
      (potentialsPartition finThreeTrianglePotentials ≤
        ((miniBucketElim singletonMiniBuckets [0, 1, 2] finThreeTrianglePotentials).map
          fun p ↦ p.2 0).prod) := by
  refine ⟨inferInstance,
    potentialsPartition_bucketElim [0, 1, 2] (by decide) (fun v ↦ by fin_cases v <;> decide)
      finThreeChainPotentials dependsOn_finThreeChainPotentials,
    potentialsPartition_le_miniBucketElim singletonMiniBuckets
      (fun v b ↦ (flatten_singletonMiniBuckets v b).symm ▸ List.Perm.refl b)
      [0, 1, 2] (by decide) (fun v ↦ by fin_cases v <;> decide)
      finThreeTrianglePotentials
      nonneg_and_dependsOn_finThreeTrianglePotentials.1
      nonneg_and_dependsOn_finThreeTrianglePotentials.2⟩

end FactorGraphBridgeAndWitnesses

end ProbabilityTheory
