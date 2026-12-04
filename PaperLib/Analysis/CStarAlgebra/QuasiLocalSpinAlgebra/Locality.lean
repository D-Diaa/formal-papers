module

public import PaperLib.Analysis.CStarAlgebra.QuasiLocalSpinAlgebra.TracialState
public import Mathlib.Analysis.CStarAlgebra.Hom

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.NoncommProd
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Metric Lattice Neighborhoods, Universal Property, Reindexing, and Shifts

This module develops metric neighborhoods, bounded local dimensions, the universal property of
`CStarAlgebra.QuasiLocalSiteAlgebra` for families of pairwise commuting single-site
$*$-homomorphisms, site-reindexing $*$-isomorphisms, and the $\mathbb{Z}$-lattice translation
automorphism.

## Main declarations

- `CStarAlgebra.ballNeighborhood`, `CStarAlgebra.intFinsetBall`,
  `CStarAlgebra.HasBoundedLocalDim`: metric neighborhoods, integer intervals, and bounded local
  dimensions.
- `CStarAlgebra.starAlgHom_ext_siteEmbed`, `CStarAlgebra.liftQuasiLocalSites`,
  `CStarAlgebra.singleToFinsetMat`, `CStarAlgebra.starSubalgebra_map_localSubalgebra_of_equiv`,
  `CStarAlgebra.siteEmbedOfInjective`: universal property and site-embedding infrastructure.
- `CStarAlgebra.reindexSpinEquiv`, `CStarAlgebra.spinShiftEquiv`: site-reindexing $*$-isomorphisms
  and the $\mathbb{Z}$-lattice shift $\sigma_{d_0}^k(\mathcal{A}_n) = \mathcal{A}_{n-k}$.

All declarations in this module are proved under standard Lean axioms.
-/

public section

open scoped ComplexOrder Matrix TensorProduct

namespace CStarAlgebra

/-! ### 1. Metric Lattice Neighborhoods & Bounded Local Dimensions -/

section Neighborhoods

/-- Closed metric `r`-neighborhood of a subset `X` of a lattice `Γ`. -/
def ballNeighborhood {Γ : Type*} [Dist Γ] (X : Set Γ) (r : ℝ) : Set Γ :=
  {n : Γ | ∃ x ∈ X, dist x n ≤ r}

/-- Defining formula for `CStarAlgebra.ballNeighborhood`. -/
theorem ballNeighborhood_def {Γ : Type*} [Dist Γ] (X : Set Γ) (r : ℝ) :
    ballNeighborhood X r = {n : Γ | ∃ x ∈ X, dist x n ≤ r} := (rfl)

/-- Membership criterion for `CStarAlgebra.ballNeighborhood`. -/
@[simp]
theorem mem_ballNeighborhood {Γ : Type*} [Dist Γ] {X : Set Γ} {r : ℝ} {n : Γ} :
    n ∈ ballNeighborhood X r ↔ ∃ x ∈ X, dist x n ≤ r := Iff.rfl

/-- `CStarAlgebra.ballNeighborhood` is monotone in the subset argument. -/
theorem ballNeighborhood_mono_left {Γ : Type*} [Dist Γ] {X Y : Set Γ} (h : X ⊆ Y) (r : ℝ) :
    ballNeighborhood X r ⊆ ballNeighborhood Y r := fun _ ⟨x, hx, hxr⟩ ↦ ⟨x, h hx, hxr⟩

/-- `CStarAlgebra.ballNeighborhood` is monotone in the radius argument. -/
theorem ballNeighborhood_mono_right {Γ : Type*} [Dist Γ] (X : Set Γ) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    ballNeighborhood X r₁ ⊆ ballNeighborhood X r₂ := fun _ ⟨x, hx, hxr⟩ ↦ ⟨x, hx, hxr.trans h⟩

/-- The `r`-neighborhood of the empty set is empty. -/
@[simp]
theorem ballNeighborhood_empty {Γ : Type*} [Dist Γ] (r : ℝ) :
    ballNeighborhood (∅ : Set Γ) r = ∅ := by ext n; simp

/-- `CStarAlgebra.ballNeighborhood` distributes over binary unions. -/
theorem ballNeighborhood_union {Γ : Type*} [Dist Γ] (X Y : Set Γ) (r : ℝ) :
    ballNeighborhood (X ∪ Y) r = ballNeighborhood X r ∪ ballNeighborhood Y r := by
  ext n; simp only [mem_ballNeighborhood, Set.mem_union]
  exact ⟨fun ⟨x, hx, h⟩ ↦ hx.elim (fun h1 ↦ Or.inl ⟨x, h1, h⟩) (fun h2 ↦ Or.inr ⟨x, h2, h⟩),
    fun h ↦ h.elim (fun ⟨x, h1, hr⟩ ↦ ⟨x, Or.inl h1, hr⟩) (fun ⟨x, h2, hr⟩ ↦ ⟨x, Or.inr h2, hr⟩)⟩

/-- Any subset is contained in its `r`-neighborhood for `0 ≤ r`. -/
theorem subset_ballNeighborhood {Γ : Type*} [PseudoMetricSpace Γ] (X : Set Γ) {r : ℝ}
    (hr : 0 ≤ r) : X ⊆ ballNeighborhood X r :=
  fun x hx ↦ ⟨x, hx, by simpa [dist_self] using hr⟩

/-- Iterated metric neighborhoods satisfy the triangle-inequality inclusion. -/
theorem ballNeighborhood_ballNeighborhood {Γ : Type*} [PseudoMetricSpace Γ] (X : Set Γ)
    (r₁ r₂ : ℝ) :
    ballNeighborhood (ballNeighborhood X r₁) r₂ ⊆ ballNeighborhood X (r₁ + r₂) :=
  fun _ ⟨y, ⟨x, hx, hxy⟩, hyn⟩ ↦ ⟨x, hx, (dist_triangle x y _).trans (add_le_add hxy hyn)⟩

private lemma int_dist_le_iff (x n : ℤ) {r : ℝ} :
    dist x n ≤ r ↔ (x : ℝ) - n ≤ r ∧ (n : ℝ) - x ≤ r := by
  rw [Int.dist_eq, abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩⟩

private lemma int_dist_le_floor_iff (x n : ℤ) {r : ℝ} :
    dist x n ≤ r ↔ x - n ≤ ⌊r⌋ ∧ n - x ≤ ⌊r⌋ := by
  rw [int_dist_le_iff, Int.le_floor, Int.le_floor]; push_cast; rfl

/-- Metric `r`-neighborhood of a lower ray `Set.Iic n` in `ℤ`. -/
theorem ballNeighborhood_int_Iic (n : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    ballNeighborhood (Set.Iic n) r = Set.Iic (n + ⌊r⌋) := by
  have hfl : 0 ≤ ⌊r⌋ := Int.floor_nonneg.mpr hr
  ext m; simp only [mem_ballNeighborhood, Set.mem_Iic, int_dist_le_floor_iff]
  refine ⟨fun ⟨x, hxn, _, hmx⟩ ↦ by omega, fun hm ↦ ?_⟩
  exact ⟨min m n, min_le_right _ _, by omega, by omega⟩

/-- Metric `r`-neighborhood of an upper ray `Set.Ici n` in `ℤ`. -/
theorem ballNeighborhood_int_Ici (n : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    ballNeighborhood (Set.Ici n) r = Set.Ici (n - ⌊r⌋) := by
  have hfl : 0 ≤ ⌊r⌋ := Int.floor_nonneg.mpr hr
  ext m; simp only [mem_ballNeighborhood, Set.mem_Ici, int_dist_le_floor_iff]
  refine ⟨fun ⟨x, hnx, hxm, _⟩ ↦ by omega, fun hm ↦ ?_⟩
  exact ⟨max m n, le_max_right _ _, by omega, by omega⟩

/-- Metric `r`-neighborhood of a nonempty closed interval `Set.Icc a b` in `ℤ`. -/
theorem ballNeighborhood_int_Icc {a b : ℤ} (hab : a ≤ b) {r : ℝ} (hr : 0 ≤ r) :
    ballNeighborhood (Set.Icc a b) r = Set.Icc (a - ⌊r⌋) (b + ⌊r⌋) := by
  have hfl : 0 ≤ ⌊r⌋ := Int.floor_nonneg.mpr hr
  ext m; simp only [mem_ballNeighborhood, Set.mem_Icc, int_dist_le_floor_iff]
  refine ⟨fun ⟨x, ⟨_, _⟩, _, _⟩ ↦ by omega, fun ⟨_, _⟩ ↦ ?_⟩
  exact ⟨max a (min m b), ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩, by omega, by omega⟩

/-- Metric `r`-neighborhood of `Set.univ` in `ℤ` for `0 ≤ r`. -/
theorem ballNeighborhood_int_univ {r : ℝ} (hr : 0 ≤ r) :
    ballNeighborhood (Set.univ : Set ℤ) r = Set.univ :=
  Set.eq_univ_of_univ_subset (subset_ballNeighborhood Set.univ hr)

/-- Metric `r`-neighborhood of a singleton `{n}` in `ℤ` for `0 ≤ r`. -/
theorem ballNeighborhood_singleton_int (n : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    ballNeighborhood ({n} : Set ℤ) r = Set.Icc (n - ⌊r⌋) (n + ⌊r⌋) := by
  have hfl : 0 ≤ ⌊r⌋ := Int.floor_nonneg.mpr hr
  ext m
  simp only [mem_ballNeighborhood, Set.mem_singleton_iff, Set.mem_Icc, int_dist_le_floor_iff]
  refine ⟨fun ⟨x, hx, h1, h2⟩ ↦ by subst hx; omega, fun ⟨h1, h2⟩ ↦ ⟨n, rfl, by omega, by omega⟩⟩

/-- Finite integer `r`-ball around a finite subset `J : Finset ℤ`. -/
def intFinsetBall (J : Finset ℤ) (r : ℤ) : Finset ℤ :=
  J.biUnion fun x ↦ Finset.Icc (x - r) (x + r)

/-- Defining formula for `CStarAlgebra.intFinsetBall`. -/
theorem intFinsetBall_def (J : Finset ℤ) (r : ℤ) :
    intFinsetBall J r = J.biUnion fun x ↦ Finset.Icc (x - r) (x + r) := (rfl)

/-- Membership criterion for `CStarAlgebra.intFinsetBall`. -/
@[simp]
theorem mem_intFinsetBall {J : Finset ℤ} {r n : ℤ} :
    n ∈ intFinsetBall J r ↔ ∃ x ∈ J, x - r ≤ n ∧ n ≤ x + r := by
  simp only [intFinsetBall_def, Finset.mem_biUnion, Finset.mem_Icc]

/-- For `0 ≤ r`, `intFinsetBall J r` coincides as a set with `ballNeighborhood (J : Set ℤ) r`. -/
theorem coe_intFinsetBall (J : Finset ℤ) {r : ℤ} (_hr : 0 ≤ r) :
    (intFinsetBall J r : Set ℤ) = ballNeighborhood (J : Set ℤ) (r : ℝ) := by
  ext n; simp only [Finset.mem_coe, mem_intFinsetBall, mem_ballNeighborhood, int_dist_le_floor_iff,
    Int.floor_intCast]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦ by omega

/-- Predicate asserting that local on-site Hilbert-space dimensions `d : Γ → ℕ+` are uniformly
bounded across the lattice. -/
def HasBoundedLocalDim {Γ : Type*} (d : Γ → ℕ+) : Prop :=
  ∃ D : ℕ, ∀ i : Γ, (d i : ℕ) ≤ D

/-- Defining formula for `CStarAlgebra.HasBoundedLocalDim`. -/
theorem hasBoundedLocalDim_def {Γ : Type*} (d : Γ → ℕ+) :
    HasBoundedLocalDim d = ∃ D : ℕ, ∀ i : Γ, (d i : ℕ) ≤ D := (rfl)

/-- Characterization of `CStarAlgebra.HasBoundedLocalDim`. -/
@[simp]
theorem hasBoundedLocalDim_iff {Γ : Type*} (d : Γ → ℕ+) :
    HasBoundedLocalDim d ↔ ∃ D : ℕ, ∀ i : Γ, (d i : ℕ) ≤ D := Iff.rfl

end Neighborhoods

/-! ### 2. Universal Property & Site Embeddings -/

section UniversalProperty

/-- Unital $*$-algebra homomorphisms out of `QuasiLocalSiteAlgebra d` into a $C^*$-algebra `B`
are uniquely determined by their restrictions to the single-site embeddings `siteEmbed d i`. -/
theorem starAlgHom_ext_siteEmbed {Γ : Type*} {d : Γ → ℕ+} {B : Type*} [CStarAlgebra B]
    {f g : QuasiLocalSiteAlgebra d →⋆ₐ[ℂ] B}
    (h : ∀ i a, f (siteEmbed d i a) = g (siteEmbed d i a)) : f = g := by
  let S : StarSubalgebra ℂ (QuasiLocalSiteAlgebra d) :=
    { carrier := {x | f x = g x}
      mul_mem' := fun {a b} ha hb ↦ by change f (a * b) = g (a * b); rw [map_mul, map_mul, ha, hb]
      one_mem' := by change f 1 = g 1; rw [map_one, map_one]
      add_mem' := fun {a b} ha hb ↦ by change f (a + b) = g (a + b); rw [map_add, map_add, ha, hb]
      zero_mem' := by change f 0 = g 0; rw [map_zero, map_zero]
      algebraMap_mem' := fun c ↦ by
        change f (algebraMap ℂ _ c) = g (algebraMap ℂ _ c)
        rw [AlgHomClass.commutes, AlgHomClass.commutes]
      star_mem' := fun {a} ha ↦ by change f (star a) = g (star a); rw [map_star, map_star, ha] }
  have hle : localSubalgebra d Set.univ ≤ S := by
    rw [localSubalgebra_def]
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le fun y hy ↦ ?_)
      (isClosed_eq (map_continuous f) (map_continuous g))
    simp only [Set.mem_iUnion, Set.mem_range, exists_prop] at hy
    obtain ⟨i, _, a, rfl⟩ := hy; exact h i a
  rw [localSubalgebra_univ] at hle; ext x; exact hle StarSubalgebra.mem_top

private lemma pairwise_commute_update {ι B : Type*} [DecidableEq ι] [Monoid B]
    {s : Finset ι} {f : ι → B} (comm : (s : Set ι).Pairwise (Function.onFun Commute f))
    {i : ι} {w : B} (hw : ∀ j ∈ s.erase i, Commute w (f j)) :
    (s : Set ι).Pairwise (Function.onFun Commute (Function.update f i w)) := by
  intro a ha b hb hab
  change Commute (Function.update f i w a) (Function.update f i w b)
  by_cases hai : a = i
  · subst hai; rw [Function.update_self, Function.update_of_ne hab.symm]
    exact hw b (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
  · by_cases hbi : b = i
    · subst hbi; rw [Function.update_of_ne hai, Function.update_self]
      exact (hw a (Finset.mem_erase.mpr ⟨hai, ha⟩)).symm
    · rw [Function.update_of_ne hai, Function.update_of_ne hbi]; exact comm ha hb hab

private lemma noncommProd_update_erase {ι B : Type*} [DecidableEq ι] [Monoid B]
    (s : Finset ι) (f : ι → B) (comm : (s : Set ι).Pairwise (Function.onFun Commute f))
    (i : ι) (hi : i ∈ s) (w : B) (hw : ∀ j ∈ s.erase i, Commute w (f j)) :
    s.noncommProd (Function.update f i w) (pairwise_commute_update comm hw) =
      w * (s.erase i).noncommProd f (comm.mono fun _ hj ↦ Finset.mem_of_mem_erase hj) := by
  have hins : insert i (s.erase i) = s := Finset.insert_erase hi
  have hc : (↑(insert i (s.erase i)) : Set ι).Pairwise
      (Function.onFun Commute (Function.update f i w)) := by
    rw [hins]; exact pairwise_commute_update comm hw
  have h1 : s.noncommProd (Function.update f i w) (pairwise_commute_update comm hw) =
      (insert i (s.erase i)).noncommProd (Function.update f i w) hc :=
    Finset.noncommProd_congr hins.symm (fun _ _ ↦ rfl) _
  refine h1.trans
    ((Finset.noncommProd_insert_of_notMem _ _ _ hc (Finset.notMem_erase i s)).trans ?_)
  rw [Function.update_self]; congr 1
  exact Finset.noncommProd_congr rfl (fun j hj ↦
    Function.update_of_ne (Finset.ne_of_mem_erase hj) w f) _

private lemma pairwise_commute_star {ι B : Type*} [Monoid B] [StarMul B]
    {s : Set ι} {f : ι → B} (comm : s.Pairwise (Function.onFun Commute f)) :
    s.Pairwise (Function.onFun Commute fun i ↦ star (f i)) := fun ⦃a⦄ ha ⦃b⦄ hb hab ↦ by
  change Commute (star (f a)) (star (f b))
  rw [Commute, SemiconjBy, ← star_mul, ← star_mul, (comm ha hb hab).eq]

private lemma star_noncommProd {ι B : Type*} [Monoid B] [StarMul B]
    (s : Finset ι) (f : ι → B) (comm : (s : Set ι).Pairwise (Function.onFun Commute f)) :
    star (s.noncommProd f comm) =
      s.noncommProd (fun i ↦ star (f i)) (pairwise_commute_star comm) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.noncommProd_empty, star_one]
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a f comm ha,
      Finset.noncommProd_insert_of_notMem' s a (fun i ↦ star (f i))
        (pairwise_commute_star comm) ha, star_mul]
    congr 1; exact ih (comm.mono (Finset.subset_insert a s))

private lemma noncommProd_sites_update {Γ : Type*} {d : Γ → ℕ+} {B : Type*}
    [CStarAlgebra B] (g : ∀ i : Γ, LocalSpinMat d i →⋆ₐ[ℂ] B)
    (hcomm : ∀ {i j : Γ}, i ≠ j → ∀ a b, Commute (g i a) (g j b))
    (J : Finset Γ) [DecidableEq J] (m : ∀ i : J, LocalSpinMat d i) (i : J)
    (w : LocalSpinMat d i) :
    Finset.univ.noncommProd (fun j : J ↦ g j.1 (Function.update m i w j))
        (fun ⦃_⦄ _ ⦃_⦄ _ hab ↦ hcomm (Subtype.coe_ne_coe.mpr hab) _ _) =
      g i.1 w * (Finset.univ.erase i).noncommProd (fun j : J ↦ g j.1 (m j))
        (fun ⦃_⦄ _ ⦃_⦄ _ hab ↦ hcomm (Subtype.coe_ne_coe.mpr hab) _ _) := by
  have hf : (fun j : J ↦ g j.1 (Function.update m i w j)) =
      Function.update (fun j : J ↦ g j.1 (m j)) i (g i.1 w) := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  exact (Finset.noncommProd_congr rfl (fun j _ ↦ congrFun hf j) _).trans
    (noncommProd_update_erase Finset.univ (fun j : J ↦ g j.1 (m j))
      (fun ⦃_⦄ _ ⦃_⦄ _ hab ↦ hcomm (Subtype.coe_ne_coe.mpr hab) _ _) i (Finset.mem_univ i)
      (g i.1 w) (fun j hj ↦ hcomm (Subtype.coe_ne_coe.mpr (Finset.ne_of_mem_erase hj).symm) _ _))

private noncomputable def liftFinsetSites {Γ : Type*} {d : Γ → ℕ+} {B : Type*} [CStarAlgebra B]
    (g : ∀ i : Γ, LocalSpinMat d i →⋆ₐ[ℂ] B)
    (hcomm : ∀ {i j : Γ}, i ≠ j → ∀ a b, Commute (g i a) (g j b))
    (J : Finset Γ) : (⨂[ℂ] i : J, LocalSpinMat d i) →ₐ[ℂ] B := by
  classical
  let ml : MultilinearMap (RingHom.id ℂ) (fun i : J ↦ LocalSpinMat d i) B :=
    { toFun := fun A ↦ Finset.univ.noncommProd (fun i : J ↦ g i.1 (A i))
        (fun ⦃_⦄ _ ⦃_⦄ _ hij ↦ hcomm (Subtype.coe_ne_coe.mpr hij) _ _)
      map_update_add' := fun m i u v ↦ by
        have h1 := noncommProd_sites_update g hcomm J m i (u + v)
        rw [map_add, add_mul] at h1
        exact h1.trans (congrArg₂ (· + ·)
          (noncommProd_sites_update g hcomm J m i u).symm
          (noncommProd_sites_update g hcomm J m i v).symm)
      map_update_smul' := fun m i c u ↦ by
        have h1 := noncommProd_sites_update g hcomm J m i (c • u)
        rw [map_smul, smul_mul_assoc] at h1
        exact h1.trans (congrArg (c • ·) (noncommProd_sites_update g hcomm J m i u).symm) }
  exact PiTensorProduct.liftAlgHom ml
    (by
      dsimp only [ml, MultilinearMap.coe_mk]
      exact (Finset.noncommProd_congr rfl (fun i _ ↦ map_one (g i.1)) _).trans
        ((Finset.noncommProd_eq_pow_card Finset.univ (fun _ : J ↦ (1 : B)) _ 1
          (fun _ _ ↦ rfl)).trans (one_pow _)))
    (fun A B' ↦ by
      dsimp only [ml, MultilinearMap.coe_mk]
      let hc : ∀ X : ∀ i : J, LocalSpinMat d i,
          (↑(Finset.univ : Finset J) : Set J).Pairwise
            (Function.onFun Commute fun i : J ↦ g i.1 (X i)) :=
        fun X ⦃_⦄ _ ⦃_⦄ _ hij ↦ hcomm (Subtype.coe_ne_coe.mpr hij) _ _
      have hcBA : (↑(Finset.univ : Finset J) : Set J).Pairwise
          (fun x y : J ↦ Commute (g x.1 (B' x)) (g y.1 (A y))) :=
        fun ⦃_⦄ _ ⦃_⦄ _ hij ↦ hcomm (Subtype.coe_ne_coe.mpr hij) _ _
      exact (Finset.noncommProd_congr rfl (fun i _ ↦ map_mul (g i.1) (A i) (B' i)) _).trans
        (Finset.noncommProd_mul_distrib (fun i : J ↦ g i.1 (A i)) (fun i : J ↦ g i.1 (B' i))
          (hc A) (hc B') hcBA))

private lemma liftFinsetSites_tprod {Γ : Type*} {d : Γ → ℕ+} {B : Type*} [CStarAlgebra B]
    (g : ∀ i : Γ, LocalSpinMat d i →⋆ₐ[ℂ] B)
    (hcomm : ∀ {i j : Γ}, i ≠ j → ∀ a b, Commute (g i a) (g j b))
    (J : Finset Γ) (A : ∀ i : J, LocalSpinMat d i) :
    liftFinsetSites g hcomm J (PiTensorProduct.tprod ℂ A) =
      Finset.univ.noncommProd (fun i : J ↦ g i.1 (A i))
        (fun ⦃_⦄ _ ⦃_⦄ _ hij ↦ hcomm (Subtype.coe_ne_coe.mpr hij) _ _) := by
  unfold liftFinsetSites
  rw [PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod]
  rfl

private lemma liftFinsetSites_singleAlgHom {Γ : Type*} [DecidableEq Γ] {d : Γ → ℕ+} {B : Type*}
    [CStarAlgebra B] (g : ∀ i : Γ, LocalSpinMat d i →⋆ₐ[ℂ] B)
    (hcomm : ∀ {i j : Γ}, i ≠ j → ∀ a b, Commute (g i a) (g j b))
    (J : Finset Γ) (i : J) (a : LocalSpinMat d i) :
    liftFinsetSites g hcomm J (PiTensorProduct.singleAlgHom i a) = g i.1 a := by
  have hsingle : PiTensorProduct.singleAlgHom (R := ℂ)
      (A := fun j : J ↦ LocalSpinMat d j) i a =
      PiTensorProduct.tprod ℂ (Function.update (fun j : J ↦ (1 : LocalSpinMat d j)) i a) := by
    congr 1
  rw [hsingle, liftFinsetSites_tprod, noncommProd_sites_update]
  have h1 : (Finset.univ.erase i).noncommProd (fun j : J ↦ g j.1 (1 : LocalSpinMat d j))
      (fun ⦃_⦄ _ ⦃_⦄ _ hxy ↦ hcomm (Subtype.coe_ne_coe.mpr hxy) _ _) = 1 :=
    (Finset.noncommProd_eq_pow_card (Finset.univ.erase i) _ _ 1
      (fun j _ ↦ map_one (g j.1))).trans (one_pow _)
  rw [h1, mul_one]

private lemma liftFinsetSites_finsetTransition {Γ : Type*} {d : Γ → ℕ+} {B : Type*}
    [CStarAlgebra B] (g : ∀ i : Γ, LocalSpinMat d i →⋆ₐ[ℂ] B)
    (hcomm : ∀ {i j : Γ}, i ≠ j → ∀ a b, Commute (g i a) (g j b))
    {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂) :
    (liftFinsetSites g hcomm J₂).comp
      (PaperLib.PiTensorProduct.finsetTransition ℂ (LocalSpinMat d) h) =
      liftFinsetSites g hcomm J₁ := by
  classical
  ext i a
  simp only [AlgHom.comp_apply, PaperLib.PiTensorProduct.finsetTransition_singleAlgHom,
    liftFinsetSites_singleAlgHom]

private lemma finsetMatrixEquiv_tprod_star {Γ : Type*} [DecidableEq Γ] (d : Γ → ℕ+)
    (J : Finset Γ) (A : ∀ i : J, LocalSpinMat d i) :
    finsetMatrixEquiv d J (PiTensorProduct.tprod ℂ fun i ↦ star (A i)) =
      star (finsetMatrixEquiv d J (PiTensorProduct.tprod ℂ A)) := by
  refine CStarMatrix.ext fun σ τ ↦ ?_
  rw [CStarMatrix.star_apply, finsetMatrixEquiv_def, finsetMatrixEquiv_def]
  change (∏ i : J, (star (A i)) (σ i) (τ i)) = (starRingEnd ℂ) (∏ i : J, A i (τ i) (σ i))
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ CStarMatrix.star_apply

private lemma strictStar_ofFinset_tprod {Γ : Type*} (d : Γ → ℕ+) (J : Finset Γ)
    (A : ∀ i : J, LocalSpinMat d i) :
    @star (StrictSpinAlgebra d) _ (PaperLib.InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J
        (PiTensorProduct.tprod ℂ A)) =
      PaperLib.InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J
        (PiTensorProduct.tprod ℂ fun i ↦ star (A i)) := by
  classical
  rw [← strictOfFinset_finsetMatrixEquiv d J, ← map_star, ← strictOfFinset_finsetMatrixEquiv d J,
    finsetMatrixEquiv_tprod_star]

private noncomputable def liftStrictSites {Γ : Type*} (d : Γ → ℕ+) {B : Type*} [CStarAlgebra B]
    (g : ∀ i : Γ, LocalSpinMat d i →⋆ₐ[ℂ] B)
    (hcomm : ∀ {i j : Γ}, i ≠ j → ∀ a b, Commute (g i a) (g j b)) :
    StrictSpinAlgebra d →⋆ₐ[ℂ] B where
  toAlgHom := PaperLib.InfiniteTensorAlgebra.lift ℂ (LocalSpinMat d) (liftFinsetSites g hcomm)
    (fun h ↦ liftFinsetSites_finsetTransition g hcomm h)
  map_star' z := by
    classical
    let F : StrictSpinAlgebra d →ₐ[ℂ] B :=
      PaperLib.InfiniteTensorAlgebra.lift ℂ (LocalSpinMat d) (liftFinsetSites g hcomm)
        (fun h ↦ liftFinsetSites_finsetTransition g hcomm h)
    change F (star z) = star (F z)
    refine PaperLib.InfiniteTensorAlgebra.induction_on ℂ (LocalSpinMat d)
      (C := fun w : StrictSpinAlgebra d ↦ F (star w) = star (F w)) z fun J x ↦ ?_
    let ofJ : (⨂[ℂ] i : J, LocalSpinMat d i) →ₐ[ℂ] StrictSpinAlgebra d :=
      PaperLib.InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J
    change F (star (ofJ x)) = star (F (ofJ x))
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c A =>
      rw [map_smul, star_smul, map_smul, map_smul, star_smul]
      congr 1
      have h1 : star (ofJ (PiTensorProduct.tprod ℂ A)) =
          ofJ (PiTensorProduct.tprod ℂ fun i ↦ star (A i)) := strictStar_ofFinset_tprod d J A
      have h2 : F (ofJ (PiTensorProduct.tprod ℂ fun i ↦ star (A i))) =
          liftFinsetSites g hcomm J (PiTensorProduct.tprod ℂ fun i ↦ star (A i)) :=
        PaperLib.InfiniteTensorAlgebra.lift_ofFinset _ _ _ _ _ _
      have h3 : F (ofJ (PiTensorProduct.tprod ℂ A)) =
          liftFinsetSites g hcomm J (PiTensorProduct.tprod ℂ A) :=
        PaperLib.InfiniteTensorAlgebra.lift_ofFinset _ _ _ _ _ _
      rw [h1, h2, h3, liftFinsetSites_tprod, liftFinsetSites_tprod]
      exact (Finset.noncommProd_congr rfl (fun i _ ↦ map_star (g i.1) (A i)) _).trans
        (star_noncommProd Finset.univ (fun i : J ↦ g i.1 (A i)) _).symm
    | add x y hx hy => rw [map_add, star_add, map_add, map_add, star_add, hx, hy]

private lemma liftStrictSites_strictSingle {Γ : Type*} (d : Γ → ℕ+) {B : Type*} [CStarAlgebra B]
    (g : ∀ i : Γ, LocalSpinMat d i →⋆ₐ[ℂ] B)
    (hcomm : ∀ {i j : Γ}, i ≠ j → ∀ a b, Commute (g i a) (g j b))
    (i : Γ) (a : LocalSpinMat d i) :
    liftStrictSites d g hcomm (strictSingle d i a) = g i a := by
  classical
  have hi : i ∈ ({i} : Finset Γ) := Finset.mem_singleton_self i
  rw [strictSingle_apply,
    ← PaperLib.InfiniteTensorAlgebra.ofFinset_singleAlgHom ℂ (LocalSpinMat d) hi]
  exact liftFinsetSites_singleAlgHom g hcomm {i} ⟨i, hi⟩ a

private lemma liftStrictSites_norm_le {Γ : Type*} (d : Γ → ℕ+) {B : Type*} [CStarAlgebra B]
    (g : ∀ i : Γ, LocalSpinMat d i →⋆ₐ[ℂ] B)
    (hcomm : ∀ {i j : Γ}, i ≠ j → ∀ a b, Commute (g i a) (g j b))
    (z : StrictSpinAlgebra d) :
    ‖liftStrictSites d g hcomm z‖ ≤ 1 * ‖(strictEmbed d).toAlgHom.toLinearMap z‖ := by
  classical
  refine strictSpinAlgebra_induction_on d
    (C := fun y ↦ ‖liftStrictSites d g hcomm y‖ ≤ 1 * ‖(strictEmbed d).toAlgHom.toLinearMap y‖)
    z fun J M ↦ ?_
  rw [one_mul]
  change ‖((liftStrictSites d g hcomm).comp (strictOfFinset d J)) M‖ ≤
    ‖strictEmbed d (strictOfFinset d J M)‖
  rw [norm_strictEmbed, norm_strictOfFinset]
  exact NonUnitalStarAlgHom.norm_apply_le ((liftStrictSites d g hcomm).comp (strictOfFinset d J)) M

/-- Universal unital $*$-algebra homomorphism out of `QuasiLocalSiteAlgebra d` induced by a family
of pairwise commuting single-site unital $*$-algebra homomorphisms
`g i : LocalSpinMat d i →⋆ₐ[ℂ] B`. -/
noncomputable def liftQuasiLocalSites {Γ : Type*} (d : Γ → ℕ+) {B : Type*} [CStarAlgebra B]
    (g : ∀ i : Γ, LocalSpinMat d i →⋆ₐ[ℂ] B)
    (hcomm : ∀ {i j : Γ}, i ≠ j → ∀ a b, Commute (g i a) (g j b)) :
    QuasiLocalSiteAlgebra d →⋆ₐ[ℂ] B :=
  let F := liftStrictSites d g hcomm
  let fCLM : QuasiLocalSiteAlgebra d →L[ℂ] B :=
    F.toAlgHom.toLinearMap.extendOfNorm (strictEmbed d).toAlgHom.toLinearMap
  have hfeq (z : StrictSpinAlgebra d) : fCLM (strictEmbed d z) = F z :=
    LinearMap.extendOfNorm_eq (denseRange_strictEmbed d) ⟨1, liftStrictSites_norm_le d g hcomm⟩ z
  { toFun := fCLM
    map_one' := by rw [← map_one (strictEmbed d), hfeq, map_one]
    map_mul' := fun x y ↦ by
      refine quasiLocalSiteAlgebra_induction_on d (C := fun a ↦ fCLM (a * y) = fCLM a * fCLM y) x
        (isClosed_eq (fCLM.continuous.comp (continuous_id.mul continuous_const))
          (fCLM.continuous.mul continuous_const)) fun z₁ ↦ ?_
      refine quasiLocalSiteAlgebra_induction_on d
        (C := fun b ↦ fCLM (strictEmbed d z₁ * b) = fCLM (strictEmbed d z₁) * fCLM b) y
        (isClosed_eq (fCLM.continuous.comp (continuous_const.mul continuous_id))
          (continuous_const.mul fCLM.continuous)) fun z₂ ↦ ?_
      rw [← map_mul (strictEmbed d), hfeq, hfeq, hfeq, map_mul]
    map_zero' := map_zero fCLM
    map_add' := map_add fCLM
    commutes' := fun c ↦ by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, ← map_one (strictEmbed d), hfeq, map_one,
        ← Algebra.algebraMap_eq_smul_one]
    map_star' := fun x ↦ by
      refine quasiLocalSiteAlgebra_induction_on d (C := fun a ↦ fCLM (star a) = star (fCLM a)) x
        (isClosed_eq (fCLM.continuous.comp continuous_star) (continuous_star.comp fCLM.continuous))
        fun z ↦ ?_
      rw [← map_star (strictEmbed d), hfeq, hfeq, map_star] }

/-- Action of `CStarAlgebra.liftQuasiLocalSites` on single-site embeddings `siteEmbed d i`. -/
@[simp]
theorem liftQuasiLocalSites_siteEmbed {Γ : Type*} (d : Γ → ℕ+) {B : Type*} [CStarAlgebra B]
    (g : ∀ i : Γ, LocalSpinMat d i →⋆ₐ[ℂ] B)
    (hcomm : ∀ {i j : Γ}, i ≠ j → ∀ a b, Commute (g i a) (g j b))
    (i : Γ) (a : LocalSpinMat d i) :
    liftQuasiLocalSites d g hcomm (siteEmbed d i a) = g i a := by
  rw [siteEmbed_apply]
  exact (LinearMap.extendOfNorm_eq (denseRange_strictEmbed d)
    ⟨1, liftStrictSites_norm_le d g hcomm⟩ (strictSingle d i a)).trans
    (liftStrictSites_strictSingle d g hcomm i a)

private lemma siteEmbed_congr {Γ : Type*} (d : Γ → ℕ+) {i j : Γ} (h : i = j)
    (a : LocalSpinMat d i) :
    siteEmbed d j
        (CStarMatrix.reindexₐ ℂ ℂ (finCongr (congrArg (fun k ↦ (d k : ℕ)) h)) a) =
      siteEmbed d i a := by
  subst h; rfl

/-- Canonical unital $*$-algebra embedding of a single-site algebra `LocalSpinMat d i` (`i ∈ J`)
into the finite-subset matrix algebra `CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ`. -/
noncomputable def singleToFinsetMat {Γ : Type*} [DecidableEq Γ] (d : Γ → ℕ+)
    {J : Finset Γ} {i : Γ} (hi : i ∈ J) :
    LocalSpinMat d i →⋆ₐ[ℂ] CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ where
  toAlgHom := (finsetMatrixEquiv d J).toAlgHom.comp
    (PiTensorProduct.singleAlgHom (R := ℂ) (A := fun k : J ↦ LocalSpinMat d k) ⟨i, hi⟩)
  map_star' a := by
    let M : J → Type _ := fun k : J ↦ LocalSpinMat d k
    change finsetMatrixEquiv d J
        (PiTensorProduct.tprod ℂ (Pi.mulSingle (M := M) ⟨i, hi⟩ (star a))) =
      star (finsetMatrixEquiv d J
        (PiTensorProduct.tprod ℂ (Pi.mulSingle (M := M) ⟨i, hi⟩ a)))
    have hmul : Pi.mulSingle (M := M) ⟨i, hi⟩ (star a) =
        fun k : J ↦ star (Pi.mulSingle (M := M) ⟨i, hi⟩ a k) := by
      ext k; by_cases hk : k = ⟨i, hi⟩
      · subst hk; simp
      · simp [hk]
    rw [hmul, finsetMatrixEquiv_tprod_star]

/-- Definitional unfolding of `CStarAlgebra.singleToFinsetMat` as a composition of
`PiTensorProduct.singleAlgHom` and `CStarAlgebra.finsetMatrixEquiv`. -/
theorem singleToFinsetMat_def {Γ : Type*} [DecidableEq Γ] (d : Γ → ℕ+)
    {J : Finset Γ} {i : Γ} (hi : i ∈ J) :
    (singleToFinsetMat d hi).toAlgHom = (finsetMatrixEquiv d J).toAlgHom.comp
      (PiTensorProduct.singleAlgHom (R := ℂ) (A := fun k : J ↦ LocalSpinMat d k) ⟨i, hi⟩) := by
  rfl

/-- Pointwise evaluation of `CStarAlgebra.singleToFinsetMat`. -/
theorem singleToFinsetMat_apply {Γ : Type*} [DecidableEq Γ] (d : Γ → ℕ+)
    {J : Finset Γ} {i : Γ} (hi : i ∈ J) (a : LocalSpinMat d i) :
    singleToFinsetMat d hi a =
      finsetMatrixEquiv d J
        (PiTensorProduct.singleAlgHom (R := ℂ)
          (A := fun k : J ↦ LocalSpinMat d k) ⟨i, hi⟩ a) := by
  rfl

/-- Composing `CStarAlgebra.singleToFinsetMat` with `CStarAlgebra.finsetEmbed` recovers
`CStarAlgebra.siteEmbed`. -/
@[simp]
theorem finsetEmbed_singleToFinsetMat {Γ : Type*} [DecidableEq Γ] (d : Γ → ℕ+)
    {J : Finset Γ} {i : Γ} (hi : i ∈ J) (a : LocalSpinMat d i) :
    finsetEmbed d J (singleToFinsetMat d hi a) = siteEmbed d i a := by
  change finsetEmbed d J (finsetMatrixEquiv d J
    (PiTensorProduct.singleAlgHom (R := ℂ) (A := fun k : J ↦ LocalSpinMat d k) ⟨i, hi⟩ a)) = _
  rw [finsetEmbed_apply, strictOfFinset_finsetMatrixEquiv,
    PaperLib.InfiniteTensorAlgebra.ofFinset_singleAlgHom, siteEmbed_apply, strictSingle_apply]

/-- Images of distinct sites `i ≠ j` in `J` under `CStarAlgebra.singleToFinsetMat` commute. -/
theorem commute_singleToFinsetMat {Γ : Type*} [DecidableEq Γ] (d : Γ → ℕ+)
    {J : Finset Γ} {i j : Γ} (hi : i ∈ J) (hj : j ∈ J) (hij : i ≠ j)
    (a : LocalSpinMat d i) (b : LocalSpinMat d j) :
    Commute (singleToFinsetMat d hi a) (singleToFinsetMat d hj b) := by
  rw [Commute, SemiconjBy]; apply finsetEmbed_injective d J
  rw [map_mul, map_mul, finsetEmbed_singleToFinsetMat, finsetEmbed_singleToFinsetMat]
  exact (commute_siteEmbed d hij a b).eq

/-- General criterion showing a unital $*$-algebra isomorphism `e` maps `localSubalgebra d₁ X` onto
`localSubalgebra d₂ Y` whenever `e` and `e.symm` map generators into target local subalgebras. -/
theorem starSubalgebra_map_localSubalgebra_of_equiv {Γ₁ Γ₂ : Type*}
    {d₁ : Γ₁ → ℕ+} {d₂ : Γ₂ → ℕ+}
    (e : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂)
    {X : Set Γ₁} {Y : Set Γ₂}
    (hXY : ∀ i ∈ X, ∀ a, e (siteEmbed d₁ i a) ∈ localSubalgebra d₂ Y)
    (hYX : ∀ j ∈ Y, ∀ b, e.symm (siteEmbed d₂ j b) ∈ localSubalgebra d₁ X) :
    (localSubalgebra d₁ X).map e.toStarAlgHom = localSubalgebra d₂ Y := by
  have h1 : localSubalgebra d₁ X ≤ (localSubalgebra d₂ Y).comap e.toStarAlgHom := by
    rw [localSubalgebra_def]
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le fun y hy ↦ ?_)
      ((isClosed_localSubalgebra d₂ Y).preimage (map_continuous e))
    simp only [Set.mem_iUnion, Set.mem_range, exists_prop] at hy
    obtain ⟨i, hi, a, rfl⟩ := hy; exact hXY i hi a
  have h2 : localSubalgebra d₂ Y ≤ (localSubalgebra d₁ X).comap e.symm.toStarAlgHom := by
    rw [localSubalgebra_def]
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le fun y hy ↦ ?_)
      ((isClosed_localSubalgebra d₁ X).preimage (map_continuous e.symm))
    simp only [Set.mem_iUnion, Set.mem_range, exists_prop] at hy
    obtain ⟨j, hj, b, rfl⟩ := hy; exact hYX j hj b
  exact le_antisymm (fun _ ⟨_, hx, hx'⟩ ↦ hx' ▸ h1 hx)
    (fun y hy ↦ ⟨e.symm y, h2 hy, e.apply_symm_apply y⟩)

/-- Canonical unital $*$-algebra embedding induced by an injective site map `ι : Γ₁ → Γ₂`. -/
noncomputable def siteEmbedOfInjective {Γ₁ Γ₂ : Type*} (ι : Γ₁ → Γ₂)
    (hι : Function.Injective ι) (d₂ : Γ₂ → ℕ+) :
    QuasiLocalSiteAlgebra (fun i ↦ d₂ (ι i)) →⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂ :=
  liftQuasiLocalSites (fun i ↦ d₂ (ι i)) (fun i ↦ siteEmbed d₂ (ι i))
    (fun hij a b ↦ commute_siteEmbed d₂ (hι.ne hij) a b)

/-- Definitional unfolding of `CStarAlgebra.siteEmbedOfInjective`. -/
theorem siteEmbedOfInjective_def {Γ₁ Γ₂ : Type*} (ι : Γ₁ → Γ₂)
    (hι : Function.Injective ι) (d₂ : Γ₂ → ℕ+) :
    siteEmbedOfInjective ι hι d₂ =
      liftQuasiLocalSites (fun i ↦ d₂ (ι i)) (fun i ↦ siteEmbed d₂ (ι i))
        (fun hij a b ↦ commute_siteEmbed d₂ (hι.ne hij) a b) := by
  rfl

/-- Action of `CStarAlgebra.siteEmbedOfInjective` on single-site embeddings. -/
@[simp]
theorem siteEmbedOfInjective_siteEmbed {Γ₁ Γ₂ : Type*} (ι : Γ₁ → Γ₂)
    (hι : Function.Injective ι) (d₂ : Γ₂ → ℕ+) (i : Γ₁)
    (a : LocalSpinMat (fun i ↦ d₂ (ι i)) i) :
    siteEmbedOfInjective ι hι d₂ (siteEmbed (fun i ↦ d₂ (ι i)) i a) = siteEmbed d₂ (ι i) a :=
  liftQuasiLocalSites_siteEmbed (fun i ↦ d₂ (ι i)) (fun i ↦ siteEmbed d₂ (ι i))
    (fun hij a b ↦ commute_siteEmbed d₂ (hι.ne hij) a b) i a

private lemma siteEmbedOfInjective_norm_finsetEmbed {Γ₁ Γ₂ : Type*} [DecidableEq Γ₁]
    (ι : Γ₁ → Γ₂) (hι : Function.Injective ι) (d₂ : Γ₂ → ℕ+) (J : Finset Γ₁)
    (M : CStarMatrix (SpinConfig (fun i ↦ d₂ (ι i)) J) (SpinConfig (fun i ↦ d₂ (ι i)) J) ℂ) :
    ‖siteEmbedOfInjective ι hι d₂ (finsetEmbed (fun i ↦ d₂ (ι i)) J M)‖ =
      ‖finsetEmbed (fun i ↦ d₂ (ι i)) J M‖ := by
  classical
  let d₁ := fun i ↦ d₂ (ι i)
  let eIdx : J ≃ (J.image ι : Finset Γ₂) :=
    { toFun := fun i ↦ ⟨ι i.1, Finset.mem_image_of_mem ι i.2⟩
      invFun := fun j ↦
        ⟨(Finset.mem_image.mp j.2).choose, (Finset.mem_image.mp j.2).choose_spec.1⟩
      left_inv := fun i ↦ Subtype.ext (hι (Finset.mem_image.mp
        (Finset.mem_image_of_mem ι i.2)).choose_spec.2)
      right_inv := fun j ↦ Subtype.ext (Finset.mem_image.mp j.2).choose_spec.2 }
  let eJ : SpinConfig d₁ J ≃ SpinConfig d₂ (J.image ι) :=
    { toFun := fun σ j ↦
        finCongr (congrArg (fun k ↦ (d₂ k : ℕ)) (congrArg Subtype.val (eIdx.apply_symm_apply j)))
          (σ (eIdx.symm j))
      invFun := fun τ i ↦ τ (eIdx i)
      left_inv := fun σ ↦ funext fun i ↦ Fin.ext (by
        change (σ (eIdx.symm (eIdx i))).val = (σ i).val; rw [eIdx.symm_apply_apply])
      right_inv := fun τ ↦ funext fun j ↦ Fin.ext (by
        change (τ (eIdx (eIdx.symm j))).val = (τ j).val; rw [eIdx.apply_symm_apply]) }
  have hcomp :
      ((siteEmbedOfInjective ι hι d₂).comp (finsetEmbed d₁ J)).toAlgHom.comp
        (finsetMatrixEquiv d₁ J).toAlgHom =
      ((finsetEmbed d₂ (J.image ι)).comp (CStarMatrix.reindexₐ ℂ ℂ eJ).toStarAlgHom).toAlgHom.comp
        (finsetMatrixEquiv d₁ J).toAlgHom := by
    ext i a
    have hrhs : CStarMatrix.reindexₐ ℂ ℂ eJ (singleToFinsetMat d₁ i.2 a) =
        singleToFinsetMat d₂ (Finset.mem_image_of_mem ι i.2) a := by
      refine CStarMatrix.ext fun σ τ ↦ ?_
      change finsetMatrixEquiv d₁ J (PiTensorProduct.tprod ℂ fun k : J ↦
          if h : k = i then h ▸ a else 1) (eJ.symm σ) (eJ.symm τ) =
        finsetMatrixEquiv d₂ (J.image ι) (PiTensorProduct.tprod ℂ fun j : (J.image ι : Finset Γ₂) ↦
          if h : j = eIdx i then h ▸ a else 1) σ τ
      rw [finsetMatrixEquiv_def, finsetMatrixEquiv_def]
      refine Fintype.prod_equiv eIdx _ _ fun k ↦ ?_
      by_cases hki : k = i
      · subst hki; simp [eJ]
      · rw [dite_eq_right (fun h ↦ absurd h hki),
          dite_eq_right (fun h ↦ absurd h (eIdx.injective.ne hki))]; rfl
    change siteEmbedOfInjective ι hι d₂ (finsetEmbed d₁ J (singleToFinsetMat d₁ i.2 a)) =
      finsetEmbed d₂ (J.image ι) (CStarMatrix.reindexₐ ℂ ℂ eJ (singleToFinsetMat d₁ i.2 a))
    rw [finsetEmbed_singleToFinsetMat, siteEmbedOfInjective_siteEmbed, hrhs,
      finsetEmbed_singleToFinsetMat]
  have hM : siteEmbedOfInjective ι hι d₂ (finsetEmbed d₁ J M) =
      finsetEmbed d₂ (J.image ι) (CStarMatrix.reindexₐ ℂ ℂ eJ M) := by
    simpa using DFunLike.congr_fun hcomp ((finsetMatrixEquiv d₁ J).symm M)
  rw [hM, norm_finsetEmbed, StarAlgEquiv.norm_map, norm_finsetEmbed]

/-- `CStarAlgebra.siteEmbedOfInjective` is an isometry. -/
theorem siteEmbedOfInjective_isometry {Γ₁ Γ₂ : Type*} (ι : Γ₁ → Γ₂)
    (hι : Function.Injective ι) (d₂ : Γ₂ → ℕ+) :
    Isometry (siteEmbedOfInjective ι hι d₂) := by
  classical
  refine AddMonoidHomClass.isometry_of_norm (siteEmbedOfInjective ι hι d₂) fun x ↦ ?_
  refine quasiLocalSiteAlgebra_induction_on (fun i ↦ d₂ (ι i)) x
    (isClosed_eq (continuous_norm.comp (map_continuous _)) continuous_norm) fun z ↦ ?_
  refine strictSpinAlgebra_induction_on (fun i ↦ d₂ (ι i))
    (C := fun y ↦ ‖siteEmbedOfInjective ι hι d₂ (strictEmbed (fun i ↦ d₂ (ι i)) y)‖ =
      ‖strictEmbed (fun i ↦ d₂ (ι i)) y‖) z fun J M ↦ ?_
  rw [← finsetEmbed_apply]; exact siteEmbedOfInjective_norm_finsetEmbed ι hι d₂ J M

/-- `CStarAlgebra.siteEmbedOfInjective` maps `localSubalgebra _ X` onto
`localSubalgebra d₂ (ι '' X)`. -/
theorem siteEmbedOfInjective_localSubalgebra {Γ₁ Γ₂ : Type*} (ι : Γ₁ → Γ₂)
    (hι : Function.Injective ι) (d₂ : Γ₂ → ℕ+) (X : Set Γ₁) :
    (localSubalgebra (fun i ↦ d₂ (ι i)) X).map (siteEmbedOfInjective ι hι d₂) =
      localSubalgebra d₂ (ι '' X) := by
  let d₁ := fun i ↦ d₂ (ι i); let f := siteEmbedOfInjective ι hι d₂
  refine le_antisymm ?_ ?_
  · have hcomap : localSubalgebra d₁ X ≤ (localSubalgebra d₂ (ι '' X)).comap f := by
      rw [localSubalgebra_def]
      refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le fun y hy ↦ ?_)
        ((isClosed_localSubalgebra d₂ (ι '' X)).preimage (map_continuous f))
      simp only [Set.mem_iUnion, Set.mem_range, exists_prop] at hy
      obtain ⟨i, hi, a, rfl⟩ := hy
      have hmem : f (siteEmbed d₁ i a) ∈ localSubalgebra d₂ (ι '' X) := by
        rw [siteEmbedOfInjective_siteEmbed]
        exact siteEmbed_mem_localSubalgebra d₂ (Set.mem_image_of_mem ι hi) a
      exact hmem
    rintro _ ⟨x, hx, rfl⟩; exact hcomap hx
  · rw [localSubalgebra_def]
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le fun y hy ↦ ?_)
      ((siteEmbedOfInjective_isometry ι hι d₂).isClosedEmbedding.isClosedMap _
        (isClosed_localSubalgebra d₁ X))
    simp only [Set.mem_iUnion, Set.mem_range, exists_prop] at hy
    obtain ⟨_, ⟨i, hi, rfl⟩, a, rfl⟩ := hy
    exact ⟨siteEmbed d₁ i a, siteEmbed_mem_localSubalgebra d₁ hi a,
      siteEmbedOfInjective_siteEmbed ι hι d₂ i a⟩

end UniversalProperty

/-! ### 3. Reindexing $*$-Isomorphisms & $\mathbb{Z}$-Translation Automorphism -/

section ReindexAndShift

/-- Canonical unital $*$-algebra isomorphism induced by a bijection `e : Γ₁ ≃ Γ₂` between lattice
index sets. -/
noncomputable def reindexSpinEquiv {Γ₁ Γ₂ : Type*} (e : Γ₁ ≃ Γ₂) (d₂ : Γ₂ → ℕ+) :
    QuasiLocalSiteAlgebra (fun i ↦ d₂ (e i)) ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂ :=
  let fwd := siteEmbedOfInjective e e.injective d₂
  let invG : ∀ j : Γ₂, LocalSpinMat d₂ j →⋆ₐ[ℂ] QuasiLocalSiteAlgebra (fun i ↦ d₂ (e i)) :=
    fun j ↦ (siteEmbed (fun i ↦ d₂ (e i)) (e.symm j)).comp
      (CStarMatrix.reindexₐ ℂ ℂ
        (finCongr (congrArg (fun k ↦ (d₂ k : ℕ)) (e.apply_symm_apply j).symm))).toStarAlgHom
  let invComm : ∀ {i j : Γ₂}, i ≠ j → ∀ a b, Commute (invG i a) (invG j b) :=
    fun hij a b ↦ commute_siteEmbed _ (e.symm.injective.ne hij) _ _
  let inv := liftQuasiLocalSites d₂ invG invComm
  StarAlgEquiv.ofStarAlgHom fwd inv
    (starAlgHom_ext_siteEmbed fun i a ↦ by
      change inv (fwd (siteEmbed (fun k ↦ d₂ (e k)) i a)) = siteEmbed (fun k ↦ d₂ (e k)) i a
      rw [siteEmbedOfInjective_siteEmbed, liftQuasiLocalSites_siteEmbed d₂ invG invComm]
      have hsymm : e.symm (e i) = i := e.symm_apply_apply i
      have hfin : (finCongr (congrArg (fun k ↦ (d₂ k : ℕ)) (e.apply_symm_apply (e i)).symm)) =
          finCongr (congrArg (fun k ↦ (d₂ (e k) : ℕ)) hsymm.symm) := by ext; rfl
      change siteEmbed (fun k ↦ d₂ (e k)) (e.symm (e i)) (CStarMatrix.reindexₐ ℂ ℂ _ a) = _
      rw [hfin]; exact siteEmbed_congr (fun k ↦ d₂ (e k)) hsymm.symm a)
    (starAlgHom_ext_siteEmbed fun j b ↦ by
      change fwd (inv (siteEmbed d₂ j b)) = siteEmbed d₂ j b
      rw [liftQuasiLocalSites_siteEmbed d₂ invG invComm]
      change siteEmbedOfInjective e e.injective d₂ (siteEmbed (fun k ↦ d₂ (e k)) (e.symm j) _) = _
      rw [siteEmbedOfInjective_siteEmbed]
      exact siteEmbed_congr d₂ (e.apply_symm_apply j).symm b)

/-- Defining formula for `CStarAlgebra.reindexSpinEquiv`. -/
theorem reindexSpinEquiv_def {Γ₁ Γ₂ : Type*} (e : Γ₁ ≃ Γ₂) (d₂ : Γ₂ → ℕ+) :
    (reindexSpinEquiv e d₂ :
        QuasiLocalSiteAlgebra (fun i ↦ d₂ (e i)) → QuasiLocalSiteAlgebra d₂) =
      siteEmbedOfInjective e e.injective d₂ := (rfl)

/-- Action of `CStarAlgebra.reindexSpinEquiv` on single-site embeddings. -/
@[simp]
theorem reindexSpinEquiv_siteEmbed {Γ₁ Γ₂ : Type*} (e : Γ₁ ≃ Γ₂) (d₂ : Γ₂ → ℕ+) (i : Γ₁)
    (a : LocalSpinMat (fun k ↦ d₂ (e k)) i) :
    reindexSpinEquiv e d₂ (siteEmbed (fun k ↦ d₂ (e k)) i a) = siteEmbed d₂ (e i) a :=
  siteEmbedOfInjective_siteEmbed e e.injective d₂ i a

/-- Action of `(CStarAlgebra.reindexSpinEquiv e d₂).symm` on single-site embeddings `e i`. -/
@[simp]
theorem reindexSpinEquiv_symm_siteEmbed {Γ₁ Γ₂ : Type*} (e : Γ₁ ≃ Γ₂) (d₂ : Γ₂ → ℕ+) (i : Γ₁)
    (a : LocalSpinMat (fun k ↦ d₂ (e k)) i) :
    (reindexSpinEquiv e d₂).symm (siteEmbed d₂ (e i) a) =
      siteEmbed (fun k ↦ d₂ (e k)) i a := by
  rw [← reindexSpinEquiv_siteEmbed e d₂ i a, StarAlgEquiv.symm_apply_apply]

/-- `CStarAlgebra.reindexSpinEquiv` is an isometry. -/
theorem reindexSpinEquiv_isometry {Γ₁ Γ₂ : Type*} (e : Γ₁ ≃ Γ₂) (d₂ : Γ₂ → ℕ+) :
    Isometry (reindexSpinEquiv e d₂) := StarAlgEquiv.isometry (reindexSpinEquiv e d₂)

/-- `CStarAlgebra.reindexSpinEquiv` maps `localSubalgebra _ X` onto
`localSubalgebra d₂ (e '' X)`. -/
theorem reindexSpinEquiv_localSubalgebra {Γ₁ Γ₂ : Type*} (e : Γ₁ ≃ Γ₂) (d₂ : Γ₂ → ℕ+)
    (X : Set Γ₁) :
    (localSubalgebra (fun k ↦ d₂ (e k)) X).map (reindexSpinEquiv e d₂).toStarAlgHom =
      localSubalgebra d₂ (e '' X) :=
  siteEmbedOfInjective_localSubalgebra e e.injective d₂ X

/-- Heisenberg translation $*$-automorphism $\sigma_{d_0}^k$ on the homogeneous $\mathbb{Z}$-spin
chain, sending site `n` to site `n - k`. -/
noncomputable def spinShiftEquiv (d₀ : ℕ+) (k : ℤ) :
    QuasiLocalSiteAlgebra (fun _ : ℤ ↦ d₀) ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra (fun _ : ℤ ↦ d₀) :=
  reindexSpinEquiv (Equiv.subRight k) (fun _ : ℤ ↦ d₀)

/-- Defining formula for `CStarAlgebra.spinShiftEquiv`. -/
theorem spinShiftEquiv_def (d₀ : ℕ+) (k : ℤ) :
    spinShiftEquiv d₀ k = reindexSpinEquiv (Equiv.subRight k) (fun _ : ℤ ↦ d₀) := (rfl)

/-- Action of `CStarAlgebra.spinShiftEquiv` on single-site embeddings. -/
@[simp]
theorem spinShiftEquiv_siteEmbed (d₀ : ℕ+) (k n : ℤ)
    (a : LocalSpinMat (fun _ : ℤ ↦ d₀) n) :
    spinShiftEquiv d₀ k (siteEmbed (fun _ : ℤ ↦ d₀) n a) =
      siteEmbed (fun _ : ℤ ↦ d₀) (n - k) a :=
  reindexSpinEquiv_siteEmbed (Equiv.subRight k) (fun _ : ℤ ↦ d₀) n a

/-- `CStarAlgebra.spinShiftEquiv` translates local subalgebras by `n ↦ n - k`. -/
theorem spinShiftEquiv_localSubalgebra (d₀ : ℕ+) (k : ℤ) (X : Set ℤ) :
    (localSubalgebra (fun _ : ℤ ↦ d₀) X).map (spinShiftEquiv d₀ k).toStarAlgHom =
      localSubalgebra (fun _ : ℤ ↦ d₀) ((· - k) '' X) :=
  reindexSpinEquiv_localSubalgebra (Equiv.subRight k) (fun _ : ℤ ↦ d₀) X

/-- Zero shift is the identity $*$-automorphism. -/
@[simp]
theorem spinShiftEquiv_zero (d₀ : ℕ+) :
    spinShiftEquiv d₀ 0 = StarAlgEquiv.refl ℂ (QuasiLocalSiteAlgebra (fun _ : ℤ ↦ d₀)) :=
  StarAlgEquiv.ext fun x ↦ DFunLike.congr_fun
    (starAlgHom_ext_siteEmbed (f := (spinShiftEquiv d₀ 0).toStarAlgHom) (g := StarAlgHom.id ℂ _)
      fun n a ↦ (spinShiftEquiv_siteEmbed d₀ 0 n a).trans (by rw [sub_zero]; rfl)) x

/-- Composition of integer shifts is additive in the shift displacement. -/
theorem spinShiftEquiv_add (d₀ : ℕ+) (k₁ k₂ : ℤ) :
    (spinShiftEquiv d₀ k₁).trans (spinShiftEquiv d₀ k₂) = spinShiftEquiv d₀ (k₁ + k₂) :=
  StarAlgEquiv.ext fun x ↦ DFunLike.congr_fun
    (starAlgHom_ext_siteEmbed
      (f := ((spinShiftEquiv d₀ k₁).trans (spinShiftEquiv d₀ k₂)).toStarAlgHom)
      (g := (spinShiftEquiv d₀ (k₁ + k₂)).toStarAlgHom) fun n a ↦
        (congrArg (spinShiftEquiv d₀ k₂) (spinShiftEquiv_siteEmbed d₀ k₁ n a)).trans
          ((spinShiftEquiv_siteEmbed d₀ k₂ (n - k₁) a).trans
            (by rw [sub_sub]; exact (spinShiftEquiv_siteEmbed d₀ (k₁ + k₂) n a).symm))) x

/-- Inverse of `spinShiftEquiv d₀ k` is `spinShiftEquiv d₀ (-k)`. -/
@[simp]
theorem spinShiftEquiv_symm (d₀ : ℕ+) (k : ℤ) :
    (spinShiftEquiv d₀ k).symm = spinShiftEquiv d₀ (-k) :=
  StarAlgEquiv.ext fun x ↦ DFunLike.congr_fun
    (starAlgHom_ext_siteEmbed (f := (spinShiftEquiv d₀ k).symm.toStarAlgHom)
      (g := (spinShiftEquiv d₀ (-k)).toStarAlgHom) fun n a ↦ (spinShiftEquiv d₀ k).injective
        ((StarAlgEquiv.apply_symm_apply (spinShiftEquiv d₀ k) _).trans
          ((congrArg (spinShiftEquiv d₀ k) (spinShiftEquiv_siteEmbed d₀ (-k) n a)).trans
            ((spinShiftEquiv_siteEmbed d₀ k (n - -k) a).trans
              (by rw [sub_neg_eq_add, add_sub_cancel_right]))).symm)) x

end ReindexAndShift

end CStarAlgebra
