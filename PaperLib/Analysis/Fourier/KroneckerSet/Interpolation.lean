module

public import Mathlib.Topology.Algebra.PontryaginDual

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import PaperLib.Analysis.Fourier.KroneckerSet.ProductTorus

/-!
# Independent Sets, Kronecker Interpolation, and Graham–Hare Localization

This module develops independent sets in commutative groups, root extraction and telescoping
power-difference estimates on `Circle`, `(weak) ε-Kronecker(U)` interpolation sets in the
Pontryagin dual, Graham–Hare's Kronecker approximation theorem for infinite-order independent sets,
and Graham–Hare's localization theorem onto complements of finite subsets inside nonempty open sets.
All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.CommGroup.IsIndependentSet`: independence of a subset `X` of a commutative group.
* `PaperLib.CommGroup.freeBasisNat`: canonical free basis of `Multiplicative (ℕ →₀ ℤ)`.
* `PaperLib.PontryaginDual.IsEpsKroneckerOn`: strict `ε`-Kronecker interpolation on `U`.
* `PaperLib.PontryaginDual.IsWeakEpsKroneckerOn`: weak `ε`-Kronecker interpolation on `U`.
* `PaperLib.PontryaginDual.IsEpsKronecker`: global strict `ε`-Kronecker property (`U = Set.univ`).
* `PaperLib.PontryaginDual.IsWeakEpsKronecker`: global weak `ε`-Kronecker property.

## Main results

* `PaperLib.CommGroup.isIndependentSet_def`, `PaperLib.CommGroup.isIndependentSet_iff`,
  `PaperLib.CommGroup.IsIndependentSet.not_one_mem`, `PaperLib.CommGroup.IsIndependentSet.mono`,
  `PaperLib.CommGroup.IsIndependentSet.finsuppProd_eq_one_iff`,
  `PaperLib.CommGroup.IsIndependentSet.exists_monoidHom_circle_eq`,
  `PaperLib.CommGroup.IsIndependentSet.disjoint_closure_sdiff`: independence API and circle
  character extension from infinite-order independent sets.
* `PaperLib.Circle.exists_zpow_eq`, `PaperLib.Circle.norm_coe_zpow_sub_zpow_le`,
  `PaperLib.Circle.norm_coe_finset_prod_zpow_sub_le`: root extraction and telescoping Lipschitz
  estimates on `Circle`.
* `PaperLib.PontryaginDual.isEpsKroneckerOn_def`, `PaperLib.PontryaginDual.isEpsKroneckerOn_iff`,
  `PaperLib.PontryaginDual.isWeakEpsKroneckerOn_def`,
  `PaperLib.PontryaginDual.isWeakEpsKroneckerOn_iff`, `PaperLib.PontryaginDual.isEpsKronecker_def`,
  `PaperLib.PontryaginDual.isEpsKronecker_iff`, `PaperLib.PontryaginDual.isWeakEpsKronecker_def`,
  `PaperLib.PontryaginDual.isWeakEpsKronecker_iff`, and comparison/monotonicity APIs
  (`isWeakEpsKroneckerOn`, `isWeakEpsKronecker`, `mono_eps`, `mono_set`, `mono_open`).
* `PaperLib.PontryaginDual.isEpsKronecker_of_isIndependentSet_of_infiniteOrder`: infinite-order
  independent sets in discrete commutative groups are `ε-Kronecker` for every `ε > 0`.
* `PaperLib.PontryaginDual.orderOf_eq_zero_of_forall_isWeakEpsKronecker`,
  `PaperLib.PontryaginDual.isIndependentSet_of_forall_isWeakEpsKronecker`: sets that are weak
  `ε-Kronecker` for all `ε > 0` are independent sets of infinite-order elements.
* `PaperLib.PontryaginDual.exists_finset_isWeakEpsKroneckerOn_sdiff`: Graham–Hare localization onto
  `X \ F` inside any nonempty open `U ⊆ PontryaginDual Γ` for discrete `Γ`.
* Concrete witnesses: `PaperLib.CommGroup.isIndependentSet_range_freeBasisNat`,
  `PaperLib.CommGroup.orderOf_freeBasisNat_eq_zero`,
  `PaperLib.PontryaginDual.isEpsKronecker_freeBasisNat`,
  `PaperLib.PontryaginDual.not_isWeakEpsKronecker_zmod_two`,
  `PaperLib.PontryaginDual.not_isWeakEpsKronecker_int_pair`,
  `PaperLib.PontryaginDual.not_isWeakEpsKroneckerOn_empty`.

## References

* W. Rudin, *Fourier Analysis on Groups*, John Wiley & Sons, New York, 1990.
  DOI: `10.1002/9781118165621`.
* E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis*, 2nd ed., Grundlehren der mathematischen
  Wissenschaften 115, Springer-Verlag, New York, 1979. DOI: `10.1007/978-1-4419-8638-2`.
* C. C. Graham and O. C. McGehee, *Essays in Commutative Harmonic Analysis*, Springer, New York,
  1979. DOI: `10.1007/978-1-4612-9976-9`.
* C. C. Graham and K. E. Hare, *$\varepsilon$-Kronecker and $I_0$ sets in abelian groups, I:
  arithmetic properties of $\varepsilon$-Kronecker sets*, Math. Proc. Cambridge Philos. Soc.
  (2006). DOI: `10.1017/s0305004105009059`.
* C. C. Graham and K. E. Hare, *Interpolation and Sidon Sets for Compact Groups*, Springer,
  New York, 2013. DOI: `10.1007/978-1-4614-5392-5`.
* J. Esterle, E. Strouse, and F. Zouakia, *Distributions on Kronecker sets, strong forms of
  uniqueness, and closed ideals of $A^+$*, J. Reine Angew. Math. (1994).
  DOI: `10.1515/crll.1994.450.43`.
* H. Weyl, *Über die Gleichverteilung von Zahlen mod. Eins*, Math. Ann. (1916).
  DOI: `10.1007/bf01475864`.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped Real

namespace PaperLib

/-! ### 1. Independent Sets in Commutative Groups -/

namespace CommGroup

section IndependentSet

variable {G : Type*} [_root_.CommGroup G]

/-- A subset `X` of a commutative group `G` is *independent* if `1 ∉ X` and every finite relation
`∏ γ ∈ F, γ ^ m γ = 1` with `F ⊆ X` holds factor-by-factor (`∀ γ ∈ F, γ ^ m γ = 1`). -/
@[expose]
def IsIndependentSet (X : Set G) : Prop :=
  (1 : G) ∉ X ∧
    ∀ (F : Finset G), (F : Set G) ⊆ X → ∀ (m : G → ℤ),
      (∏ γ ∈ F, γ ^ m γ = 1 ↔ ∀ γ ∈ F, γ ^ m γ = 1)

/-- Unfolding lemma for `PaperLib.CommGroup.IsIndependentSet`. -/
theorem isIndependentSet_def (X : Set G) :
    IsIndependentSet X = ((1 : G) ∉ X ∧ ∀ (F : Finset G), (F : Set G) ⊆ X →
      ∀ (m : G → ℤ), (∏ γ ∈ F, γ ^ m γ = 1 ↔ ∀ γ ∈ F, γ ^ m γ = 1)) := rfl

/-- Characterization of `PaperLib.CommGroup.IsIndependentSet`. -/
theorem isIndependentSet_iff {X : Set G} :
    IsIndependentSet X ↔ (1 : G) ∉ X ∧ ∀ (F : Finset G), (F : Set G) ⊆ X →
      ∀ (m : G → ℤ), (∏ γ ∈ F, γ ^ m γ = 1 ↔ ∀ γ ∈ F, γ ^ m γ = 1) := Iff.rfl

/-- An independent subset of a commutative group does not contain `1`. -/
theorem IsIndependentSet.not_one_mem {X : Set G} (hX : IsIndependentSet X) : (1 : G) ∉ X := hX.1

/-- Independence is downward closed under subset inclusion. -/
theorem IsIndependentSet.mono {X Y : Set G} (hY : IsIndependentSet Y) (hXY : X ⊆ Y) :
    IsIndependentSet X :=
  ⟨fun h1 ↦ hY.1 (hXY h1), fun F hFX m ↦ hY.2 F (hFX.trans hXY) m⟩

/-- For an independent set `X` of infinite-order elements in a commutative group, a finitely
supported integer combination `f.prod (fun γ k ↦ γ.1 ^ k)` equals `1` if and only if `f = 0`. -/
theorem IsIndependentSet.finsuppProd_eq_one_iff {X : Set G} (hX : IsIndependentSet X)
    (hord : ∀ γ ∈ X, orderOf γ = 0) (f : X →₀ ℤ) :
    f.prod (fun γ k ↦ γ.1 ^ k) = 1 ↔ f = 0 := by
  classical
  refine ⟨fun hf ↦ ?_, fun hf ↦ by simp [hf, Finsupp.prod_zero_index]⟩
  let F : Finset G := f.support.image Subtype.val
  let m : G → ℤ := fun g ↦ if hg : g ∈ X then f ⟨g, hg⟩ else 0
  have hFX : (F : Set G) ⊆ X := fun g hg ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hg) with ⟨γ, _, rfl⟩; exact γ.2
  have hprod : ∏ g ∈ F, g ^ m g = 1 := by
    rw [← hf, Finsupp.prod, Finset.prod_image Subtype.coe_injective.injOn]
    exact Finset.prod_congr rfl fun γ _ ↦ by simp [m, γ.2]
  have hfac := (hX.2 F hFX m).mp hprod
  ext γ
  by_cases hγ : γ ∈ f.support
  · have hpow : γ.1 ^ f γ = 1 := by
      simpa [m, γ.2] using hfac γ.1 (Finset.mem_image_of_mem Subtype.val hγ)
    rw [zpow_eq_one_iff_modEq, hord γ.1 γ.2] at hpow
    simpa using hpow
  · exact Finsupp.notMem_support_iff.mp hγ

/-- Every `Circle`-valued map on an independent set of infinite-order elements extends to a group
homomorphism `G →* Circle`. -/
theorem IsIndependentSet.exists_monoidHom_circle_eq {X : Set G} (hX : IsIndependentSet X)
    (hord : ∀ γ ∈ X, orderOf γ = 0) (φ : X → _root_.Circle) :
    ∃ χ : G →* _root_.Circle, ∀ γ : X, χ γ.1 = φ γ := by
  let toG : Multiplicative (X →₀ ℤ) →* G :=
    { toFun := fun f ↦ f.toAdd.prod (fun γ k ↦ γ.1 ^ k)
      map_one' := by simp [Finsupp.prod_zero_index]
      map_mul' := fun f₁ f₂ ↦ Finsupp.prod_add_index' (f := f₁.toAdd) (g := f₂.toAdd)
        (h := fun γ k ↦ γ.1 ^ k) (fun _ ↦ zpow_zero _) (fun _ _ _ ↦ zpow_add _ _ _) }
  have h_inj : Function.Injective toG := by
    rw [injective_iff_map_eq_one]
    exact fun f hf ↦ Multiplicative.toAdd.injective ((hX.finsuppProd_eq_one_iff hord f.toAdd).mp hf)
  let ψ : Multiplicative (X →₀ ℤ) →* _root_.Circle :=
    { toFun := fun f ↦ f.toAdd.prod (fun γ k ↦ φ γ ^ k)
      map_one' := by simp [Finsupp.prod_zero_index]
      map_mul' := fun f₁ f₂ ↦ Finsupp.prod_add_index' (f := f₁.toAdd) (g := f₂.toAdd)
        (h := fun γ k ↦ φ γ ^ k) (fun _ ↦ zpow_zero _) (fun _ _ _ ↦ zpow_add _ _ _) }
  obtain ⟨χ, hχ⟩ := exists_monoidHom_circle_comp_eq h_inj ψ
  refine ⟨χ, fun γ ↦ ?_⟩
  have h := DFunLike.congr_fun hχ (Multiplicative.ofAdd (Finsupp.single γ (1 : ℤ)))
  have h1 : toG (Multiplicative.ofAdd (Finsupp.single γ (1 : ℤ))) = γ.1 := by
    simp [toG, Finsupp.prod]
  have h2 : ψ (Multiplicative.ofAdd (Finsupp.single γ (1 : ℤ))) = φ γ := by
    simp [ψ, Finsupp.prod]
  simpa [h1, h2] using h

private theorem ofMul_mem_span_of_mem_closure {S : Set G} {z : G} (hz : z ∈ Subgroup.closure S) :
    Additive.ofMul z ∈ Submodule.span ℤ (Additive.ofMul '' S) := by
  refine Subgroup.closure_induction (p := fun z _ ↦
    Additive.ofMul z ∈ Submodule.span ℤ (Additive.ofMul '' S)) ?_ (by simp) ?_ ?_ hz
  · exact fun x hx ↦ Submodule.subset_span ⟨x, hx, rfl⟩
  · intro x y _ _ hx hy; rw [ofMul_mul]; exact Submodule.add_mem _ hx hy
  · intro x _ hx; rw [ofMul_inv]; exact Submodule.neg_mem _ hx

private theorem toMul_mem_closure_of_mem_span {S : Set G} {w : Additive G}
    (hw : w ∈ Submodule.span ℤ (Additive.ofMul '' S)) :
    Additive.toMul w ∈ Subgroup.closure S := by
  refine Submodule.span_induction (p := fun w _ ↦ Additive.toMul w ∈ Subgroup.closure S)
    ?_ (by simp) ?_ ?_ hw
  · rintro _ ⟨x, hx, rfl⟩; exact Subgroup.subset_closure hx
  · intro x y _ _ hx hy; rw [toMul_add]; exact Subgroup.mul_mem _ hx hy
  · intro c x _ hx; rw [toMul_zsmul]; exact Subgroup.zpow_mem _ hx c

private theorem mem_closure_iff_exists_finset_prod_zpow {S : Set G} {z : G}
    (hz : z ∈ Subgroup.closure S) :
    ∃ (F : Finset G) (m : G → ℤ), (F : Set G) ⊆ S ∧ z = ∏ γ ∈ F, γ ^ m γ := by
  classical
  rcases Submodule.mem_span_set.mp (ofMul_mem_span_of_mem_closure hz) with ⟨c, hc, hcz⟩
  refine ⟨c.support.image Additive.toMul, fun γ ↦ c (Additive.ofMul γ), fun γ hγ ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hγ) with ⟨m, hm, rfl⟩
    rcases hc hm with ⟨x, hx, hmx⟩; simpa [← hmx] using hx
  · have hmul := congrArg Additive.toMul hcz
    rw [Finsupp.sum, toMul_sum, toMul_ofMul] at hmul
    rw [← hmul, Finset.prod_image fun a _ b _ hab ↦ Additive.toMul.injective hab]
    exact Finset.prod_congr rfl fun m _ ↦ (toMul_zsmul (c m) m).symm

/-- For an independent subset `X` of a commutative group and any set `S`, the subgroups generated
by `X ∩ S` and `X \ S` are disjoint. -/
theorem IsIndependentSet.disjoint_closure_sdiff {X : Set G} (hX : IsIndependentSet X) (S : Set G) :
    Disjoint (Subgroup.closure (X ∩ S)) (Subgroup.closure (X \ S)) := by
  classical
  rw [Subgroup.disjoint_def]
  intro z hz₁ hz₂
  obtain ⟨F₁, m₁, hF₁, rfl⟩ := mem_closure_iff_exists_finset_prod_zpow hz₁
  obtain ⟨F₂, m₂, hF₂, hzeq⟩ := mem_closure_iff_exists_finset_prod_zpow hz₂
  have hF₁₂ : Disjoint F₁ F₂ := Finset.disjoint_left.mpr fun γ hγ₁ hγ₂ ↦ (hF₂ hγ₂).2 (hF₁ hγ₁).2
  let m : G → ℤ := fun γ ↦ if γ ∈ F₁ then m₁ γ else -m₂ γ
  have hprod : ∏ γ ∈ F₁ ∪ F₂, γ ^ m γ = 1 := by
    have h1 : ∏ γ ∈ F₁, γ ^ m γ = ∏ γ ∈ F₁, γ ^ m₁ γ :=
      Finset.prod_congr rfl fun γ hγ ↦ by simp [m, hγ]
    have h2 : ∏ γ ∈ F₂, γ ^ m γ = (∏ γ ∈ F₂, γ ^ m₂ γ)⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun γ hγ ↦ by simp [m, Finset.disjoint_right.mp hF₁₂ hγ]
    rw [Finset.prod_union hF₁₂, h1, h2, ← hzeq, mul_inv_cancel]
  have hFX : ((F₁ ∪ F₂ : Finset G) : Set G) ⊆ X := fun γ hγ ↦ by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hγ) with hγ₁ | hγ₂
    · exact (hF₁ hγ₁).1
    · exact (hF₂ hγ₂).1
  have hfac := (hX.2 (F₁ ∪ F₂) hFX m).mp hprod
  exact Finset.prod_eq_one fun γ hγ ↦ by simpa [m, hγ] using hfac γ (Finset.mem_union_left F₂ hγ)

end IndependentSet

end CommGroup

/-! ### 2. Root Extraction and Power-Difference Estimates on `Circle` -/

namespace Circle

/-- Every element `z : Circle` admits an `n`-th root in `Circle` for any nonzero `n : ℤ`. -/
theorem exists_zpow_eq {z : _root_.Circle} {n : ℤ} (hn : n ≠ 0) :
    ∃ w : _root_.Circle, w ^ n = z := by
  refine ⟨_root_.Circle.exp (Complex.arg z / (n : ℝ)), ?_⟩
  rw [← _root_.Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hn)]
  apply _root_.Circle.ext
  have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [_root_.Circle.norm_coe, Complex.ofReal_one, one_mul, ← _root_.Circle.coe_exp] at h
  exact h

private theorem norm_coe_inv_sub_inv (a b : _root_.Circle) :
    ‖((a⁻¹ : _root_.Circle) : ℂ) - ((b⁻¹ : _root_.Circle) : ℂ)‖ = ‖(a : ℂ) - (b : ℂ)‖ := by
  have ha : (a : ℂ) ≠ 0 := _root_.Circle.coe_ne_zero a
  have hb : (b : ℂ) ≠ 0 := _root_.Circle.coe_ne_zero b
  have hdiff : ((a⁻¹ : _root_.Circle) : ℂ) - ((b⁻¹ : _root_.Circle) : ℂ) =
      ((b : ℂ) - (a : ℂ)) / ((a : ℂ) * (b : ℂ)) := by
    simp only [_root_.Circle.coe_inv]; field_simp
  rw [hdiff, norm_div, norm_mul, _root_.Circle.norm_coe a, _root_.Circle.norm_coe b, mul_one,
    div_one, norm_sub_rev]

private theorem norm_coe_mul_sub_mul_le (a b c d : _root_.Circle) :
    ‖((a * c : _root_.Circle) : ℂ) - ((b * d : _root_.Circle) : ℂ)‖ ≤
      ‖(a : ℂ) - (b : ℂ)‖ + ‖(c : ℂ) - (d : ℂ)‖ := by
  have hsplit : ((a * c : _root_.Circle) : ℂ) - ((b * d : _root_.Circle) : ℂ) =
      (a : ℂ) * ((c : ℂ) - (d : ℂ)) + ((a : ℂ) - (b : ℂ)) * (d : ℂ) := by
    simp only [_root_.Circle.coe_mul]; ring
  rw [hsplit]
  calc ‖(a : ℂ) * ((c : ℂ) - (d : ℂ)) + ((a : ℂ) - (b : ℂ)) * (d : ℂ)‖
      ≤ ‖(a : ℂ) * ((c : ℂ) - (d : ℂ))‖ + ‖((a : ℂ) - (b : ℂ)) * (d : ℂ)‖ := norm_add_le _ _
    _ = ‖(a : ℂ) - (b : ℂ)‖ + ‖(c : ℂ) - (d : ℂ)‖ := by
        rw [norm_mul, norm_mul, _root_.Circle.norm_coe a, _root_.Circle.norm_coe d, one_mul,
          mul_one, add_comm]

private theorem norm_coe_pow_sub_pow_le (a b : _root_.Circle) (k : ℕ) :
    ‖((a ^ k : _root_.Circle) : ℂ) - ((b ^ k : _root_.Circle) : ℂ)‖ ≤
      (k : ℝ) * ‖(a : ℂ) - (b : ℂ)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Nat.cast_add, Nat.cast_one]
    linarith [norm_coe_mul_sub_mul_le a b (a ^ k) (b ^ k)]

/-- Lipschitz estimate for integer powers on `Circle`:
`‖((a ^ n : Circle) : ℂ) - ((b ^ n : Circle) : ℂ)‖ ≤ n.natAbs * ‖(a : ℂ) - (b : ℂ)‖`. -/
theorem norm_coe_zpow_sub_zpow_le (a b : _root_.Circle) (n : ℤ) :
    ‖((a ^ n : _root_.Circle) : ℂ) - ((b ^ n : _root_.Circle) : ℂ)‖ ≤
      (n.natAbs : ℝ) * ‖(a : ℂ) - (b : ℂ)‖ := by
  cases n with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast] using
      norm_coe_pow_sub_pow_le a b k
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, Int.natAbs_negSucc]
    simpa only [norm_coe_inv_sub_inv] using norm_coe_pow_sub_pow_le a⁻¹ b⁻¹ (k + 1)

private theorem norm_coe_finset_prod_sub_le {ι : Type*} (s : Finset ι) (f g : ι → _root_.Circle) :
    ‖((∏ i ∈ s, f i : _root_.Circle) : ℂ) - ((∏ i ∈ s, g i : _root_.Circle) : ℂ)‖ ≤
      ∑ i ∈ s, ‖(f i : ℂ) - (g i : ℂ)‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [norm_coe_mul_sub_mul_le (f a) (g a) (∏ i ∈ s, f i) (∏ i ∈ s, g i)]

/-- Telescoping Lipschitz estimate for finite products of integer powers on `Circle`. -/
theorem norm_coe_finset_prod_zpow_sub_le {ι : Type*} (s : Finset ι) (f g : ι → _root_.Circle)
    (n : ι → ℤ) :
    ‖((∏ i ∈ s, f i ^ n i : _root_.Circle) : ℂ) - ((∏ i ∈ s, g i ^ n i : _root_.Circle) : ℂ)‖ ≤
      ∑ i ∈ s, (n i).natAbs * ‖(f i : ℂ) - (g i : ℂ)‖ :=
  (norm_coe_finset_prod_sub_le s (fun i ↦ f i ^ n i) (fun i ↦ g i ^ n i)).trans
    (Finset.sum_le_sum fun i _ ↦ norm_coe_zpow_sub_zpow_le (f i) (g i) (n i))

end Circle

/-! ### 3. Kronecker Interpolation Sets and Graham–Hare Theorems -/

namespace PontryaginDual

section KroneckerDefs

variable {Γ : Type*} [_root_.CommGroup Γ] [TopologicalSpace Γ]

/-- A subset `X : Set Γ` is *`ε`-Kronecker on `U`* if every map `φ : X → Circle` is strictly
`ε`-approximated uniformly on `X` by some character `χ ∈ U`. -/
@[expose]
def IsEpsKroneckerOn (X : Set Γ) (U : Set (_root_.PontryaginDual Γ)) (ε : ℝ) : Prop :=
  ∀ φ : X → _root_.Circle, ∃ χ ∈ U, ∀ γ : X, ‖(φ γ : ℂ) - (χ γ.1 : ℂ)‖ < ε

/-- Unfolding lemma for `PaperLib.PontryaginDual.IsEpsKroneckerOn`. -/
theorem isEpsKroneckerOn_def (X : Set Γ) (U : Set (_root_.PontryaginDual Γ)) (ε : ℝ) :
    IsEpsKroneckerOn X U ε =
      (∀ φ : X → _root_.Circle, ∃ χ ∈ U, ∀ γ : X, ‖(φ γ : ℂ) - (χ γ.1 : ℂ)‖ < ε) :=
  rfl

/-- Characterization of `PaperLib.PontryaginDual.IsEpsKroneckerOn`. -/
theorem isEpsKroneckerOn_iff {X : Set Γ} {U : Set (_root_.PontryaginDual Γ)} {ε : ℝ} :
    IsEpsKroneckerOn X U ε ↔
      ∀ φ : X → _root_.Circle, ∃ χ ∈ U, ∀ γ : X, ‖(φ γ : ℂ) - (χ γ.1 : ℂ)‖ < ε :=
  Iff.rfl

/-- A subset `X : Set Γ` is *weak `ε`-Kronecker on `U`* if every map `φ : X → Circle` is
non-strictly `ε`-approximated uniformly on `X` by some character `χ ∈ U`. -/
@[expose]
def IsWeakEpsKroneckerOn (X : Set Γ) (U : Set (_root_.PontryaginDual Γ)) (ε : ℝ) : Prop :=
  ∀ φ : X → _root_.Circle, ∃ χ ∈ U, ∀ γ : X, ‖(φ γ : ℂ) - (χ γ.1 : ℂ)‖ ≤ ε

/-- Unfolding lemma for `PaperLib.PontryaginDual.IsWeakEpsKroneckerOn`. -/
theorem isWeakEpsKroneckerOn_def (X : Set Γ) (U : Set (_root_.PontryaginDual Γ)) (ε : ℝ) :
    IsWeakEpsKroneckerOn X U ε =
      (∀ φ : X → _root_.Circle, ∃ χ ∈ U, ∀ γ : X, ‖(φ γ : ℂ) - (χ γ.1 : ℂ)‖ ≤ ε) := rfl

/-- Characterization of `PaperLib.PontryaginDual.IsWeakEpsKroneckerOn`. -/
theorem isWeakEpsKroneckerOn_iff {X : Set Γ} {U : Set (_root_.PontryaginDual Γ)} {ε : ℝ} :
    IsWeakEpsKroneckerOn X U ε ↔
      ∀ φ : X → _root_.Circle, ∃ χ ∈ U, ∀ γ : X, ‖(φ γ : ℂ) - (χ γ.1 : ℂ)‖ ≤ ε := Iff.rfl

/-- A subset `X : Set Γ` is *`ε`-Kronecker* if it is `ε`-Kronecker on `Set.univ`. -/
@[expose]
def IsEpsKronecker (X : Set Γ) (ε : ℝ) : Prop := IsEpsKroneckerOn X Set.univ ε

/-- Unfolding lemma for `PaperLib.PontryaginDual.IsEpsKronecker`. -/
theorem isEpsKronecker_def (X : Set Γ) (ε : ℝ) :
    IsEpsKronecker X ε = IsEpsKroneckerOn X Set.univ ε := rfl

/-- Characterization of `PaperLib.PontryaginDual.IsEpsKronecker`. -/
theorem isEpsKronecker_iff {X : Set Γ} {ε : ℝ} :
    IsEpsKronecker X ε ↔
      ∀ φ : X → _root_.Circle, ∃ χ : _root_.PontryaginDual Γ,
        ∀ γ : X, ‖(φ γ : ℂ) - (χ γ.1 : ℂ)‖ < ε := by
  simp [IsEpsKronecker, IsEpsKroneckerOn]

/-- A subset `X : Set Γ` is *weak `ε`-Kronecker* if it is weak `ε`-Kronecker on `Set.univ`. -/
@[expose]
def IsWeakEpsKronecker (X : Set Γ) (ε : ℝ) : Prop := IsWeakEpsKroneckerOn X Set.univ ε

/-- Unfolding lemma for `PaperLib.PontryaginDual.IsWeakEpsKronecker`. -/
theorem isWeakEpsKronecker_def (X : Set Γ) (ε : ℝ) :
    IsWeakEpsKronecker X ε = IsWeakEpsKroneckerOn X Set.univ ε := rfl

/-- Characterization of `PaperLib.PontryaginDual.IsWeakEpsKronecker`. -/
theorem isWeakEpsKronecker_iff {X : Set Γ} {ε : ℝ} :
    IsWeakEpsKronecker X ε ↔
      ∀ φ : X → _root_.Circle, ∃ χ : _root_.PontryaginDual Γ,
        ∀ γ : X, ‖(φ γ : ℂ) - (χ γ.1 : ℂ)‖ ≤ ε := by
  simp [IsWeakEpsKronecker, IsWeakEpsKroneckerOn]

/-- Every `ε`-Kronecker set on `U` is weak `ε`-Kronecker on `U`. -/
theorem IsEpsKroneckerOn.isWeakEpsKroneckerOn {X : Set Γ} {U : Set (_root_.PontryaginDual Γ)}
    {ε : ℝ} (h : IsEpsKroneckerOn X U ε) : IsWeakEpsKroneckerOn X U ε := fun φ ↦
  let ⟨χ, hχU, hχ⟩ := h φ; ⟨χ, hχU, fun γ ↦ (hχ γ).le⟩

/-- Every `ε`-Kronecker set is weak `ε`-Kronecker. -/
theorem IsEpsKronecker.isWeakEpsKronecker {X : Set Γ} {ε : ℝ} (h : IsEpsKronecker X ε) :
    IsWeakEpsKronecker X ε := IsEpsKroneckerOn.isWeakEpsKroneckerOn h

/-- Monotonicity of `IsEpsKroneckerOn` in `ε`. -/
theorem IsEpsKroneckerOn.mono_eps {X : Set Γ} {U : Set (_root_.PontryaginDual Γ)} {ε₁ ε₂ : ℝ}
    (h : IsEpsKroneckerOn X U ε₁) (hε : ε₁ ≤ ε₂) : IsEpsKroneckerOn X U ε₂ := fun φ ↦
  let ⟨χ, hχU, hχ⟩ := h φ; ⟨χ, hχU, fun γ ↦ (hχ γ).trans_le hε⟩

/-- Monotonicity of `IsWeakEpsKroneckerOn` in `ε`. -/
theorem IsWeakEpsKroneckerOn.mono_eps {X : Set Γ} {U : Set (_root_.PontryaginDual Γ)} {ε₁ ε₂ : ℝ}
    (h : IsWeakEpsKroneckerOn X U ε₁) (hε : ε₁ ≤ ε₂) : IsWeakEpsKroneckerOn X U ε₂ := fun φ ↦
  let ⟨χ, hχU, hχ⟩ := h φ; ⟨χ, hχU, fun γ ↦ (hχ γ).trans hε⟩

/-- Monotonicity of `IsEpsKroneckerOn` in the subset `X`. -/
theorem IsEpsKroneckerOn.mono_set {X Y : Set Γ} {U : Set (_root_.PontryaginDual Γ)} {ε : ℝ}
    (h : IsEpsKroneckerOn Y U ε) (hXY : X ⊆ Y) : IsEpsKroneckerOn X U ε := fun φ ↦ by
  classical
  let ⟨χ, hχU, hχ⟩ := h fun y : Y ↦ if hy : y.1 ∈ X then φ ⟨y.1, hy⟩ else 1
  exact ⟨χ, hχU, fun γ ↦ by simpa [γ.2] using hχ ⟨γ.1, hXY γ.2⟩⟩

/-- Monotonicity of `IsWeakEpsKroneckerOn` in the subset `X`. -/
theorem IsWeakEpsKroneckerOn.mono_set {X Y : Set Γ} {U : Set (_root_.PontryaginDual Γ)} {ε : ℝ}
    (h : IsWeakEpsKroneckerOn Y U ε) (hXY : X ⊆ Y) : IsWeakEpsKroneckerOn X U ε := fun φ ↦ by
  classical
  let ⟨χ, hχU, hχ⟩ := h fun y : Y ↦ if hy : y.1 ∈ X then φ ⟨y.1, hy⟩ else 1
  exact ⟨χ, hχU, fun γ ↦ by simpa [γ.2] using hχ ⟨γ.1, hXY γ.2⟩⟩

/-- Monotonicity of `IsEpsKroneckerOn` in the target set `U`. -/
theorem IsEpsKroneckerOn.mono_open {X : Set Γ} {U V : Set (_root_.PontryaginDual Γ)} {ε : ℝ}
    (h : IsEpsKroneckerOn X U ε) (hUV : U ⊆ V) : IsEpsKroneckerOn X V ε := fun φ ↦
  let ⟨χ, hχU, hχ⟩ := h φ; ⟨χ, hUV hχU, hχ⟩

/-- Monotonicity of `IsWeakEpsKroneckerOn` in the target set `U`. -/
theorem IsWeakEpsKroneckerOn.mono_open {X : Set Γ} {U V : Set (_root_.PontryaginDual Γ)} {ε : ℝ}
    (h : IsWeakEpsKroneckerOn X U ε) (hUV : U ⊆ V) : IsWeakEpsKroneckerOn X V ε := fun φ ↦
  let ⟨χ, hχU, hχ⟩ := h φ; ⟨χ, hUV hχU, hχ⟩

/-- **Graham–Hare Kronecker approximation theorem**: every independent set of infinite-order
elements in a discrete commutative group is `ε`-Kronecker for every `ε > 0`. -/
theorem isEpsKronecker_of_isIndependentSet_of_infiniteOrder [DiscreteTopology Γ] {X : Set Γ}
    (hX : CommGroup.IsIndependentSet X) (hord : ∀ γ ∈ X, orderOf γ = 0) {ε : ℝ}
    (hε : 0 < ε) : IsEpsKronecker X ε := by
  rw [isEpsKronecker_iff]
  intro φ
  obtain ⟨χ, hχ⟩ := hX.exists_monoidHom_circle_eq hord φ
  refine ⟨⟨χ, continuous_of_discreteTopology⟩, fun γ ↦ ?_⟩
  change ‖(φ γ : ℂ) - (χ γ.1 : ℂ)‖ < ε
  rw [hχ γ, sub_self, norm_zero]
  exact hε

/-- Every element of a subset `X` that is weak `ε`-Kronecker for all `ε > 0` has infinite order. -/
theorem orderOf_eq_zero_of_forall_isWeakEpsKronecker {X : Set Γ}
    (hX : ∀ ε : ℝ, 0 < ε → IsWeakEpsKronecker X ε) : ∀ γ ∈ X, orderOf γ = 0 := by
  intro γ hγ; by_contra hord
  let n : ℕ := orderOf γ
  let w : _root_.Circle := _root_.Circle.exp (π / n)
  obtain ⟨χ, hχ⟩ := (isWeakEpsKronecker_iff.mp (hX (1 / n) (by positivity))) (fun _ : X ↦ w)
  have hχγ := hχ ⟨γ, hγ⟩
  have hwn : w ^ (n : ℤ) = -1 := by
    rw [← _root_.Circle.exp_intCast_mul, Int.cast_natCast,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hord)]
    exact _root_.Circle.ext (by simp [_root_.Circle.coe_exp])
  have hzn : χ γ ^ (n : ℤ) = 1 := by
    rw [← _root_.map_zpow, zpow_natCast, pow_orderOf_eq_one, _root_.map_one]
  have hle := Circle.norm_coe_zpow_sub_zpow_le w (χ γ) n
  have h2 : ‖((-1 : _root_.Circle) : ℂ) - ((1 : _root_.Circle) : ℂ)‖ = 2 := by norm_num
  rw [hwn, hzn, Int.natAbs_natCast, h2] at hle
  have h1 : (n : ℝ) * ‖(w : ℂ) - (χ γ : ℂ)‖ ≤ 1 := by
    calc (n : ℝ) * ‖(w : ℂ) - (χ γ : ℂ)‖ ≤ (n : ℝ) * (1 / n) := by gcongr
      _ = 1 := mul_one_div_cancel (Nat.cast_ne_zero.mpr hord)
  linarith

/-- Any subset `X` that is weak `ε`-Kronecker for all `ε > 0` is an independent set. -/
theorem isIndependentSet_of_forall_isWeakEpsKronecker {X : Set Γ}
    (hX : ∀ ε : ℝ, 0 < ε → IsWeakEpsKronecker X ε) : CommGroup.IsIndependentSet X := by
  classical
  refine ⟨fun h1 ↦ ?_, fun F hFX m ↦ ⟨fun hprod γ₀ hγ₀ ↦ ?_, fun hfac ↦ Finset.prod_eq_one hfac⟩⟩
  · obtain ⟨χ, hχ⟩ :=
      (isWeakEpsKronecker_iff.mp (hX 1 zero_lt_one)) (fun _ : X ↦ (-1 : _root_.Circle))
    have hle := hχ ⟨1, h1⟩
    rw [_root_.map_one] at hle
    have h2 : ‖((-1 : _root_.Circle) : ℂ) - ((1 : _root_.Circle) : ℂ)‖ = 2 := by norm_num
    linarith
  · by_cases hm0 : m γ₀ = 0
    · rw [hm0, zpow_zero]
    · obtain ⟨w, hw⟩ := Circle.exists_zpow_eq (z := (-1 : _root_.Circle)) hm0
      let N : ℕ := ∑ γ ∈ F, (m γ).natAbs
      have hN_pos : 0 < N := lt_of_lt_of_le (Int.natAbs_pos.mpr hm0)
        (Finset.single_le_sum (f := fun γ ↦ (m γ).natAbs) (fun _ _ ↦ Nat.zero_le _) hγ₀)
      let φ : X → _root_.Circle := fun γ ↦ if γ.1 = γ₀ then w else 1
      obtain ⟨χ, hχ⟩ := (isWeakEpsKronecker_iff.mp (hX (1 / N) (by positivity))) φ
      let f : Γ → _root_.Circle := fun γ ↦ if γ = γ₀ then w else 1
      have hf_prod : ∏ γ ∈ F, f γ ^ m γ = -1 := by
        rw [← Finset.mul_prod_erase F (fun γ ↦ f γ ^ m γ) hγ₀, Finset.prod_eq_one fun γ hγ ↦ by
          simp [f, (Finset.mem_erase.mp hγ).1], mul_one]
        simp [f, hw]
      have hχ_prod : ∏ γ ∈ F, χ γ ^ m γ = 1 := by
        have hmap : ∏ γ ∈ F, χ γ ^ m γ = χ (∏ γ ∈ F, γ ^ m γ) := by
          rw [_root_.map_prod]
          exact Finset.prod_congr rfl fun γ _ ↦ (_root_.map_zpow χ γ (m γ)).symm
        rw [hmap, hprod, _root_.map_one]
      have hle := Circle.norm_coe_finset_prod_zpow_sub_le F f (fun γ ↦ χ γ) m
      have h2 : ‖((-1 : _root_.Circle) : ℂ) - ((1 : _root_.Circle) : ℂ)‖ = 2 := by norm_num
      rw [hf_prod, hχ_prod, h2] at hle
      have hsum : ∑ γ ∈ F, ((m γ).natAbs : ℝ) * ‖(f γ : ℂ) - (χ γ : ℂ)‖ ≤ 1 := by
        calc ∑ γ ∈ F, ((m γ).natAbs : ℝ) * ‖(f γ : ℂ) - (χ γ : ℂ)‖
            ≤ ∑ γ ∈ F, ((m γ).natAbs : ℝ) * (1 / N) := Finset.sum_le_sum fun γ hγ ↦ by
              have hbd : ‖(f γ : ℂ) - (χ γ : ℂ)‖ ≤ 1 / N := by simpa [f, φ] using hχ ⟨γ, hFX hγ⟩
              gcongr
          _ = (N : ℝ) * (1 / N) := by rw [← Finset.sum_mul]; push_cast [N]; rfl
          _ = 1 := mul_one_div_cancel (Nat.cast_ne_zero.mpr hN_pos.ne')
      linarith

private theorem exists_monoidHom_circle_gluing {G : Type*} [_root_.CommGroup G]
    {H₁ H₂ : Subgroup G} (hdisj : Disjoint H₁ H₂) (χ₁ χ₂ : G →* _root_.Circle) :
    ∃ χ : G →* _root_.Circle, (∀ g ∈ H₁, χ g = χ₁ g) ∧ (∀ g ∈ H₂, χ g = χ₂ g) := by
  let μ : H₁ × H₂ →* ↥(H₁ ⊔ H₂) :=
    { toFun := fun p ↦ ⟨p.1.1 * p.2.1, Subgroup.mul_mem_sup p.1.2 p.2.2⟩
      map_one' := by ext; simp
      map_mul' := fun p q ↦ by ext; simp [mul_mul_mul_comm] }
  have hμ_inj : Function.Injective μ := fun p q hpq ↦ by
    have hmul : p.1.1 * p.2.1 = q.1.1 * q.2.1 := congrArg Subtype.val hpq
    have hcross : q.1.1⁻¹ * p.1.1 = q.2.1 * p.2.1⁻¹ := by
      calc q.1.1⁻¹ * p.1.1 = q.1.1⁻¹ * (p.1.1 * p.2.1) * p.2.1⁻¹ := by group
        _ = q.1.1⁻¹ * (q.1.1 * q.2.1) * p.2.1⁻¹ := by rw [hmul]
        _ = q.2.1 * p.2.1⁻¹ := by group
    have h1 : q.1.1⁻¹ * p.1.1 = 1 := (Subgroup.disjoint_def.mp hdisj)
      (H₁.mul_mem (H₁.inv_mem q.1.2) p.1.2) (hcross ▸ H₂.mul_mem q.2.2 (H₂.inv_mem p.2.2))
    exact Prod.ext (Subtype.ext (inv_mul_eq_one.mp h1).symm)
      (Subtype.ext (mul_inv_eq_one.mp (hcross ▸ h1)).symm)
  have hμ_surj : Function.Surjective μ := fun ⟨_, hz⟩ ↦
    let ⟨a, ha, b, hb, h⟩ := Subgroup.mem_sup.mp hz; ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext h⟩
  let e : H₁ × H₂ ≃* ↥(H₁ ⊔ H₂) := MulEquiv.ofBijective μ ⟨hμ_inj, hμ_surj⟩
  let ψProd : H₁ × H₂ →* _root_.Circle :=
    { toFun := fun p ↦ χ₁ p.1.1 * χ₂ p.2.1
      map_one' := by simp
      map_mul' := fun p q ↦ by simp [mul_mul_mul_comm] }
  let ψ : ↥(H₁ ⊔ H₂) →* _root_.Circle := ψProd.comp e.symm.toMonoidHom
  obtain ⟨χ, hχ⟩ := CommGroup.exists_monoidHom_circle_comp_eq (H₁ ⊔ H₂).subtype_injective ψ
  refine ⟨χ, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · have hval := DFunLike.congr_fun hχ ⟨g, Subgroup.mem_sup_left hg⟩
    change χ g = ψ ⟨g, Subgroup.mem_sup_left hg⟩ at hval
    rw [show (⟨g, Subgroup.mem_sup_left hg⟩ : ↥(H₁ ⊔ H₂)) = e (⟨g, hg⟩, 1) from
      Subtype.ext (mul_one g).symm] at hval
    simpa [ψ, ψProd] using hval
  · have hval := DFunLike.congr_fun hχ ⟨g, Subgroup.mem_sup_right hg⟩
    change χ g = ψ ⟨g, Subgroup.mem_sup_right hg⟩ at hval
    rw [show (⟨g, Subgroup.mem_sup_right hg⟩ : ↥(H₁ ⊔ H₂)) = e (1, ⟨g, hg⟩) from
      Subtype.ext (one_mul g).symm] at hval
    simpa [ψ, ψProd] using hval

/-- **Graham–Hare localization theorem**: if `X` is weak `δ`-Kronecker for all `δ > 0` in a
discrete commutative group `Γ`, then for every `ε > 0` and every nonempty open
`U ⊆ PontryaginDual Γ`, there exists a finite `F : Finset Γ` such that `X \ (F : Set Γ)` is
weak `ε`-Kronecker on `U`. -/
theorem exists_finset_isWeakEpsKroneckerOn_sdiff [DiscreteTopology Γ] {X : Set Γ}
    (hX : ∀ δ : ℝ, 0 < δ → IsWeakEpsKronecker X δ) {ε : ℝ} (hε : 0 < ε)
    {U : Set (_root_.PontryaginDual Γ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ F : Finset Γ, IsWeakEpsKroneckerOn (X \ (F : Set Γ)) U ε := by
  classical
  have hX_ind := isIndependentSet_of_forall_isWeakEpsKronecker hX
  have hX_ord := orderOf_eq_zero_of_forall_isWeakEpsKronecker hX
  obtain ⟨x₀, hx₀U⟩ := hU_ne
  have hInd : IsInducing (X := _root_.PontryaginDual Γ) (fun χ γ ↦ χ γ) :=
    (ContinuousMonoidHom.isClosedEmbedding_coe (A := Γ) (B := _root_.Circle)).isInducing
  obtain ⟨V, hV_open, hV_eq⟩ := hInd.isOpen_iff.mp hU_open
  have hV_nhds : V ∈ 𝓝 (fun γ ↦ x₀ γ) := hV_open.mem_nhds (by rwa [← hV_eq] at hx₀U)
  rw [nhds_pi, Filter.mem_pi] at hV_nhds
  rcases hV_nhds with ⟨I, hI_fin, t, ht_nhds, ht_sub⟩
  let K : Finset Γ := hI_fin.toFinset
  have hKU : ∀ y : _root_.PontryaginDual Γ, (∀ γ ∈ K, y γ = x₀ γ) → y ∈ U := fun y hy ↦ hV_eq ▸
    ht_sub fun γ hγI ↦ by
      change y γ ∈ t γ
      rw [hy γ (hI_fin.mem_toFinset.mpr hγI)]
      exact mem_of_mem_nhds (ht_nhds γ)
  let A : Submodule ℤ (Additive Γ) := Submodule.span ℤ (Additive.ofMul '' X)
  let B : Submodule ℤ (Additive Γ) := Submodule.span ℤ (Additive.ofMul '' (K : Set Γ))
  obtain ⟨s, hs⟩ := Submodule.FG.of_le
    (Submodule.fg_span (Set.Finite.image Additive.ofMul K.finite_toSet)) (inf_le_right (a := A))
  have hex : ∀ g : Additive Γ, g ∈ s → ∃ Fg : Finset Γ,
      (Fg : Set Γ) ⊆ X ∧ g ∈ Submodule.span ℤ (Additive.ofMul '' (Fg : Set Γ)) := by
    intro g hg
    rcases Submodule.mem_span_set.mp (hs ▸ Submodule.subset_span hg).1 with ⟨c, hc_supp, rfl⟩
    refine ⟨c.support.image Additive.toMul, fun γ hγ ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp hγ) with ⟨m, hm, rfl⟩
      rcases hc_supp hm with ⟨x, hx, hmx⟩; simpa [← hmx] using hx
    · rw [Finsupp.sum]
      exact Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨Additive.toMul m, Finset.mem_coe.mpr (Finset.mem_image_of_mem Additive.toMul hm), by simp⟩)
  let F : Finset Γ := s.attach.biUnion fun g ↦ (hex g.1 g.2).choose
  have hFX : (F : Set Γ) ⊆ X := fun γ hγ ↦ by
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hγ) with ⟨g, _, hγg⟩
    exact (hex g.1 g.2).choose_spec.1 hγg
  have hAB_le : A ⊓ B ≤ Submodule.span ℤ (Additive.ofMul '' (F : Set Γ)) := by
    rw [← hs, Submodule.span_le]
    intro g hg
    exact Submodule.span_mono (Set.image_mono fun γ hγ ↦ Finset.mem_coe.mpr
      (Finset.mem_biUnion.mpr ⟨⟨g, hg⟩, Finset.mem_attach _ _, hγ⟩)) (hex g hg).choose_spec.2
  have hdisj : Disjoint (Subgroup.closure (X \ (F : Set Γ))) (Subgroup.closure (K : Set Γ)) := by
    rw [Subgroup.disjoint_def]
    intro z hz₁ hz₂
    have hzA : Additive.ofMul z ∈ A := Submodule.span_mono (Set.image_mono Set.sdiff_subset)
      (CommGroup.ofMul_mem_span_of_mem_closure hz₁)
    have hzF : z ∈ Subgroup.closure (F : Set Γ) := by
      simpa using CommGroup.toMul_mem_closure_of_mem_span
        (hAB_le ⟨hzA, CommGroup.ofMul_mem_span_of_mem_closure hz₂⟩)
    have hdisjF : Disjoint (Subgroup.closure (F : Set Γ)) (Subgroup.closure (X \ (F : Set Γ))) := by
      simpa only [Set.inter_eq_right.mpr hFX] using hX_ind.disjoint_closure_sdiff (F : Set Γ)
    exact (Subgroup.disjoint_def.mp hdisjF) hzF hz₁
  refine ⟨F, fun φ ↦ ?_⟩
  obtain ⟨χ₁, hχ₁⟩ := (hX_ind.mono Set.sdiff_subset).exists_monoidHom_circle_eq
    (fun γ hγ ↦ hX_ord γ hγ.1) φ
  obtain ⟨χ_raw, hχ_left, hχ_right⟩ := exists_monoidHom_circle_gluing hdisj χ₁ x₀.toMonoidHom
  let χ : _root_.PontryaginDual Γ := ⟨χ_raw, continuous_of_discreteTopology⟩
  refine ⟨χ, hKU χ fun γ hγK ↦ hχ_right γ (Subgroup.subset_closure hγK), fun γ ↦ ?_⟩
  have heq : χ γ.1 = φ γ := (hχ_left γ.1 (Subgroup.subset_closure γ.2)).trans (hχ₁ γ)
  simpa [heq] using hε.le

end KroneckerDefs

end PontryaginDual

/-! ### 4. Concrete Positive and Negative Witnesses -/

namespace CommGroup

/-- The canonical free basis of `Multiplicative (ℕ →₀ ℤ)` sending `n : ℕ` to
`Multiplicative.ofAdd (Finsupp.single n 1)`. -/
@[expose]
def freeBasisNat (n : ℕ) : Multiplicative (ℕ →₀ ℤ) :=
  Multiplicative.ofAdd (Finsupp.single n 1)

/-- The range of `PaperLib.CommGroup.freeBasisNat` is an independent set in
`Multiplicative (ℕ →₀ ℤ)`. -/
theorem isIndependentSet_range_freeBasisNat : IsIndependentSet (Set.range freeBasisNat) := by
  classical
  refine ⟨?_, fun F hFX m ↦ ⟨fun hprod γ hγ ↦ ?_, fun hfac ↦ Finset.prod_eq_one hfac⟩⟩
  · rintro ⟨n, hn⟩
    have h1 := DFunLike.congr_fun (Multiplicative.ofAdd.injective hn) n
    simp at h1
  · rcases hFX hγ with ⟨n, rfl⟩
    have h0 := DFunLike.congr_fun (congrArg Multiplicative.toAdd hprod) n
    have hadd : (∏ δ ∈ F, δ ^ m δ).toAdd = ∑ δ ∈ F, m δ • δ.toAdd := by
      simp [toAdd_prod, toAdd_zpow]
    rw [hadd, toAdd_one, Finsupp.coe_zero, Pi.zero_apply] at h0
    have hmap : (Finsupp.applyAddHom n) (∑ δ ∈ F, m δ • δ.toAdd) =
        ∑ δ ∈ F, (m δ • δ.toAdd) n := map_sum (Finsupp.applyAddHom n) _ F
    change (Finsupp.applyAddHom n) (∑ δ ∈ F, m δ • δ.toAdd) = 0 at h0
    rw [hmap, Finset.sum_eq_single (freeBasisNat n)] at h0
    · have hm : m (freeBasisNat n) = 0 := by simpa [freeBasisNat] using h0
      rw [hm, zpow_zero]
    · intro δ hδ hne
      rcases hFX hδ with ⟨k, rfl⟩
      simp [freeBasisNat, Finsupp.single_eq_of_ne (Ne.symm fun h ↦ hne (congrArg freeBasisNat h))]
    · exact fun h ↦ (h hγ).elim

/-- Every basis element `PaperLib.CommGroup.freeBasisNat n` has infinite order in
`Multiplicative (ℕ →₀ ℤ)`. -/
@[simp]
theorem orderOf_freeBasisNat_eq_zero (n : ℕ) : orderOf (freeBasisNat n) = 0 := by
  rw [orderOf_eq_zero_iff']
  intro k hk hpow
  have hadd : (k • Finsupp.single n (1 : ℤ)) n = 0 := by
    have hs : k • Finsupp.single n (1 : ℤ) = 0 := by
      simpa [freeBasisNat] using congrArg Multiplicative.toAdd hpow
    simpa using DFunLike.congr_fun hs n
  simp at hadd; omega

end CommGroup

namespace PontryaginDual

/-- Positive witness: in the discrete topology, `Set.range PaperLib.CommGroup.freeBasisNat` is
`ε`-Kronecker for every `ε > 0`. -/
theorem isEpsKronecker_freeBasisNat {ε : ℝ} (hε : 0 < ε) :
    @IsEpsKronecker (Multiplicative (ℕ →₀ ℤ)) _ ⊥ (Set.range CommGroup.freeBasisNat) ε := by
  let t : TopologicalSpace (Multiplicative (ℕ →₀ ℤ)) := ⊥
  have dt : @DiscreteTopology (Multiplicative (ℕ →₀ ℤ)) t := ⟨rfl⟩
  exact @isEpsKronecker_of_isIndependentSet_of_infiniteOrder (Multiplicative (ℕ →₀ ℤ)) _ t dt
    _ CommGroup.isIndependentSet_range_freeBasisNat
    (fun _ ⟨n, hn⟩ ↦ hn ▸ CommGroup.orderOf_freeBasisNat_eq_zero n) _ hε

/-- Negative witness: the singleton `{Multiplicative.ofAdd (1 : ZMod 2)}` is not weak
`1`-Kronecker in the discrete topology. -/
theorem not_isWeakEpsKronecker_zmod_two :
    ¬ @IsWeakEpsKronecker (Multiplicative (ZMod 2)) _ ⊥
        ({Multiplicative.ofAdd (1 : ZMod 2)} : Set (Multiplicative (ZMod 2))) 1 := by
  intro h
  let w : _root_.Circle := _root_.Circle.exp (π / 2)
  obtain ⟨χ, -, hχ⟩ := h (fun _ ↦ w)
  have hχ1 := hχ ⟨Multiplicative.ofAdd 1, Set.mem_singleton _⟩
  have hw : (w : ℂ) = Complex.I := by
    simp [w, _root_.Circle.coe_exp, Complex.exp_mul_I, Complex.cos_pi_div_two,
      Complex.sin_pi_div_two]
  have hsq : (χ (Multiplicative.ofAdd (1 : ZMod 2)) : ℂ) ^ 2 = 1 := by
    have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, toAdd_one, two_nsmul]
      decide
    have hc : χ (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
      rw [← _root_.map_pow, h2, _root_.map_one]
    simpa [_root_.Circle.coe_pow] using congrArg (fun z : _root_.Circle ↦ (z : ℂ)) hc
  have hle_sq : ‖(w : ℂ) - (χ (Multiplicative.ofAdd (1 : ZMod 2)) : ℂ)‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg ((w : ℂ) - (χ (Multiplicative.ofAdd (1 : ZMod 2)) : ℂ))]
  rw [hw] at hle_sq
  rcases sq_eq_one_iff.mp hsq with hval | hval <;>
    rw [hval, ← Complex.normSq_eq_norm_sq] at hle_sq <;>
    · simp [Complex.normSq_apply] at hle_sq; norm_num at hle_sq

/-- Negative witness: `{Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (2 : ℤ)}` is not weak
`(1 / 2)`-Kronecker. -/
theorem not_isWeakEpsKronecker_int_pair :
    ¬ IsWeakEpsKronecker
        ({Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (2 : ℤ)} : Set (Multiplicative ℤ))
        (1 / 2) := by
  intro h
  let X : Set (Multiplicative ℤ) := {Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (2 : ℤ)}
  let φ : X → _root_.Circle := fun γ ↦ if γ.1 = Multiplicative.ofAdd (1 : ℤ) then 1 else -1
  obtain ⟨χ, hχ⟩ := (isWeakEpsKronecker_iff.mp h) φ
  have h1 : ‖(1 : ℂ) - (χ (Multiplicative.ofAdd 1) : ℂ)‖ ≤ 1 / 2 := by
    simpa [φ] using hχ ⟨Multiplicative.ofAdd 1, Set.mem_insert _ _⟩
  have hne : Multiplicative.ofAdd (2 : ℤ) ≠ Multiplicative.ofAdd (1 : ℤ) := fun heq ↦ by
    have h21 := Multiplicative.ofAdd.injective heq; omega
  have h2 : ‖((-1 : _root_.Circle) : ℂ) - (χ (Multiplicative.ofAdd 2) : ℂ)‖ ≤ 1 / 2 := by
    simpa [φ, hne] using hχ ⟨Multiplicative.ofAdd 2, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
  have hsq : χ (Multiplicative.ofAdd 2) = χ (Multiplicative.ofAdd 1) ^ (2 : ℤ) := by
    have heq : Multiplicative.ofAdd (2 : ℤ) = Multiplicative.ofAdd (1 : ℤ) ^ (2 : ℤ) := by
      apply Multiplicative.toAdd.injective; simp
    rw [heq, _root_.map_zpow]
  have hpow : ‖(1 : ℂ) - (χ (Multiplicative.ofAdd 2) : ℂ)‖ ≤ 1 := by
    have hle := Circle.norm_coe_zpow_sub_zpow_le (1 : _root_.Circle)
      (χ (Multiplicative.ofAdd 1)) 2
    have hna : ((2 : ℤ).natAbs : ℝ) = 2 := by norm_num
    rw [one_zpow, ← hsq, _root_.Circle.coe_one, hna] at hle; linarith
  have htri := norm_sub_le_norm_sub_add_norm_sub (1 : ℂ) (χ (Multiplicative.ofAdd 2) : ℂ)
    ((-1 : _root_.Circle) : ℂ)
  rw [norm_sub_rev (χ (Multiplicative.ofAdd 2) : ℂ)] at htri
  have htwo : ‖(1 : ℂ) - ((-1 : _root_.Circle) : ℂ)‖ = 2 := by norm_num
  linarith

/-- Negative witness: no set is weak `ε`-Kronecker on the empty target set `∅`. -/
@[simp]
theorem not_isWeakEpsKroneckerOn_empty {Γ : Type*} [_root_.CommGroup Γ] [TopologicalSpace Γ]
    (X : Set Γ) (ε : ℝ) :
    ¬ IsWeakEpsKroneckerOn X (∅ : Set (_root_.PontryaginDual Γ)) ε := fun h ↦
  let ⟨_, hχ, _⟩ := h (fun _ ↦ 1); hχ

end PontryaginDual

end PaperLib

end
