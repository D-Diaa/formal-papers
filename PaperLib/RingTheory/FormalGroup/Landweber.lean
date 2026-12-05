module

public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.FormalGroup.Height.Ideal
public import TauCeti.RingTheory.FormalGroup.LazardRing.Polynomial

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Regular.Flat
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.RingTheory.FormalGroup.LazardRing.NSMul
import TauCeti.RingTheory.FormalGroup.NSMul.BaseChange
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Landweber Regular Sequences, Prime Height Ideals, and Exact Modules

Triangular polynomial automorphisms along well-founded index sets
(`MvPolynomial.triangularAlgEquiv`),
polynomial quotients `LazardRing ⧸ formalGroup.heightIdeal p n ≃+*
MvPolynomial (LandweberRemainingVar p n) (ZMod p)`,
primality, strict monotonicity, and regularity of Landweber height ideals in `LazardRing`, and
permanence and separating witnesses for Landweber exact modules (`FormalGroup.IsLandweberExact`).

## Main declarations

- `MvPolynomial.triangularInvGen`, `MvPolynomial.triangularAlgEquiv`,
  `MvPolynomial.triangularAlgEquiv_X`, `MvPolynomial.triangularAlgEquiv_symm_X`.
- `FormalGroup.landweberSequence`, `FormalGroup.span_landweberSequence_eq_heightIdeal`.
- `TauCeti.LazardRing.instIsDomain`, `TauCeti.LazardRing.instCharZero`,
  `TauCeti.LazardRing.LandweberRemainingVar`, `TauCeti.LazardRing.landweberTriangularEquiv`,
  `TauCeti.LazardRing.quotientHeightIdealRingEquiv`, `TauCeti.LazardRing.isPrime_heightIdeal`,
  `TauCeti.LazardRing.heightIdeal_ne_top`,
  `TauCeti.LazardRing.coeff_prime_pow_nsmulSeries_notMem_heightIdeal`,
  `TauCeti.LazardRing.heightIdeal_strictMono`, `TauCeti.LazardRing.isRegular_landweberSequence`.
- `FormalGroup.IsLandweberExact`, `FormalGroup.isLandweberExact_iff_isSMulRegular`,
  `FormalGroup.isLandweberExact_iff_injective`, `LinearEquiv.isLandweberExact_iff`,
  `TauCeti.FormalGroupIso.coeff_nsmulSeries_mul_pow_sub_mem_heightIdeal`,
  `TauCeti.FormalGroupIso.isLandweberExact_iff`,
  `FormalGroup.IsLandweberExact.of_flat_of_isBaseChange`,
  `FormalGroup.IsLandweberExact.baseChange`, `FormalGroup.IsLandweberExact.of_flat`,
  `FormalGroup.isLandweberExact_prod_iff`, `FormalGroup.IsLandweberExact.prod`,
  `FormalGroup.isLandweberExact_directSum_iff`, `FormalGroup.IsLandweberExact.directSum`.
- `TauCeti.LazardRing.isLandweberExact_self`, `TauCeti.LazardRing.isLandweberExact_of_flat`,
  `FormalGroup.isLandweberExact_of_ratAlgebra`, `FormalGroup.isLandweberExact_𝔾ₘ_int`,
  `FormalGroup.not_isLandweberExact_𝔾ₘ_zmod`, `FormalGroup.not_isLandweberExact_𝔾ₐ_int`.
-/

public section

open scoped DirectSum Pointwise TensorProduct

/-! ### Triangular polynomial automorphisms -/

namespace MvPolynomial

section Triangular

variable {A σ : Type*} [CommRing A] [LT σ] [WellFoundedLT σ]

/-- Recursive inverse generator family `h : σ → MvPolynomial σ A` for a triangular family
`X k ↦ (u k : A) • X k + r k` along a well-founded strict relation `<` on `σ`. -/
noncomputable def triangularInvGen (u : σ → Aˣ) (r : σ → MvPolynomial σ A) :
    σ → MvPolynomial σ A :=
  WellFounded.fix wellFounded_lt fun k ih ↦ by
    classical
    exact ((u k)⁻¹ : Aˣ).val • (X k - aeval (fun i ↦ if hi : i < k then ih i hi else 0) (r k))

/-- Unfold one well-founded recursion step of `MvPolynomial.triangularInvGen`. -/
theorem triangularInvGen_def (u : σ → Aˣ) (r : σ → MvPolynomial σ A) (k : σ) :
    triangularInvGen u r k =
      ((u k)⁻¹ : Aˣ).val •
        (X k - aeval (by classical exact fun i ↦ if i < k then triangularInvGen u r i else 0)
          (r k)) := by
  rw [triangularInvGen, WellFounded.fix_eq]; classical congr!

/-- Under the triangularity hypothesis `∀ k i, i ∈ (r k).vars → i < k`, the inverse generator
`triangularInvGen u r k` satisfies `h k = (u k)⁻¹ • (X k - aeval h (r k))`. -/
theorem triangularInvGen_eq (u : σ → Aˣ) (r : σ → MvPolynomial σ A)
    (hr : ∀ (k i : σ), i ∈ (r k).vars → i < k) (k : σ) :
    triangularInvGen u r k =
      ((u k)⁻¹ : Aˣ).val • (X k - aeval (triangularInvGen u r) (r k)) := by
  rw [triangularInvGen, WellFounded.fix_eq]
  classical
  congr 2
  exact eval₂Hom_congr' rfl (fun i hi _ ↦ dite_eq_left (hr k i hi)) rfl

private lemma aeval_triangular_comp_invGen (u : σ → Aˣ) (r : σ → MvPolynomial σ A)
    (hr : ∀ (k i : σ), i ∈ (r k).vars → i < k) (k : σ) :
    aeval (fun j ↦ (u j : A) • X j + r j) (triangularInvGen u r k) = X k := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    rw [triangularInvGen_eq u r hr k, map_smul, map_sub, aeval_X]
    have hrk : aeval (fun j ↦ (u j : A) • X j + r j) (aeval (triangularInvGen u r) (r k)) =
        r k := by
      rw [comp_aeval_apply]
      exact (eval₂Hom_congr' rfl (fun i hi _ ↦ ih i (hr k i hi)) rfl).trans (aeval_X_left_apply _)
    rw [hrk, add_sub_cancel_right, smul_smul, Units.inv_mul, one_smul]

/-- **Triangular polynomial automorphism**: given units `u : σ → Aˣ` and polynomials
`r : σ → MvPolynomial σ A` over a commutative ring `A` indexed by `σ` with well-founded `<`
(including `σ = ℕ+`) such that every variable of `r k` satisfies `i < k`, the `A`-algebra
endomorphism sending `X k ↦ (u k : A) • X k + r k` is an `A`-algebra automorphism of
`MvPolynomial σ A` with explicit inverse `aeval (triangularInvGen u r)`. -/
noncomputable def triangularAlgEquiv (u : σ → Aˣ) (r : σ → MvPolynomial σ A)
    (hr : ∀ (k i : σ), i ∈ (r k).vars → i < k) : MvPolynomial σ A ≃ₐ[A] MvPolynomial σ A :=
  AlgEquiv.ofAlgHom (aeval fun k ↦ (u k : A) • X k + r k) (aeval (triangularInvGen u r))
    (algHom_ext fun k ↦ by simpa using aeval_triangular_comp_invGen u r hr k)
    (algHom_ext fun k ↦ by
      simp only [AlgHom.comp_apply, aeval_X, map_add, map_smul, AlgHom.id_apply]
      rw [triangularInvGen_eq u r hr k, smul_smul, Units.mul_inv, one_smul, sub_add_cancel])

/-- Unfold `MvPolynomial.triangularAlgEquiv` to its underlying forward `A`-algebra homomorphism. -/
theorem triangularAlgEquiv_def (u : σ → Aˣ) (r : σ → MvPolynomial σ A)
    (hr : ∀ (k i : σ), i ∈ (r k).vars → i < k) :
    (triangularAlgEquiv u r hr : MvPolynomial σ A →ₐ[A] MvPolynomial σ A) =
      aeval fun k ↦ (u k : A) • X k + r k := by rw [triangularAlgEquiv]; rfl

/-- Applying `triangularAlgEquiv u r hr` evaluates polynomials at `k ↦ u k • X k + r k`. -/
theorem triangularAlgEquiv_apply (u : σ → Aˣ) (r : σ → MvPolynomial σ A)
    (hr : ∀ (k i : σ), i ∈ (r k).vars → i < k) (p : MvPolynomial σ A) :
    triangularAlgEquiv u r hr p = aeval (fun k ↦ (u k : A) • X k + r k) p := by
  rw [triangularAlgEquiv]; rfl

/-- On indeterminates, `triangularAlgEquiv u r hr (X k) = u k • X k + r k`. -/
@[simp, grind =]
theorem triangularAlgEquiv_X (u : σ → Aˣ) (r : σ → MvPolynomial σ A)
    (hr : ∀ (k i : σ), i ∈ (r k).vars → i < k) (k : σ) :
    triangularAlgEquiv u r hr (X k) = (u k : A) • X k + r k := by simp [triangularAlgEquiv_apply]

/-- Applying `(triangularAlgEquiv u r hr).symm` evaluates polynomials at `triangularInvGen u r`. -/
theorem triangularAlgEquiv_symm_apply (u : σ → Aˣ) (r : σ → MvPolynomial σ A)
    (hr : ∀ (k i : σ), i ∈ (r k).vars → i < k) (p : MvPolynomial σ A) :
    (triangularAlgEquiv u r hr).symm p = aeval (triangularInvGen u r) p := by
  rw [triangularAlgEquiv]; rfl

/-- On indeterminates, `(triangularAlgEquiv u r hr).symm (X k) = triangularInvGen u r k`. -/
@[simp, grind =]
theorem triangularAlgEquiv_symm_X (u : σ → Aˣ) (r : σ → MvPolynomial σ A)
    (hr : ∀ (k i : σ), i ∈ (r k).vars → i < k) (k : σ) :
    (triangularAlgEquiv u r hr).symm (X k) = triangularInvGen u r k := by
  simp [triangularAlgEquiv_symm_apply]

/-- Recursive formula for `(triangularAlgEquiv u r hr).symm (X k)` in terms of `r k`. -/
theorem triangularAlgEquiv_symm_X_eq (u : σ → Aˣ) (r : σ → MvPolynomial σ A)
    (hr : ∀ (k i : σ), i ∈ (r k).vars → i < k) (k : σ) :
    (triangularAlgEquiv u r hr).symm (X k) =
      ((u k)⁻¹ : Aˣ).val • (X k - (triangularAlgEquiv u r hr).symm (r k)) := by
  rw [triangularAlgEquiv_symm_X, triangularInvGen_eq u r hr k, triangularAlgEquiv_symm_apply]

/-- The triangular automorphism with diagonal `1` and lower-order part `0` is the identity. -/
@[simp, grind =]
theorem triangularAlgEquiv_one_zero :
    triangularAlgEquiv (1 : σ → Aˣ) (0 : σ → MvPolynomial σ A) (by simp) = AlgEquiv.refl := by
  apply AlgEquiv.coe_toAlgHom_injective; ext k; simp

end Triangular

end MvPolynomial

/-! ### Landweber sequences of formal group laws -/

namespace FormalGroup

section LandweberSequence

variable {R : Type*} [CommRing R]

/-- The **Landweber sequence** `[v₀(F, p), v₁(F, p), …, v_{n - 1}(F, p)]` of length `n` at `p` for
a formal group law `F` over `R`, where `v_k(F, p) = [X^{p^k}]([p]_F(X))`. -/
noncomputable def landweberSequence (F : FormalGroup R) (p n : ℕ) : List R :=
  List.ofFn fun k : Fin n ↦ PowerSeries.coeff (p ^ (k : ℕ)) (F.nsmulSeries p)

/-- Unfold `FormalGroup.landweberSequence`. -/
theorem landweberSequence_def (F : FormalGroup R) (p n : ℕ) :
    F.landweberSequence p n =
      List.ofFn fun k : Fin n ↦ PowerSeries.coeff (p ^ (k : ℕ)) (F.nsmulSeries p) := by
  rw [landweberSequence]

/-- The length of `F.landweberSequence p n` is `n`. -/
@[simp, grind =]
theorem length_landweberSequence (F : FormalGroup R) (p n : ℕ) :
    (F.landweberSequence p n).length = n := by simp [landweberSequence_def]

/-- The `k`-th entry of `F.landweberSequence p n` is `[X^{p^k}]([p]_F(X))`. -/
@[simp, grind =]
theorem getElem_landweberSequence (F : FormalGroup R) (p n k : ℕ)
    (hk : k < (F.landweberSequence p n).length) :
    (F.landweberSequence p n)[k] = PowerSeries.coeff (p ^ k) (F.nsmulSeries p) := by
  simp [landweberSequence_def]

/-- The length-`0` Landweber sequence is empty. -/
@[simp, grind =]
theorem landweberSequence_zero (F : FormalGroup R) (p : ℕ) :
    F.landweberSequence p 0 = [] := by simp [landweberSequence_def]

/-- Extending `F.landweberSequence p n` to length `n + 1` appends `v_n(F, p)`. -/
theorem landweberSequence_succ (F : FormalGroup R) (p n : ℕ) :
    F.landweberSequence p (n + 1) =
      F.landweberSequence p n ++ [PowerSeries.coeff (p ^ n) (F.nsmulSeries p)] := by
  rw [landweberSequence_def, landweberSequence_def, List.ofFn_succ', List.concat_eq_append]; rfl

/-- Taking the first `k` entries of `F.landweberSequence p n` yields
`F.landweberSequence p (min k n)`. -/
@[simp, grind =]
theorem take_landweberSequence (F : FormalGroup R) (p n k : ℕ) :
    (F.landweberSequence p n).take k = F.landweberSequence p (min k n) :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

/-- Mapping `F.landweberSequence p n` along `φ : R →+* S` yields the Landweber sequence of
`F.map φ`. -/
@[simp, grind =]
theorem map_landweberSequence {S : Type*} [CommRing S] (F : FormalGroup R) (φ : R →+* S)
    (p n : ℕ) :
    (F.landweberSequence p n).map φ = (F.map φ).landweberSequence p n :=
  List.ext_getElem (by simp) fun k _ _ ↦ by simp [F.coeff_nsmulSeries_map φ p (p ^ k)]

/-- For a commutative formal group law `F` and a prime `p`, the ideal generated by the entries of
`F.landweberSequence p n` is the `n`-th height ideal `F.heightIdeal p n`. -/
theorem span_landweberSequence_eq_heightIdeal (F : FormalGroup R) [F.IsComm] {p : ℕ}
    (hp : p.Prime) (n : ℕ) :
    Ideal.ofList (F.landweberSequence p n) = F.heightIdeal p n := by
  rw [landweberSequence_def, Ideal.ofList_ofFn, F.heightIdeal_eq_span hp n]
  congr 1; ext x; simp [Fin.exists_iff]

end LandweberSequence

end FormalGroup

/-! ### Polynomial quotients, primality, and regularity in the Lazard ring -/

namespace TauCeti.LazardRing

/-- The Lazard ring is an integral domain, since it is isomorphic as a ring to `ℤ[x₁, x₂, …]`. -/
instance instIsDomain : IsDomain LazardRing :=
  Function.Injective.isDomain mvPolynomialEquiv.symm.toRingEquiv.toRingHom
    mvPolynomialEquiv.symm.injective

/-- The Lazard ring has characteristic zero, detected by its augmentation `LazardRing →+* ℤ`. -/
instance instCharZero : CharZero LazardRing :=
  ⟨fun a b h ↦ by simpa using congrArg augmentation h⟩

/-- Index subtype `S_{p, n} = {k ∈ ℕ+ | ∀ j, 1 ≤ j < n → k + 1 ≠ p^j}` of polynomial generators of
the Lazard ring remaining after quotienting by the `n`-th Landweber height ideal at `p`. -/
abbrev LandweberRemainingVar (p n : ℕ) : Type :=
  {k : ℕ+ // ∀ j : ℕ, 1 ≤ j → j < n → (k : ℕ) + 1 ≠ p ^ j}

private lemma killCompl_remaining_X (p n : ℕ) (s : LandweberRemainingVar p n) :
    MvPolynomial.killCompl (R := ZMod p)
      (f := (Subtype.val : LandweberRemainingVar p n → ℕ+)) Subtype.val_injective
      (MvPolynomial.X s.val) = MvPolynomial.X s := by
  simpa using MvPolynomial.killCompl_rename_app (R := ZMod p)
    (f := (Subtype.val : LandweberRemainingVar p n → ℕ+)) Subtype.val_injective (MvPolynomial.X s)

private noncomputable def polyModPRingHom (p : ℕ) :
    LazardRing →+* MvPolynomial ℕ+ (ZMod p) :=
  (MvPolynomial.map (Int.castRingHom (ZMod p))).comp mvPolynomialEquiv.symm.toRingEquiv.toRingHom

private lemma polyModPRingHom_generator (p : ℕ) (k : ℕ+) :
    polyModPRingHom p (generator k) = MvPolynomial.X k := by simp [polyModPRingHom]

private lemma mvPolynomialEquiv_symm_mem_idealOfVars {x : LazardRing}
    (hx : x ∈ augmentationIdeal) :
    mvPolynomialEquiv.symm x ∈ MvPolynomial.idealOfVars ℕ+ ℤ := by
  rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker, ← MvPolynomial.eval_zero]
  have hcomp : augmentation.comp mvPolynomialEquiv.toRingEquiv.toRingHom = MvPolynomial.eval 0 :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun k ↦ by
      simp [mem_augmentationIdeal.mp (generator_mem_augmentationIdeal k)]
  simpa [mem_augmentationIdeal.mp hx] using
    (RingHom.congr_fun hcomp (mvPolynomialEquiv.symm x)).symm

private lemma polyModPRingHom_mem_sq_idealOfVars {p : ℕ} [Fact p.Prime] {x : LazardRing}
    (hx : x ∈ Ideal.span {(p : LazardRing)} ⊔ augmentationIdeal ^ 2) :
    polyModPRingHom p x ∈ MvPolynomial.idealOfVars ℕ+ (ZMod p) ^ 2 := by
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
  rw [map_add]
  refine add_mem (by obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha; simp [polyModPRingHom]) ?_
  refine MvPolynomial.pow_idealOfVars_le_comap_map (Int.castRingHom (ZMod p)) 2 ?_
  rw [pow_two] at hb ⊢
  refine Submodule.mul_induction_on hb
    (fun _ hy _ hz ↦ by
      rw [map_mul]
      exact Ideal.mul_mem_mul (mvPolynomialEquiv_symm_mem_idealOfVars hy)
        (mvPolynomialEquiv_symm_mem_idealOfVars hz))
    fun _ _ hy hz ↦ by rw [map_add]; exact add_mem hy hz

private lemma polyModPRingHom_isWeightedHomogeneous {p m : ℕ} {x : LazardRing}
    (hx : x ∈ grading m) :
    (polyModPRingHom p x).IsWeightedHomogeneous (fun k : ℕ+ ↦ 2 * (k : ℕ)) m := by
  have hsymm : (mvPolynomialEquiv.symm x).IsWeightedHomogeneous (fun k : ℕ+ ↦ 2 * (k : ℕ)) m := by
    rwa [← mvPolynomialEquiv_mem_grading_iff, AlgEquiv.apply_symm_apply]
  exact fun d hd ↦ hsymm fun h0 ↦ hd (by simp [polyModPRingHom, MvPolynomial.coeff_map, h0])

private lemma vars_lt_of_isWeightedHomogeneous_of_mem_sq_idealOfVars {R : Type*} [CommSemiring R]
    {q : MvPolynomial ℕ+ R} {m : ℕ+}
    (hw : q.IsWeightedHomogeneous (fun k : ℕ+ ↦ 2 * (k : ℕ)) (2 * (m : ℕ)))
    (hsq : q ∈ MvPolynomial.idealOfVars ℕ+ R ^ 2)
    {i : ℕ+} (hi : i ∈ q.vars) : i < m := by
  obtain ⟨d, hd, hid⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hi
  have hdeg : 2 ≤ d.degree := (MvPolynomial.mem_pow_idealOfVars_iff 2 q).mp hsq d hd
  have hwt := hw (MvPolynomial.mem_support_iff.mp hd)
  have hdi : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hid)
  have hdeg_split : d i + ∑ k ∈ d.support.erase i, d k = d.degree := by
    rw [Finsupp.degree_apply]; exact Finset.add_sum_erase d.support d hid
  have hwt_split :
      2 * (d i * (i : ℕ)) + 2 * ∑ k ∈ d.support.erase i, d k * (k : ℕ) = 2 * (m : ℕ) := by
    have hraw :
        d i * (2 * (i : ℕ)) + ∑ k ∈ d.support.erase i, d k * (2 * (k : ℕ)) = 2 * (m : ℕ) := by
      rw [← hwt, Finsupp.weight_apply, Finsupp.sum]
      simpa [smul_eq_mul] using Finset.add_sum_erase d.support (fun k ↦ d k * (2 * (k : ℕ))) hid
    have hsum_even : ∑ k ∈ d.support.erase i, d k * (2 * (k : ℕ)) =
        2 * ∑ k ∈ d.support.erase i, d k * (k : ℕ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hrest : ∑ k ∈ d.support.erase i, d k ≤ ∑ k ∈ d.support.erase i, d k * (k : ℕ) :=
    Finset.sum_le_sum fun k _ ↦ Nat.le_mul_of_pos_right _ k.pos
  have hmain : (i : ℕ) + (d i - 1) ≤ d i * (i : ℕ) := by
    calc (i : ℕ) + (d i - 1) ≤ (i : ℕ) + (d i - 1) * (i : ℕ) :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_right _ i.pos) _
      _ = (1 + (d i - 1)) * (i : ℕ) := by ring
      _ = d i * (i : ℕ) := by rw [Nat.add_sub_of_le hdi]
  change (i : ℕ) < (m : ℕ); omega

private noncomputable def landweberUnit (p n : ℕ) (k : ℕ+) : (ZMod p)ˣ := by
  classical exact if ∀ j : ℕ, 1 ≤ j → j < n → (k : ℕ) + 1 ≠ p ^ j then 1 else -1

private noncomputable def landweberRem (p n : ℕ) (k : ℕ+) : MvPolynomial ℕ+ (ZMod p) := by
  classical
  exact if ∀ j : ℕ, 1 ≤ j → j < n → (k : ℕ) + 1 ≠ p ^ j then 0
    else polyModPRingHom p (PowerSeries.coeff ((k : ℕ) + 1) (formalGroup.nsmulSeries p)) +
      MvPolynomial.X k

private lemma vars_landweberRem_lt {p : ℕ} (hp : p.Prime) (n : ℕ) (k i : ℕ+)
    (hi : i ∈ (landweberRem p n k).vars) : i < k := by
  have : Fact p.Prime := ⟨hp⟩
  classical dsimp [landweberRem] at hi; split_ifs at hi with hk
  · simp at hi
  · push Not at hk; obtain ⟨j, _, _, hkj⟩ := hk
    have hsq : polyModPRingHom p (PowerSeries.coeff ((k : ℕ) + 1) (formalGroup.nsmulSeries p)) +
        MvPolynomial.X k ∈ MvPolynomial.idealOfVars ℕ+ (ZMod p) ^ 2 := by
      simpa only [map_add, polyModPRingHom_generator, ← hkj] using
        polyModPRingHom_mem_sq_idealOfVars (coeff_prime_pow_nsmulSeries_add_generator_mem hp hkj)
    have hgr : PowerSeries.coeff ((k : ℕ) + 1) (formalGroup.nsmulSeries p) ∈
        grading (2 * (k : ℕ)) := by simpa using coeff_nsmulSeries_mem_grading p ((k : ℕ) + 1)
    exact vars_lt_of_isWeightedHomogeneous_of_mem_sq_idealOfVars
      ((polyModPRingHom_isWeightedHomogeneous hgr).add
        (MvPolynomial.isWeightedHomogeneous_X (ZMod p) (fun m : ℕ+ ↦ 2 * (m : ℕ)) k)) hsq hi

/-- Triangular `ZMod p`-algebra automorphism of `MvPolynomial ℕ+ (ZMod p)` replacing each
polynomial variable `X (p^j - 1)` (`1 ≤ j < n`) by the mod-`p` image of `v_j` while fixing all
variables in `LandweberRemainingVar p n`. -/
noncomputable def landweberTriangularEquiv {p : ℕ} (hp : p.Prime) (n : ℕ) :
    MvPolynomial ℕ+ (ZMod p) ≃ₐ[ZMod p] MvPolynomial ℕ+ (ZMod p) :=
  MvPolynomial.triangularAlgEquiv (landweberUnit p n) (landweberRem p n)
    (vars_landweberRem_lt hp n)

/-- `landweberTriangularEquiv hp n` fixes every indeterminate in `LandweberRemainingVar p n`. -/
@[simp, grind =]
theorem landweberTriangularEquiv_X_of_remaining {p : ℕ} (hp : p.Prime) {n : ℕ}
    (s : LandweberRemainingVar p n) :
    landweberTriangularEquiv hp n (MvPolynomial.X s.val) = MvPolynomial.X s.val := by
  rw [landweberTriangularEquiv, MvPolynomial.triangularAlgEquiv_X, landweberUnit, landweberRem,
    ite_eq_left s.property, ite_eq_left s.property]
  simp

/-- `(landweberTriangularEquiv hp n).symm` fixes every indeterminate in
`LandweberRemainingVar p n`. -/
@[simp, grind =]
theorem landweberTriangularEquiv_symm_X_of_remaining {p : ℕ} (hp : p.Prime) {n : ℕ}
    (s : LandweberRemainingVar p n) :
    (landweberTriangularEquiv hp n).symm (MvPolynomial.X s.val) = MvPolynomial.X s.val := by
  rw [AlgEquiv.symm_apply_eq, landweberTriangularEquiv_X_of_remaining hp s]

private lemma landweberTriangularEquiv_X_of_pow {p : ℕ} (hp : p.Prime) {n j : ℕ}
    (hj₁ : 1 ≤ j) (hjn : j < n) (k : ℕ+) (hkj : (k : ℕ) + 1 = p ^ j) :
    landweberTriangularEquiv hp n (MvPolynomial.X k) =
      polyModPRingHom p (PowerSeries.coeff (p ^ j) (formalGroup.nsmulSeries p)) := by
  have hnot : ¬ ∀ j' : ℕ, 1 ≤ j' → j' < n → (k : ℕ) + 1 ≠ p ^ j' := fun h ↦ h j hj₁ hjn hkj
  rw [landweberTriangularEquiv, MvPolynomial.triangularAlgEquiv_X, landweberUnit, landweberRem,
    ite_eq_right hnot, ite_eq_right hnot, hkj]
  simp

private noncomputable def toRemainingPolyRingHom {p : ℕ} (hp : p.Prime) (n : ℕ) :
    LazardRing →+* MvPolynomial (LandweberRemainingVar p n) (ZMod p) :=
  (MvPolynomial.killCompl (R := ZMod p)
      (f := (Subtype.val : LandweberRemainingVar p n → ℕ+)) Subtype.val_injective).toRingHom.comp
    ((landweberTriangularEquiv hp n).symm.toRingEquiv.toRingHom.comp (polyModPRingHom p))

private lemma toRemainingPolyRingHom_eq_zero_of_mem {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∀ x ∈ formalGroup.heightIdeal p n, toRemainingPolyRingHom hp n x = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  suffices formalGroup.heightIdeal p n ≤ RingHom.ker (toRemainingPolyRingHom hp n) from
    fun _ hx ↦ this hx
  rw [formalGroup.heightIdeal_eq_span hp n, Ideal.span_le]
  rintro _ ⟨j, hj, rfl⟩
  rw [Set.mem_Iio] at hj
  rcases j.eq_zero_or_pos with rfl | hjpos
  · simp [SetLike.mem_coe, RingHom.mem_ker, toRemainingPolyRingHom, polyModPRingHom]
  · set k : ℕ+ := ⟨p ^ j - 1, Nat.sub_pos_of_lt (Nat.one_lt_pow hjpos.ne' hp.one_lt)⟩
    have hkj : (k : ℕ) + 1 = p ^ j := Nat.sub_add_cancel (Nat.one_le_pow j p hp.pos)
    have hsymm : (landweberTriangularEquiv hp n).symm
        (polyModPRingHom p (PowerSeries.coeff (p ^ j) (formalGroup.nsmulSeries p))) =
        MvPolynomial.X k :=
      (landweberTriangularEquiv hp n).symm_apply_eq.mpr
        (landweberTriangularEquiv_X_of_pow hp hjpos hj k hkj).symm
    change MvPolynomial.killCompl (R := ZMod p)
      (f := (Subtype.val : LandweberRemainingVar p n → ℕ+)) Subtype.val_injective
      ((landweberTriangularEquiv hp n).symm
        (polyModPRingHom p (PowerSeries.coeff (p ^ j) (formalGroup.nsmulSeries p)))) = 0
    rw [hsymm]
    exact MvPolynomial.killCompl_X_of_notMem_range Subtype.val_injective
      fun ⟨s, hs⟩ ↦ s.property j hjpos hj (hs ▸ hkj)

private noncomputable def zmodToQuotientHeightIdeal {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    ZMod p →+* LazardRing ⧸ formalGroup.heightIdeal p n :=
  (Ideal.Quotient.lift (Ideal.span {(p : ℤ)}) (Int.castRingHom _) fun _ ha ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, eq_intCast, Int.cast_natCast,
      ← map_natCast (Ideal.Quotient.mk (formalGroup.heightIdeal p n)),
      ← formalGroup.coeff_one_nsmulSeries p,
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (FormalGroup.coeff_nsmulSeries_mem_heightIdeal (Nat.one_lt_pow (by omega) hp.one_lt)),
      zero_mul]).comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom

private noncomputable def fromRemainingPolyRingHom {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    MvPolynomial (LandweberRemainingVar p n) (ZMod p) →+*
      LazardRing ⧸ formalGroup.heightIdeal p n :=
  MvPolynomial.eval₂Hom (zmodToQuotientHeightIdeal hp hn)
    fun s ↦ Ideal.Quotient.mk (formalGroup.heightIdeal p n) (generator s.val)

private lemma from_comp_lift_toRemainingPolyRingHom {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    (fromRemainingPolyRingHom hp hn).comp
        (Ideal.Quotient.lift (formalGroup.heightIdeal p n) (toRemainingPolyRingHom hp n)
          (toRemainingPolyRingHom_eq_zero_of_mem hp n)) =
      RingHom.id (LazardRing ⧸ formalGroup.heightIdeal p n) := by
  set I := formalGroup.heightIdeal p n
  set γ : MvPolynomial ℕ+ (ZMod p) →+* LazardRing ⧸ I :=
    MvPolynomial.eval₂Hom (zmodToQuotientHeightIdeal hp hn)
      fun k ↦ Ideal.Quotient.mk I (generator k)
  have hγ_poly : γ.comp (polyModPRingHom p) = Ideal.Quotient.mk I := by
    have hmv : (γ.comp (polyModPRingHom p)).comp mvPolynomialEquiv.toRingEquiv.toRingHom =
        (Ideal.Quotient.mk I).comp mvPolynomialEquiv.toRingEquiv.toRingHom :=
      MvPolynomial.ringHom_ext
        (fun _ ↦ by simp [γ, polyModPRingHom, zmodToQuotientHeightIdeal])
        (fun _ ↦ by simp [γ, polyModPRingHom])
    exact RingHom.ext fun x ↦ by simpa using RingHom.congr_fun hmv (mvPolynomialEquiv.symm x)
  have hγ_tri : (fromRemainingPolyRingHom hp hn).comp
      (MvPolynomial.killCompl (R := ZMod p)
        (f := (Subtype.val : LandweberRemainingVar p n → ℕ+))
        Subtype.val_injective).toRingHom =
      γ.comp (landweberTriangularEquiv hp n).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; obtain ⟨a, rfl⟩ := ZMod.intCast_surjective c; simp [fromRemainingPolyRingHom, γ]
    · intro k
      by_cases hk : ∀ j : ℕ, 1 ≤ j → j < n → (k : ℕ) + 1 ≠ p ^ j
      · let s : LandweberRemainingVar p n := ⟨k, hk⟩
        have hkill : MvPolynomial.killCompl (R := ZMod p)
            (f := (Subtype.val : LandweberRemainingVar p n → ℕ+)) Subtype.val_injective
            (MvPolynomial.X k) = MvPolynomial.X s := killCompl_remaining_X p n s
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hkill,
          RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv]
        change fromRemainingPolyRingHom hp hn (MvPolynomial.X s) =
          γ (landweberTriangularEquiv hp n (MvPolynomial.X s.val))
        rw [landweberTriangularEquiv_X_of_remaining hp s]
        simp [fromRemainingPolyRingHom, γ, s, I]
      · have hnotMem : k ∉ Set.range (Subtype.val : LandweberRemainingVar p n → ℕ+) := by
          rintro ⟨s, rfl⟩; exact hk s.property
        have hkill := MvPolynomial.killCompl_X_of_notMem_range (R := ZMod p)
          Subtype.val_injective hnotMem
        push Not at hk; obtain ⟨j, hj₁, hjn, hkj⟩ := hk
        have htri := landweberTriangularEquiv_X_of_pow hp hj₁ hjn k hkj
        have hv_mem : PowerSeries.coeff (p ^ j) (formalGroup.nsmulSeries p) ∈ I :=
          FormalGroup.coeff_nsmulSeries_mem_heightIdeal (Nat.pow_lt_pow_right hp.one_lt hjn)
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hkill, map_zero,
          RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv, htri]
        simpa [Ideal.Quotient.eq_zero_iff_mem.mpr hv_mem] using
          (RingHom.congr_fun hγ_poly
            (PowerSeries.coeff (p ^ j) (formalGroup.nsmulSeries p))).symm
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_)
  simp only [RingHom.comp_apply, Ideal.Quotient.lift_mk, RingHom.id_apply, toRemainingPolyRingHom]
  have h1 := RingHom.congr_fun hγ_tri
    ((landweberTriangularEquiv hp n).symm (polyModPRingHom p x))
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv, AlgEquiv.apply_symm_apply] at h1
  exact h1.trans (RingHom.congr_fun hγ_poly x)

private lemma lift_toRemainingPolyRingHom_comp_from {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    (Ideal.Quotient.lift (formalGroup.heightIdeal p n) (toRemainingPolyRingHom hp n)
        (toRemainingPolyRingHom_eq_zero_of_mem hp n)).comp (fromRemainingPolyRingHom hp hn) =
      RingHom.id (MvPolynomial (LandweberRemainingVar p n) (ZMod p)) :=
  MvPolynomial.ringHom_ext
    (fun c ↦ by
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective c
      simp [fromRemainingPolyRingHom, zmodToQuotientHeightIdeal,
        toRemainingPolyRingHom, polyModPRingHom])
    fun s ↦ by
      simp [fromRemainingPolyRingHom, toRemainingPolyRingHom, polyModPRingHom_generator,
        killCompl_remaining_X p n s]

/-- **Polynomial structure of Landweber height quotients**: for every prime `p` and `n ≥ 1`, the
quotient of the Lazard ring by its `n`-th height ideal `formalGroup.heightIdeal p n` is isomorphic
as a ring to the polynomial ring over `ZMod p` on `LandweberRemainingVar p n`. -/
noncomputable def quotientHeightIdealRingEquiv {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    (LazardRing ⧸ formalGroup.heightIdeal p n) ≃+*
      MvPolynomial (LandweberRemainingVar p n) (ZMod p) :=
  { Ideal.Quotient.lift (formalGroup.heightIdeal p n) (toRemainingPolyRingHom hp n)
      (toRemainingPolyRingHom_eq_zero_of_mem hp n) with
    invFun := fromRemainingPolyRingHom hp hn
    left_inv := fun x ↦ RingHom.congr_fun (from_comp_lift_toRemainingPolyRingHom hp hn) x
    right_inv := fun y ↦ RingHom.congr_fun (lift_toRemainingPolyRingHom_comp_from hp hn) y }

/-- Unfold `quotientHeightIdealRingEquiv` on residue classes of `LazardRing`. -/
theorem quotientHeightIdealRingEquiv_mk_def {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n)
    (x : LazardRing) :
    quotientHeightIdealRingEquiv hp hn
        (Ideal.Quotient.mk (formalGroup.heightIdeal p n) x) =
      MvPolynomial.killCompl (R := ZMod p)
        (f := (Subtype.val : LandweberRemainingVar p n → ℕ+)) Subtype.val_injective
        ((landweberTriangularEquiv hp n).symm
          (MvPolynomial.map (Int.castRingHom (ZMod p)) (mvPolynomialEquiv.symm x))) := by
  rw [quotientHeightIdealRingEquiv]; rfl

/-- `quotientHeightIdealRingEquiv hp hn` maps the quotient class of a remaining Lazard generator
`generator s.val` to the indeterminate `MvPolynomial.X s`. -/
@[simp, grind =]
theorem quotientHeightIdealRingEquiv_mk_generator {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n)
    (s : LandweberRemainingVar p n) :
    quotientHeightIdealRingEquiv hp hn
        (Ideal.Quotient.mk (formalGroup.heightIdeal p n) (generator s.val)) =
      MvPolynomial.X s := by
  change toRemainingPolyRingHom hp n (generator s.val) = MvPolynomial.X s
  simp [toRemainingPolyRingHom, polyModPRingHom_generator, killCompl_remaining_X p n s]

/-- `(quotientHeightIdealRingEquiv hp hn).symm` sends `MvPolynomial.X s` to the quotient class of
`generator s.val`. -/
@[simp, grind =]
theorem quotientHeightIdealRingEquiv_symm_X {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n)
    (s : LandweberRemainingVar p n) :
    (quotientHeightIdealRingEquiv hp hn).symm (MvPolynomial.X s) =
      Ideal.Quotient.mk (formalGroup.heightIdeal p n) (generator s.val) := by
  change fromRemainingPolyRingHom hp hn (MvPolynomial.X s) = _
  simp [fromRemainingPolyRingHom]

/-- **Primality of Landweber height ideals**: for every prime `p` and every `n : ℕ`, the `n`-th
height ideal `formalGroup.heightIdeal p n` of the universal commutative formal group law in the
Lazard ring is a prime ideal. -/
theorem isPrime_heightIdeal {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (formalGroup.heightIdeal p n).IsPrime := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [formalGroup.heightIdeal_zero]
    exact ⟨bot_ne_top, fun {a b} hab ↦ by simpa [Ideal.mem_bot] using hab⟩
  · have : Fact p.Prime := ⟨hp⟩
    have : IsDomain (LazardRing ⧸ formalGroup.heightIdeal p n) :=
      (quotientHeightIdealRingEquiv hp hn).toMulEquiv.isDomain _
    exact (Ideal.Quotient.isDomain_iff_prime (formalGroup.heightIdeal p n)).mp inferInstance

/-- Every height ideal `formalGroup.heightIdeal p n` at a prime `p` is a proper ideal of the
Lazard ring. -/
theorem heightIdeal_ne_top {p : ℕ} (hp : p.Prime) (n : ℕ) : formalGroup.heightIdeal p n ≠ ⊤ :=
  (isPrime_heightIdeal hp n).ne_top

private lemma aeval_ite_X_eq_zero {p : ℕ} {q : MvPolynomial ℕ+ (ZMod p)} (k : ℕ+)
    [DecidablePred (· = k)] (hvars : k ∉ q.vars) (hc0 : MvPolynomial.constantCoeff q = 0) :
    MvPolynomial.aeval (fun i ↦ if i = k then (Polynomial.X : Polynomial (ZMod p)) else 0) q =
      0 := by
  have hv : ∀ i ∈ q.vars, (if i = k then (Polynomial.X : Polynomial (ZMod p)) else 0) = 0 :=
    fun i hi ↦ ite_eq_right (ne_of_mem_of_not_mem hi hvars)
  rw [MvPolynomial.aeval_eq_constantCoeff_of_vars hv, hc0, map_zero]

/-- For every prime `p` and `n : ℕ`, Landweber's element `v_n = [X^{p^n}]([p]_{F_univ}(X))` does
not belong to `formalGroup.heightIdeal p n`. -/
theorem coeff_prime_pow_nsmulSeries_notMem_heightIdeal {p : ℕ} (hp : p.Prime) (n : ℕ) :
    PowerSeries.coeff (p ^ n) (formalGroup.nsmulSeries p) ∉ formalGroup.heightIdeal p n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [pow_zero, formalGroup.coeff_one_nsmulSeries, formalGroup.heightIdeal_zero, Ideal.mem_bot,
      Nat.cast_eq_zero]
    exact hp.ne_zero
  · have : Fact p.Prime := ⟨hp⟩
    set k : ℕ+ := ⟨p ^ n - 1, Nat.sub_pos_of_lt (Nat.one_lt_pow hn.ne' hp.one_lt)⟩
    have hkn : (k : ℕ) + 1 = p ^ n := Nat.sub_add_cancel (Nat.one_le_pow n p hp.pos)
    classical
    let ψ : MvPolynomial ℕ+ (ZMod p) →ₐ[ZMod p] Polynomial (ZMod p) :=
      MvPolynomial.aeval fun i ↦ if i = k then Polynomial.X else 0
    intro hmem
    have hkill_ideal : formalGroup.heightIdeal p n ≤
        RingHom.ker (ψ.toRingHom.comp (polyModPRingHom p)) := by
      rw [formalGroup.heightIdeal_eq_span hp n, Ideal.span_le]
      rintro _ ⟨j, hj, rfl⟩
      rw [Set.mem_Iio] at hj
      rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rcases j.eq_zero_or_pos with rfl | hjpos
      · simp [polyModPRingHom]
      · refine aeval_ite_X_eq_zero k (fun hkv ↦ ?_) ?_
        · obtain ⟨d, hd, hid⟩ := (MvPolynomial.mem_vars_iff_mem_support k).mp hkv
          have hwt := polyModPRingHom_isWeightedHomogeneous (p := p)
            (coeff_nsmulSeries_mem_grading p (p ^ j)) (MvPolynomial.mem_support_iff.mp hd)
          have hdi : 1 ≤ d k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hid)
          have hle : d k * (2 * (k : ℕ)) ≤ Finsupp.weight (fun m : ℕ+ ↦ 2 * (m : ℕ)) d := by
            rw [Finsupp.weight_apply, Finsupp.sum]
            simpa [smul_eq_mul] using
              Finset.single_le_sum (fun m _ ↦ Nat.zero_le (d m * (2 * (m : ℕ)))) hid
          have hbound : 2 * (k : ℕ) ≤ 2 * (p ^ j - 1) :=
            le_trans (le_trans (Nat.le_mul_of_pos_left _ hdi) hle) hwt.le
          have hlt : p ^ j < p ^ n := Nat.pow_lt_pow_right hp.one_lt hj
          have hposj : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
          omega
        · have haug := coeff_nsmulSeries_mem_augmentationIdeal p
            (Nat.one_lt_pow hjpos.ne' hp.one_lt).ne'
          have hker := (MvPolynomial.ker_constantCoeff (R := ℤ) (σ := ℕ+)).symm.le
            (mvPolynomialEquiv_symm_mem_idealOfVars haug)
          rw [RingHom.mem_ker] at hker; simp [polyModPRingHom, hker]
    set r := polyModPRingHom p (PowerSeries.coeff (p ^ n) (formalGroup.nsmulSeries p)) +
      MvPolynomial.X k
    have hrsq : r ∈ MvPolynomial.idealOfVars ℕ+ (ZMod p) ^ 2 := by
      simpa only [r, map_add, polyModPRingHom_generator] using
        polyModPRingHom_mem_sq_idealOfVars (coeff_prime_pow_nsmulSeries_add_generator_mem hp hkn)
    have hgr : PowerSeries.coeff (p ^ n) (formalGroup.nsmulSeries p) ∈ grading (2 * (k : ℕ)) := by
      simpa [← hkn] using coeff_nsmulSeries_mem_grading p (p ^ n)
    have hrw := (polyModPRingHom_isWeightedHomogeneous hgr).add
      (MvPolynomial.isWeightedHomogeneous_X (ZMod p) (fun m : ℕ+ ↦ 2 * (m : ℕ)) k)
    have hψr : ψ r = 0 := aeval_ite_X_eq_zero k
      (fun hkv ↦ (vars_lt_of_isWeightedHomogeneous_of_mem_sq_idealOfVars hrw hrsq hkv).ne rfl)
      (MvPolynomial.constantCoeff_eq r ▸
        (MvPolynomial.mem_pow_idealOfVars_iff' 2 r).mp hrsq 0 (by simp))
    have hmap := map_add ψ
      (polyModPRingHom p (PowerSeries.coeff (p ^ n) (formalGroup.nsmulSeries p))) (MvPolynomial.X k)
    have hvn0 : ψ (polyModPRingHom p (PowerSeries.coeff (p ^ n) (formalGroup.nsmulSeries p))) =
        0 := hkill_ideal hmem
    rw [hψr, hvn0, zero_add] at hmap
    have hX0 : (Polynomial.X : Polynomial (ZMod p)) = 0 := by simpa [ψ] using hmap.symm
    exact Polynomial.X_ne_zero hX0

/-- **Strict filtration of Landweber height ideals**: for every prime `p`, the height ideals
`formalGroup.heightIdeal p n` in the Lazard ring form a strictly increasing chain
`I₀ < I₁ < I₂ < ⋯`. -/
theorem heightIdeal_strictMono {p : ℕ} (hp : p.Prime) :
    StrictMono (formalGroup.heightIdeal p) := by
  refine strictMono_nat_of_lt_succ fun n ↦
    lt_of_le_of_ne (formalGroup.heightIdeal_mono n.le_succ) fun heq ↦ ?_
  exact coeff_prime_pow_nsmulSeries_notMem_heightIdeal hp n (heq ▸
    FormalGroup.coeff_nsmulSeries_mem_heightIdeal (Nat.pow_lt_pow_right hp.one_lt n.lt_succ_self))

/-- **Regularity of the universal Landweber sequence**: for every prime `p` and `n : ℕ`, the
Landweber sequence `formalGroup.landweberSequence p n = [p, v₁, …, v_{n - 1}]` is a regular
sequence on `LazardRing`. -/
theorem isRegular_landweberSequence {p : ℕ} (hp : p.Prime) (n : ℕ) :
    RingTheory.Sequence.IsRegular LazardRing (formalGroup.landweberSequence p n) := by
  refine ⟨⟨fun k hk ↦ ?_⟩, ?_⟩
  · rw [FormalGroup.length_landweberSequence] at hk
    rw [FormalGroup.getElem_landweberSequence, FormalGroup.take_landweberSequence,
      Nat.min_eq_left hk.le, FormalGroup.span_landweberSequence_eq_heightIdeal formalGroup hp k,
      Ideal.smul_eq_mul, Ideal.mul_top]
    set I := formalGroup.heightIdeal p k
    have : I.IsPrime := isPrime_heightIdeal hp k
    have hne : Ideal.Quotient.mk I (PowerSeries.coeff (p ^ k) (formalGroup.nsmulSeries p)) ≠ 0 :=
      fun h0 ↦ coeff_prime_pow_nsmulSeries_notMem_heightIdeal hp k
        (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    exact fun _ _ hxy ↦ mul_right_injective₀ hne
      (by simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using hxy)
  · rw [FormalGroup.span_landweberSequence_eq_heightIdeal formalGroup hp n, Ideal.smul_eq_mul,
      Ideal.mul_top]
    exact (heightIdeal_ne_top hp n).symm

end TauCeti.LazardRing

/-! ### Landweber exact modules -/

namespace FormalGroup

section LandweberExact

variable {R : Type*} [CommRing R]

/-- An `R`-module `M` is **Landweber exact** for a formal group law `F` over `R` if for every prime
`p` and every `n : ℕ`, the Landweber sequence `F.landweberSequence p n` is weakly `M`-regular. -/
def IsLandweberExact (F : FormalGroup R) (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  ∀ p : ℕ, p.Prime → ∀ n : ℕ, RingTheory.Sequence.IsWeaklyRegular M (F.landweberSequence p n)

/-- Unfold `FormalGroup.IsLandweberExact`. -/
theorem isLandweberExact_def (F : FormalGroup R) (M : Type*) [AddCommGroup M] [Module R M] :
    F.IsLandweberExact M ↔
      ∀ p : ℕ, p.Prime → ∀ n : ℕ, RingTheory.Sequence.IsWeaklyRegular M (F.landweberSequence p n) :=
  Iff.rfl

/-- A Landweber exact module makes every finite Landweber sequence weakly regular. -/
theorem IsLandweberExact.isWeaklyRegular_landweberSequence {F : FormalGroup R} {M : Type*}
    [AddCommGroup M] [Module R M] (h : F.IsLandweberExact M) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular M (F.landweberSequence p n) := h p hp n

/-- Every subsingleton `R`-module is Landweber exact for any formal group law over `R`. -/
theorem isLandweberExact_of_subsingleton (F : FormalGroup R) (M : Type*) [AddCommGroup M]
    [Module R M] [Subsingleton M] : F.IsLandweberExact M :=
  fun p _ n ↦ RingTheory.Sequence.IsWeaklyRegular.of_subsingleton (F.landweberSequence p n)

/-- **Idealwise regularity characterization of Landweber exactness**: for a commutative formal
group law `F`, an `R`-module `M` is Landweber exact for `F` if and only if for every prime `p` and
every `k : ℕ`, `v_k(F, p)` is regular on `M ⧸ I_k(F, p) M`. -/
theorem isLandweberExact_iff_isSMulRegular {F : FormalGroup R} [F.IsComm] {M : Type*}
    [AddCommGroup M] [Module R M] :
    F.IsLandweberExact M ↔
      ∀ p : ℕ, p.Prime → ∀ k : ℕ,
        IsSMulRegular (M ⧸ (F.heightIdeal p k • (⊤ : Submodule R M)))
          (PowerSeries.coeff (p ^ k) (F.nsmulSeries p)) := by
  have heq {p n k : ℕ} (hp : p.Prime) (hk : k ≤ n) :
      Ideal.ofList ((F.landweberSequence p n).take k) • (⊤ : Submodule R M) =
        F.heightIdeal p k • ⊤ := by
    rw [take_landweberSequence, Nat.min_eq_left hk, F.span_landweberSequence_eq_heightIdeal hp k]
  refine ⟨fun h p hp k ↦ ?_, fun h p hp n ↦ ⟨fun k hk ↦ ?_⟩⟩
  · have hreg := (h p hp (k + 1)).regular_mod_prev k (by simp)
    rw [getElem_landweberSequence] at hreg
    exact ((Submodule.quotEquivOfEq _ _ (heq hp k.le_succ)).isSMulRegular_congr _).mp hreg
  · rw [length_landweberSequence] at hk; rw [getElem_landweberSequence]
    exact ((Submodule.quotEquivOfEq _ _ (heq hp hk.le)).isSMulRegular_congr _).mpr (h p hp k)

/-- **Idealwise injectivity characterization of Landweber exactness**: for a commutative formal
group law `F`, an `R`-module `M` is Landweber exact for `F` if and only if for every prime `p` and
every `k : ℕ`, scalar multiplication by `v_k(F, p)` on `M ⧸ I_k(F, p) M` is injective. -/
theorem isLandweberExact_iff_injective {F : FormalGroup R} [F.IsComm] {M : Type*}
    [AddCommGroup M] [Module R M] :
    F.IsLandweberExact M ↔
      ∀ p : ℕ, p.Prime → ∀ k : ℕ,
        Function.Injective
          (fun x : M ⧸ (F.heightIdeal p k • (⊤ : Submodule R M)) ↦
            PowerSeries.coeff (p ^ k) (F.nsmulSeries p) • x) :=
  isLandweberExact_iff_isSMulRegular

end LandweberExact

end FormalGroup

/-- Landweber exactness is invariant under `R`-linear equivalences of modules. -/
theorem LinearEquiv.isLandweberExact_iff {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (F : FormalGroup R) :
    F.IsLandweberExact M ↔ F.IsLandweberExact N :=
  forall_congr' fun p ↦ imp_congr_right fun _ ↦
    forall_congr' fun n ↦ e.isWeaklyRegular_congr (F.landweberSequence p n)

namespace TauCeti.FormalGroupIso

/-- Given an isomorphism `e : F ≃ G` of formal group laws over `R` with linear coefficient `u`,
the degree-`p^k` coefficients of `[p]_F` and `[p]_G` satisfy
`v_k(G, p) * u^{p^k} - u * v_k(F, p) ∈ F.heightIdeal p k`. -/
theorem coeff_nsmulSeries_mul_pow_sub_mem_heightIdeal {R : Type*} [CommRing R]
    {F G : FormalGroup R} (e : FormalGroupIso F G) (p k : ℕ) :
    PowerSeries.coeff (p ^ k) (G.nsmulSeries p) *
        PowerSeries.coeff 1 e.toHom.toPowerSeries ^ (p ^ k) -
      PowerSeries.coeff 1 e.toHom.toPowerSeries *
        PowerSeries.coeff (p ^ k) (F.nsmulSeries p) ∈ F.heightIdeal p k := by
  set I := F.heightIdeal p k
  set π := Ideal.Quotient.mk I
  have hFord : ((p ^ k : ℕ) : ℕ∞) ≤ ((F.map π).nsmulSeries p).order :=
    (FormalGroup.heightIdeal_le_ker_iff π).mp (by rw [Ideal.mk_ker])
  have hGord : ((p ^ k : ℕ) : ℕ∞) ≤ ((G.map π).nsmulSeries p).order :=
    (FormalGroup.heightIdeal_le_ker_iff π).mp (by rw [Ideal.mk_ker, ← e.heightIdeal_eq p k])
  have hrel := (e.map π).toHom.coeff_nsmulSeries_mul_coeff_one_pow_of_le_order p hFord hGord
  simp only [map_toHom, FormalGroupHom.map_toPowerSeries, PowerSeries.coeff_map,
    FormalGroup.coeff_nsmulSeries_map] at hrel
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, map_pow, hrel, sub_self]

/-- **Isomorphism invariance of Landweber exactness**: if `e : F ≃ G` is an isomorphism of
commutative formal group laws over `R`, then an `R`-module `M` is Landweber exact for `F` if and
only if it is Landweber exact for `G`. -/
theorem isLandweberExact_iff {R M : Type*} [CommRing R] {F G : FormalGroup R} [F.IsComm]
    [G.IsComm] [AddCommGroup M] [Module R M] (e : FormalGroupIso F G) :
    F.IsLandweberExact M ↔ G.IsLandweberExact M := by
  suffices h : ∀ {F G : FormalGroup R} [F.IsComm] [G.IsComm],
      FormalGroupIso F G → F.IsLandweberExact M → G.IsLandweberExact M from ⟨h e, h e.symm⟩
  intro F G _ _ e hF
  rw [FormalGroup.isLandweberExact_iff_injective] at hF ⊢
  intro p hp k
  rw [← e.heightIdeal_eq p k]
  set I := F.heightIdeal p k
  set Q := M ⧸ (I • (⊤ : Submodule R M))
  set u := PowerSeries.coeff 1 e.toHom.toPowerSeries
  have hmem := e.coeff_nsmulSeries_mul_pow_sub_mem_heightIdeal p k
  have hact (q : Q) : (PowerSeries.coeff (p ^ k) (G.nsmulSeries p) * u ^ (p ^ k)) • q =
      (u * PowerSeries.coeff (p ^ k) (F.nsmulSeries p)) • q := by
    refine sub_eq_zero.mp ?_
    rw [← sub_smul]
    refine Submodule.Quotient.induction_on _ q fun _ ↦ ?_
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hmem Submodule.mem_top
  intro q₁ q₂ hq
  dsimp only at hq
  refine hF p hp k (e.isUnit_coeff_one.smul_left_cancel.mp ?_)
  rw [← mul_smul, ← mul_smul, ← hact q₁, ← hact q₂, mul_comm _ (u ^ (p ^ k)), mul_smul, hq,
    ← mul_smul]

end TauCeti.FormalGroupIso

namespace FormalGroup

section Permanence

variable {R : Type*} [CommRing R]

/-- **Flat base-change permanence along `IsBaseChange`**: if `M` is Landweber exact for `F`, `S` is
a flat `R`-algebra, and `f : M →ₗ[R] N` exhibits `N` as the base change of `M` to `S`, then `N` is
Landweber exact for `F.map (algebraMap R S)`. -/
theorem IsLandweberExact.of_flat_of_isBaseChange {S : Type*} [CommRing S] [Algebra R S]
    [Module.Flat R S] {F : FormalGroup R} {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N] {f : M →ₗ[R] N}
    (hf : IsBaseChange S f) (h : F.IsLandweberExact M) :
    (F.map (algebraMap R S)).IsLandweberExact N := fun p hp n ↦ by
  rw [← F.map_landweberSequence (algebraMap R S) p n]
  exact (h p hp n).of_flat_of_isBaseChange hf

/-- **Flat base-change permanence**: if `M` is Landweber exact for `F` and `S` is a flat
`R`-algebra, then `S ⊗[R] M` is Landweber exact for `F.map (algebraMap R S)`. -/
theorem IsLandweberExact.baseChange {S : Type*} [CommRing S] [Algebra R S] [Module.Flat R S]
    {F : FormalGroup R} {M : Type*} [AddCommGroup M] [Module R M] (h : F.IsLandweberExact M) :
    (F.map (algebraMap R S)).IsLandweberExact (S ⊗[R] M) :=
  h.of_flat_of_isBaseChange (TensorProduct.isBaseChange R M S)

/-- **Flat module permanence**: if the base ring `R` is Landweber exact for `F`, then every flat
`R`-module `M` is Landweber exact for `F`. -/
theorem IsLandweberExact.of_flat {F : FormalGroup R} {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Flat R M] (h : F.IsLandweberExact R) : F.IsLandweberExact M := fun p hp n ↦
  ((TensorProduct.lid R M).isWeaklyRegular_congr (F.landweberSequence p n)).mp
    ((h p hp n).isWeaklyRegular_rTensor (M₂ := M))

private lemma map_mem_ideal_smul_top {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (f : A →ₗ[R] B) {J : Ideal R} {x : A}
    (hx : x ∈ J • (⊤ : Submodule R A)) : f x ∈ J • (⊤ : Submodule R B) :=
  Submodule.smul_induction_on hx
    (fun _ hr _ _ ↦ by rw [_root_.map_smul]; exact Submodule.smul_mem_smul hr Submodule.mem_top)
    fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂

private lemma prod_mem_ideal_smul_top_iff {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (J : Ideal R) (x : M × N) :
    x ∈ J • (⊤ : Submodule R (M × N)) ↔
      x.1 ∈ J • (⊤ : Submodule R M) ∧ x.2 ∈ J • (⊤ : Submodule R N) :=
  ⟨fun hx ↦ ⟨map_mem_ideal_smul_top (LinearMap.fst R M N) hx,
      map_mem_ideal_smul_top (LinearMap.snd R M N) hx⟩,
    fun ⟨hx₁, hx₂⟩ ↦ by
      simpa using add_mem (map_mem_ideal_smul_top (LinearMap.inl R M N) hx₁)
        (map_mem_ideal_smul_top (LinearMap.inr R M N) hx₂)⟩

private lemma isWeaklyRegular_prod_iff {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (rs : List R) :
    RingTheory.Sequence.IsWeaklyRegular (M × N) rs ↔
      RingTheory.Sequence.IsWeaklyRegular M rs ∧ RingTheory.Sequence.IsWeaklyRegular N rs := by
  simp only [RingTheory.Sequence.isWeaklyRegular_iff, ← forall_and]
  refine forall_congr' fun i ↦ forall_congr' fun _ ↦ ?_
  simp only [isSMulRegular_quotient_iff_mem_of_smul_mem, prod_mem_ideal_smul_top_iff]
  exact ⟨fun h ↦ ⟨fun m hm ↦ (h (m, 0) (by simpa using hm)).1,
      fun n hn ↦ (h (0, n) (by simpa using hn)).2⟩,
    fun ⟨hm, hn⟩ x hx ↦ ⟨hm x.1 hx.1, hn x.2 hx.2⟩⟩

/-- A binary product `M × N` is Landweber exact for `F` if and only if both `M` and `N` are. -/
@[simp, grind =]
theorem isLandweberExact_prod_iff {F : FormalGroup R} {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] :
    F.IsLandweberExact (M × N) ↔ F.IsLandweberExact M ∧ F.IsLandweberExact N := by
  simp only [isLandweberExact_def, isWeaklyRegular_prod_iff]
  exact ⟨fun h ↦ ⟨fun p hp n ↦ (h p hp n).1, fun p hp n ↦ (h p hp n).2⟩,
    fun ⟨hM, hN⟩ p hp n ↦ ⟨hM p hp n, hN p hp n⟩⟩

/-- **Binary product permanence**: the product of two Landweber exact `R`-modules is Landweber
exact. -/
theorem IsLandweberExact.prod {F : FormalGroup R} {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (hM : F.IsLandweberExact M) (hN : F.IsLandweberExact N) :
    F.IsLandweberExact (M × N) :=
  isLandweberExact_prod_iff.mpr ⟨hM, hN⟩

private lemma directSum_mem_ideal_smul_top_iff {ι : Type*} {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (J : Ideal R) (x : ⨁ i, M i) :
    x ∈ J • (⊤ : Submodule R (⨁ i, M i)) ↔
      ∀ i, DirectSum.component R ι M i x ∈ J • (⊤ : Submodule R (M i)) := by
  refine ⟨fun hx i ↦ map_mem_ideal_smul_top (DirectSum.component R ι M i) hx, fun hx ↦ ?_⟩
  classical
  rw [← DirectSum.sum_support_of x]
  exact sum_mem fun i _ ↦ map_mem_ideal_smul_top (DirectSum.lof R ι M i) (hx i)

private lemma isWeaklyRegular_directSum_iff {ι : Type*} {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (rs : List R) :
    RingTheory.Sequence.IsWeaklyRegular (⨁ i, M i) rs ↔
      ∀ i, RingTheory.Sequence.IsWeaklyRegular (M i) rs := by
  simp only [RingTheory.Sequence.isWeaklyRegular_iff, isSMulRegular_quotient_iff_mem_of_smul_mem,
    directSum_mem_ideal_smul_top_iff]
  refine ⟨fun h i k hk m hm ↦ ?_, fun h k hk x hx i ↦
    h i k hk (DirectSum.component R ι M i x) (by simpa [_root_.map_smul] using hx i)⟩
  classical
  simpa using h k hk (DirectSum.lof R ι M i m) (fun j ↦ by
    rw [_root_.map_smul]
    by_cases hij : i = j
    · subst hij; simpa using hm
    · rw [DirectSum.component.of, dite_eq_right hij, smul_zero]; exact zero_mem _) i

/-- A direct sum `⨁ i, M i` is Landweber exact for `F` if and only if each summand `M i` is. -/
theorem isLandweberExact_directSum_iff {F : FormalGroup R} {ι : Type*} {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    F.IsLandweberExact (⨁ i, M i) ↔ ∀ i, F.IsLandweberExact (M i) := by
  simp only [isLandweberExact_def, isWeaklyRegular_directSum_iff]
  exact ⟨fun h i p hp n ↦ h p hp n i, fun h p hp n i ↦ h i p hp n⟩

/-- **Direct sum permanence**: any direct sum of Landweber exact `R`-modules is Landweber exact. -/
theorem IsLandweberExact.directSum {F : FormalGroup R} {ι : Type*} {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (h : ∀ i, F.IsLandweberExact (M i)) :
    F.IsLandweberExact (⨁ i, M i) :=
  isLandweberExact_directSum_iff.mpr h

end Permanence

end FormalGroup

/-! ### Positive and negative Landweber exactness witnesses -/

namespace TauCeti.LazardRing

/-- **Universal positive witness**: the Lazard ring `LazardRing` is Landweber exact for the
universal commutative formal group law `formalGroup`. -/
theorem isLandweberExact_self : formalGroup.IsLandweberExact LazardRing :=
  fun _ hp n ↦ (isRegular_landweberSequence hp n).toIsWeaklyRegular

/-- Every flat module over `LazardRing` is Landweber exact for the universal commutative formal
group law `formalGroup`. -/
theorem isLandweberExact_of_flat {M : Type*} [AddCommGroup M] [Module LazardRing M]
    [Module.Flat LazardRing M] : formalGroup.IsLandweberExact M :=
  isLandweberExact_self.of_flat

end TauCeti.LazardRing

namespace FormalGroup

/-- **Rational positive witness**: over any commutative `ℚ`-algebra `R`, every `R`-module `M` is
Landweber exact for every commutative formal group law `F` over `R`. -/
theorem isLandweberExact_of_ratAlgebra {R M : Type*} [CommRing R] [Algebra ℚ R]
    {F : FormalGroup R} [F.IsComm] [AddCommGroup M] [Module R M] :
    F.IsLandweberExact M := by
  rw [isLandweberExact_iff_injective]
  intro p hp k
  have hp_unit : IsUnit (p : R) := by
    rw [← map_natCast (algebraMap ℚ R) p]
    exact IsUnit.map (algebraMap ℚ R) (IsUnit.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero))
  rcases k with _ | k
  · rw [pow_zero, F.coeff_one_nsmulSeries]
    exact fun _ _ hxy ↦ hp_unit.smul_left_cancel.mp hxy
  · have htop : F.heightIdeal p (k + 1) = ⊤ := by
      rw [← top_le_iff, ← Ideal.span_singleton_eq_top.mpr hp_unit, ← F.heightIdeal_one hp]
      exact F.heightIdeal_mono (Nat.succ_pos k)
    have : Subsingleton (M ⧸ (F.heightIdeal p (k + 1) • (⊤ : Submodule R M))) := by
      simp [htop, Submodule.Quotient.subsingleton_iff]
    exact fun _ _ _ ↦ Subsingleton.elim _ _

/-- **Multiplicative positive witness**: `ℤ` is Landweber exact for the multiplicative formal
group law `𝔾ₘ` over `ℤ`. -/
theorem isLandweberExact_𝔾ₘ_int : (𝔾ₘ : FormalGroup ℤ).IsLandweberExact ℤ := by
  rw [isLandweberExact_iff_isSMulRegular]
  intro p hp k
  match k with
  | 0 =>
    have h0_sub : (𝔾ₘ : FormalGroup ℤ).heightIdeal p 0 • (⊤ : Submodule ℤ ℤ) = ⊥ := by simp
    rw [pow_zero, (𝔾ₘ : FormalGroup ℤ).coeff_one_nsmulSeries p, h0_sub,
      isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro x hx
    rw [Submodule.mem_bot, smul_eq_mul, mul_eq_zero] at hx
    exact hx.resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)
  | 1 =>
    have hcoeff : PowerSeries.coeff (p ^ 1) ((𝔾ₘ : FormalGroup ℤ).nsmulSeries p) = 1 := by
      rw [pow_one, nsmulSeries_𝔾ₘ, map_sub, add_comm, add_pow]
      simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one, hp.ne_zero]
    rw [hcoeff]; intro x y hxy; simpa using hxy
  | k + 2 =>
    have htop := heightIdeal_𝔾ₘ_eq_top (R := ℤ) hp.one_lt (n := k + 2) (by omega)
    have hsub : (𝔾ₘ : FormalGroup ℤ).heightIdeal p (k + 2) • (⊤ : Submodule ℤ ℤ) = ⊤ := by
      simp [htop]
    have : Subsingleton (ℤ ⧸ ((𝔾ₘ : FormalGroup ℤ).heightIdeal p (k + 2) • (⊤ : Submodule ℤ ℤ))) :=
      Submodule.Quotient.subsingleton_iff.mpr hsub
    exact fun _ _ _ ↦ Subsingleton.elim _ _

/-- **Torsion negative witness**: for every prime `p`, the `ℤ`-module `ZMod p` is not Landweber
exact for `𝔾ₘ` over `ℤ` (failing at `k = 0`). -/
theorem not_isLandweberExact_𝔾ₘ_zmod (p : ℕ) [Fact p.Prime] :
    ¬ (𝔾ₘ : FormalGroup ℤ).IsLandweberExact (ZMod p) := by
  intro h
  have h0 := isLandweberExact_iff_isSMulRegular.mp h p Fact.out 0
  have h0_sub : (𝔾ₘ : FormalGroup ℤ).heightIdeal p 0 • (⊤ : Submodule ℤ (ZMod p)) = ⊥ := by simp
  rw [pow_zero, (𝔾ₘ : FormalGroup ℤ).coeff_one_nsmulSeries p, h0_sub,
    isSMulRegular_quotient_iff_mem_of_smul_mem] at h0
  exact one_ne_zero ((Submodule.mem_bot ℤ).mp (h0 1 (by simp [zsmul_eq_mul])))

/-- **Additive negative witness**: `ℤ` is not Landweber exact for the additive formal group law
`𝔾ₐ` over `ℤ` (failing at `k = 1`). -/
theorem not_isLandweberExact_𝔾ₐ_int : ¬ (𝔾ₐ : FormalGroup ℤ).IsLandweberExact ℤ := by
  intro h
  have h1 := isLandweberExact_iff_isSMulRegular.mp h 2 Nat.prime_two 1
  have hcoeff : PowerSeries.coeff (2 ^ 1) ((𝔾ₐ : FormalGroup ℤ).nsmulSeries 2) = 0 := by
    simp [nsmulSeries_𝔾ₐ, PowerSeries.coeff_X]
  have hI : (𝔾ₐ : FormalGroup ℤ).heightIdeal 2 1 = Ideal.span {(2 : ℤ)} :=
    heightIdeal_𝔾ₐ (by decide) (by decide)
  rw [hcoeff, hI, Ideal.smul_eq_mul, Ideal.mul_top,
    isSMulRegular_quotient_iff_mem_of_smul_mem] at h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (h1 1 (by simp))
  omega

end FormalGroup
