module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import PaperLib.LinearAlgebra.IntegralLattice.Gluing.Stabilizer
public import TauCeti.LinearAlgebra.IntegralLattice.CarrierDilation
public import TauCeti.NumberTheory.IntegralLattice.JordanSplitting
public import TauCeti.NumberTheory.IntegralLattice.Localization.Discriminant.Form

import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.Henselian
import TauCeti.LinearAlgebra.BilinearForm.Even.Basic
import TauCeti.LinearAlgebra.BilinearForm.Even.Henselian
import TauCeti.LinearAlgebra.BilinearForm.Henselian
import TauCeti.LinearAlgebra.BilinearForm.LocalRing
import TauCeti.LinearAlgebra.BilinearForm.Modular
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.Prod
import TauCeti.LinearAlgebra.IntegralLattice.Examples
import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Signature
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.LinearAlgebra.Submodule.Compl
import TauCeti.NumberTheory.IntegralLattice.Localization.Ideals
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RatCast
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Local Hyperbolic Splitting, Discriminant Torsion Length, and Congruence Refinement

This file develops four interconnected arithmetic tools for nondegenerate integral lattices over
`ℤ` and their `p`-adic localizations over `ℤ_[p]`:

1. **Discriminant `p`-torsion length and Jordan unimodular rank**:
   the `p`-torsion subgroup `L.discriminantPTorsion p := {x ∈ A_L | p • x = 0}` is an
   `𝔽_p`-vector space of dimension `L.discriminantPLength p` with
   `Nat.card (L.discriminantPTorsion p) = p ^ L.discriminantPLength p`. For any Jordan splitting
   `L_p = ⨁_i N_i` of `L.localIntegralForm p`, the unimodular constituent `N 0` satisfies
   `Module.finrank ℤ_[p] (N 0) + L.discriminantPLength p = Module.finrank ℤ L`.
2. **Local `p`-adic hyperbolic plane splitting** (Nikulin, Corollary 1.9.3):
   we define the standard hyperbolic form `hyperbolicPlaneLocalPow p k` of rank `2 k` on
   `(Fin k × Fin 2 → ℤ_[p])` and the local splitting predicate `L.SplitsLocalHyperbolic p k`,
   prove its monotonicity and isometry invariance, and establish:
   - at odd primes `p ≠ 2`: `2 * k + 1 ≤ rk L - ℓ_p(A_L)` implies `L.SplitsLocalHyperbolic p k`;
   - at `p = 2` (even lattices): `2 * k + 2 ≤ rk L - ℓ_2(A_L)` implies
     `L.SplitsLocalHyperbolic 2 k`;
   - at `p = 2` (even lattices, sharp boundary `rk L - ℓ_2(A_L) = 2 * k`, `1 ≤ k`): if there exists
     `z ∈ A_L[2]` with `2 • q_L(z) ≠ 0`, then `L.SplitsLocalHyperbolic 2 k`;
   - combined rank-`≥ 12` corollary: `L.SplitsLocalHyperbolic p 3` at every prime `p`.
3. **Overlattice discriminant-kernel finite index and scalar refinement**:
   - for an even overlattice `M = L.ofIsotropicSubgroup hL H hH`, the image of `Õ(L)` under
     `L.evenOverlatticeLiftHom hL hH` lands in `Õ(M)` and has finite index in `O(M)` and in `Õ(M)`;
   - for carrier dilation `a L` (`a ≠ 0`), `O(a L) ≃* O(L)` preserves evenness and signature, and
     `Õ(a L)` maps into the principal congruence subgroup `congruenceSubgroup L (a ^ 2)`, so every
     congruence subgroup of `O(L)` contains the image of `Õ(a L)` for some `a > 0`.
4. **Nontrivial witnesses**:
   `hyperbolicPlane` splits `U_p^1` at every prime `p`, while `rankOne 2` does not split `U_p^1`.

## Main declarations

- `TauCeti.IntegralLattice.discriminantPTorsion`, `discriminantPTorsion_def`,
  `mem_discriminantPTorsion_iff`, `discriminantPLength`, `discriminantPLength_def`,
  `card_discriminantPTorsion_eq_pow`, `finrank_jordanZero_add_discriminantPLength`
- `TauCeti.IntegralLattice.hyperbolicPlaneLocalPow`, `hyperbolicPlaneLocalPow_def`,
  `hyperbolicPlaneLocalPow_apply`, `isSymm_hyperbolicPlaneLocalPow`,
  `two_dvd_hyperbolicPlaneLocalPow_self`, `det_toMatrix_hyperbolicPlaneLocalPow`,
  `isPerfPair_hyperbolicPlaneLocalPow`
- `TauCeti.IntegralLattice.SplitsLocalHyperbolic`, `splitsLocalHyperbolic_def`,
  `splitsLocalHyperbolic_zero`, `SplitsLocalHyperbolic.mono`, `SplitsLocalHyperbolic.of_equivalent`,
  `splitsLocalHyperbolic_of_odd`, `splitsLocalHyperbolic_two_of_le`,
  `splitsLocalHyperbolic_two_of_eq_of_exists_two_nsmul_quadratic_ne_zero`,
  `splitsLocalHyperbolic_three_of_rank_ge_twelve`
- `TauCeti.IntegralLattice.map_discriminantKernel_evenOverlatticeLiftHom_le`,
  `finiteIndex_map_discriminantKernel_evenOverlatticeLiftHom`,
  `finiteIndex_map_discriminantKernel_evenOverlatticeLiftHom_in_discriminantKernel`
- `TauCeti.IntegralLattice.carrierDilationIsometryEquiv`,
  `carrierDilationIsometryEquiv_apply`, `carrierDilationIsometryEquiv_symm_apply`,
  `isEven_carrierDilation`, `signature_carrierDilation`,
  `discriminantKernel_carrierDilation_le_congruenceSubgroup`,
  `exists_carrierDilation_discriminantKernel_le`
- `TauCeti.IntegralLattice.hyperbolicPlane_splitsLocalHyperbolic_one`,
  `not_rankOne_splitsLocalHyperbolic_one`
-/

public section

open Module TensorProduct
open LinearMap (BilinForm)

namespace TauCeti.IntegralLattice

universe u

/-! ## Discriminant `p`-torsion length and Jordan unimodular rank -/

section DiscriminantPTorsion

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- The `p`-torsion subgroup `A_L[p] = {x ∈ A_L | p • x = 0}` of the discriminant group of `L`. -/
def discriminantPTorsion (L : IntegralLattice V) (p : ℕ) : AddSubgroup L.DiscriminantGroup where
  carrier := {x | p • x = 0}
  add_mem' {a b} ha hb := by change p • (a + b) = 0; rw [smul_add, ha, hb, add_zero]
  zero_mem' := smul_zero p
  neg_mem' {a} ha := by change p • (-a) = 0; rw [smul_neg, ha, neg_zero]

/-- Definitional carrier description of `discriminantPTorsion`. -/
theorem discriminantPTorsion_def (L : IntegralLattice V) (p : ℕ) :
    (L.discriminantPTorsion p : Set L.DiscriminantGroup) = {x | p • x = 0} :=
  (rfl)

/-- Membership characterization for `discriminantPTorsion`. -/
@[simp]
theorem mem_discriminantPTorsion_iff (L : IntegralLattice V) (p : ℕ)
    (x : L.DiscriminantGroup) : x ∈ L.discriminantPTorsion p ↔ p • x = 0 :=
  Iff.rfl

/-- Canonical `ZMod p`-module structure on the `p`-torsion subgroup `A_L[p]`. -/
noncomputable instance instModuleZModDiscriminantPTorsion (L : IntegralLattice V) (p : ℕ) :
    Module (ZMod p) (L.discriminantPTorsion p) :=
  AddCommGroup.zmodModule fun x ↦ Subtype.ext ((L.mem_discriminantPTorsion_iff p x).mp x.2)

/-- The `p`-length `ℓ_p(A_L) = dim_{𝔽_p}(A_L[p])` of the discriminant group of `L`. -/
noncomputable def discriminantPLength (L : IntegralLattice V) (p : ℕ) [Fact p.Prime] : ℕ :=
  Module.finrank (ZMod p) (L.discriminantPTorsion p)

/-- Definitional expansion of `discriminantPLength`. -/
theorem discriminantPLength_def (L : IntegralLattice V) (p : ℕ) [Fact p.Prime] :
    L.discriminantPLength p = Module.finrank (ZMod p) (L.discriminantPTorsion p) :=
  (rfl)

/-- For a nondegenerate lattice `L`, `Nat.card (L.discriminantPTorsion p) = p ^ ℓ_p(A_L)`. -/
theorem card_discriminantPTorsion_eq_pow (L : IntegralLattice V) [L.IsNondegenerate]
    (p : ℕ) [Fact p.Prime] :
    Nat.card (L.discriminantPTorsion p) = p ^ L.discriminantPLength p := by
  classical
  have : Fintype (L.discriminantPTorsion p) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, discriminantPLength_def,
    Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]

private theorem localDualPairingEquiv_localCarrierToDual (L : IntegralLattice V)
    [L.IsNondegenerate] (p : ℕ) [Fact p.Prime] (x y : L.LocalCarrier p) :
    L.localDualPairingEquiv p (L.localCarrierToDual p x) y = L.localIntegralForm p x y := by
  apply Subtype.ext
  rw [← PadicInt.algebraMap_apply, ← PadicInt.algebraMap_apply,
    ← L.completedRationalForm_localizationDualToCompletion p,
    L.localizationDualToCompletion_localCarrierToDual p,
    L.completedRationalForm_localizationToCompletion p]

private noncomputable def localDiscriminantGroupEquivDualQuot (L : IntegralLattice V)
    [L.IsNondegenerate] (p : ℕ) [Fact p.Prime] :
    L.LocalDiscriminantGroup p ≃ₗ[ℤ_[p]]
      Module.Dual ℤ_[p] (L.LocalCarrier p) ⧸ LinearMap.range (L.localIntegralForm p) :=
  Submodule.Quotient.equiv _ _ (L.localDualPairingEquiv p) <| by
    rw [← LinearMap.range_comp]
    exact congrArg LinearMap.range <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦
      L.localDualPairingEquiv_localCarrierToDual p x y

private theorem natCard_zmodPow_pTorsion (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Nat.card {z : ZMod (p ^ n) // p • z = 0} = if n = 0 then 1 else p := by
  have hp : p.Prime := Fact.out
  split_ifs with hn
  · have : Subsingleton (ZMod (p ^ n)) := by rw [hn, pow_zero]; infer_instance
    have : Unique {z : ZMod (p ^ n) // p • z = 0} :=
      ⟨⟨⟨0, smul_zero p⟩⟩, fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    exact Nat.card_unique
  · have hmul : p * p ^ (n - 1) = p ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
    have hpow : 0 < p ^ (n - 1) := pow_pos hp.pos _
    have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
    let f : Fin p ≃ {z : ZMod (p ^ n) // p • z = 0} :=
      { toFun := fun a ↦ ⟨((a.1 * p ^ (n - 1) : ℕ) : ZMod (p ^ n)), by
          rw [nsmul_eq_mul, ← Nat.cast_mul, show p * (a.1 * p ^ (n - 1)) =
            a.1 * (p * p ^ (n - 1)) by ring, hmul, Nat.cast_mul, ZMod.natCast_self, mul_zero]⟩
        invFun := fun z ↦ ⟨z.1.val / p ^ (n - 1),
          Nat.div_lt_of_lt_mul (by rw [mul_comm, hmul]; exact ZMod.val_lt z.1)⟩
        left_inv := fun a ↦ Fin.ext <| by
          simp only
          rw [ZMod.val_natCast_of_lt (hmul ▸ Nat.mul_lt_mul_of_pos_right a.2 hpow),
            Nat.mul_div_cancel _ hpow]
        right_inv := fun ⟨z, hz⟩ ↦ Subtype.ext <| by
          have hd : p ^ n ∣ p * z.val :=
            (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [nsmul_eq_mul] using hz)
          have hd' : p ^ (n - 1) ∣ z.val :=
            (Nat.mul_dvd_mul_iff_left hp.pos).mp (hmul.symm ▸ hd)
          simp only
          rw [Nat.div_mul_cancel hd', ZMod.natCast_zmod_val] }
    rw [← Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem natCard_localPTorsion_eq_pow (L : IntegralLattice V)
    (p : ℕ) [Fact p.Prime] {N : ℕ → Submodule ℤ_[p] (L.LocalCarrier p)}
    (hN : (L.localIntegralForm p).IsJordanSplitting (p : ℤ_[p]) N) :
    Nat.card {q : Module.Dual ℤ_[p] (L.LocalCarrier p) ⧸ LinearMap.range (L.localIntegralForm p) //
      p • q = 0} = p ^ (Module.finrank ℤ L - Module.finrank ℤ_[p] (N 0)) := by
  classical
  set B := L.localIntegralForm p
  have hfin := hN.hasFiniteSupport
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ i, m < i → N i = ⊥ := by
    by_cases hne : {i | N i ≠ ⊥}.Nonempty
    · exact ⟨hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne), fun i hi ↦
        by_contra fun h ↦ not_lt_of_ge (Finset.le_max' _ _ (hfin.mem_toFinset.mpr h)) hi⟩
    · exact ⟨0, fun i _ ↦ by_contra fun h ↦ hne ⟨i, h⟩⟩
  have (i : ℕ) : Module.Free ℤ_[p] (N i) := hN.free i
  have (i : ℕ) : Module.Finite ℤ_[p] (N i) := hN.finite i
  let P : Fin (m + 1) → Submodule ℤ_[p] (L.LocalCarrier p) := fun i ↦ N i.1
  have hPint : DirectSum.IsInternal P :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top P).mpr
      ⟨hN.isInternal.submodule_iSupIndep.comp Fin.val_injective, by
        rw [← hN.isInternal.submodule_iSup_eq_top]
        refine le_antisymm (iSup_le fun i ↦ le_iSup N i.1) (iSup_le fun i ↦ ?_)
        by_cases hi : i ≤ m
        · exact le_iSup P ⟨i, Nat.lt_succ_of_le hi⟩
        · rw [hm i (by omega)]; exact bot_le⟩
  choose C hC hCperf using fun i : Fin (m + 1) ↦
    LinearMap.BilinForm.isModular_def.mp (hN.isModular i.1)
  let d (i : Fin (m + 1)) := Module.finBasis ℤ_[p] (N i.1)
  let b := hPint.collectedBasis d
  have hb_apply (i : Fin (m + 1)) (j : Fin (Module.finrank ℤ_[p] (N i.1))) :
      b ⟨i, j⟩ = (d i j : L.LocalCarrier p) := congrFun (hPint.collectedBasis_coe d) ⟨i, j⟩
  let ι := Σ i : Fin (m + 1), Fin (Module.finrank ℤ_[p] (N i.1))
  let Φ : Module.Dual ℤ_[p] (L.LocalCarrier p) →+ (∀ k : ι, ZMod (p ^ k.1.1)) :=
    { toFun := fun φ k ↦ PadicInt.toZModPow k.1.1 (φ (b k))
      map_zero' := by ext k; simp
      map_add' := fun _ _ ↦ by ext k; simp }
  have hΦ_surj : Function.Surjective Φ := fun g ↦ by
    choose r hr using fun k : ι ↦ ZMod.ringHom_surjective (PadicInt.toZModPow k.1.1) (g k)
    exact ⟨b.constr ℤ_[p] r, funext fun k ↦ by simp [Φ, hr]⟩
  have hΦ_ker : Φ.ker = (LinearMap.range B).toAddSubgroup := by
    ext φ
    simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, LinearMap.mem_range,
      funext_iff, Pi.zero_apply]
    constructor
    · intro hφ
      have hcomp (i : Fin (m + 1)) : ∃ x : N i.1, ∀ y : N i.1, B x y = φ y := by
        choose c hc using fun j ↦ (PadicInt.toZModPow_eq_zero_iff_dvd i.1 _).mp
          (by simpa [Φ, hb_apply] using hφ ⟨i, j⟩)
        obtain ⟨x, hx⟩ := (hCperf i).bijective_left.surjective ((d i).constr ℤ_[p] c)
        refine ⟨x, fun y ↦ ?_⟩
        have hlin : (B (x : L.LocalCarrier p)).comp (N i.1).subtype = φ.comp (N i.1).subtype := by
          apply (d i).ext; intro j
          have hCij : (p : ℤ_[p]) ^ i.1 * C i x (d i j) = B x (d i j) := by
            simpa using LinearMap.congr_fun₂ (hC i) x (d i j)
          simp only [LinearMap.comp_apply, Submodule.coe_subtype, ← hCij, hx, Basis.constr_basis,
            hc]
        exact LinearMap.congr_fun hlin y
      choose x hx using hcomp
      refine ⟨∑ i : Fin (m + 1), (x i : L.LocalCarrier p), b.ext fun ⟨i, j⟩ ↦ ?_⟩
      rw [hb_apply, map_sum, LinearMap.sum_apply]
      exact (Finset.sum_eq_single i (fun k _ hki ↦
        hN.apply_eq_zero k.1 i.1 (fun h ↦ hki (Fin.ext h)) _ (x k).2 _ (d i j).2)
        (by simp)).trans (hx i (d i j))
    · rintro ⟨x, rfl⟩ ⟨i, j⟩
      change PadicInt.toZModPow i.1 (B x (b ⟨i, j⟩)) = 0
      rw [PadicInt.toZModPow_eq_zero_iff_dvd, hb_apply, (L.isSymm_localIntegralForm p).eq]
      exact hN.pow_dvd_apply (d i j).2 x
  let eQ : (Module.Dual ℤ_[p] (L.LocalCarrier p) ⧸ LinearMap.range B) ≃+
      (∀ k : ι, ZMod (p ^ k.1.1)) :=
    (QuotientAddGroup.quotientAddEquivOfEq hΦ_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective Φ hΦ_surj)
  have hcard_eq :
      Nat.card {q : Module.Dual ℤ_[p] (L.LocalCarrier p) ⧸ LinearMap.range B // p • q = 0} =
      Nat.card (∀ k : ι, {z : ZMod (p ^ k.1.1) // p • z = 0}) :=
    Nat.card_congr <| (eQ.toEquiv.subtypeEquiv fun q ↦ by
      change p • q = 0 ↔ p • eQ q = 0
      rw [← map_nsmul, map_eq_zero_iff eQ eQ.injective]).trans
      { toFun := fun ⟨f, hf⟩ k ↦ ⟨f k, congrFun hf k⟩
        invFun := fun f ↦ ⟨fun k ↦ (f k).1, funext fun k ↦ (f k).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcard_eq, Nat.card_pi]
  simp_rw [natCard_zmodPow_pTorsion]
  rw [Fintype.prod_sigma, Fin.prod_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Finset.prod_const_one, one_mul, Fin.val_succ,
    Nat.succ_ne_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]
  have hsum_rk :
      ∑ i : Fin (m + 1), Module.finrank ℤ_[p] (N i.1) = Module.finrank ℤ L.carrier := by
    have hb : Module.finrank ℤ_[p] (L.LocalCarrier p) =
        ∑ i : Fin (m + 1), Module.finrank ℤ_[p] (N i.1) := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_sigma]; simp
    rw [← hb, Module.finrank_baseChange]
  rw [Fin.sum_univ_succ] at hsum_rk
  exact congrArg (p ^ ·) (Nat.eq_sub_of_add_eq' hsum_rk)

private def addEquivPTorsion {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (p : ℕ) : {a : A // p • a = 0} ≃ {b : B // p • b = 0} where
  toFun a := ⟨e a.1, by rw [← map_nsmul, a.2, map_zero]⟩
  invFun b := ⟨e.symm b.1, by rw [← map_nsmul, b.2, map_zero]⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)

/-- **Jordan unimodular rank plus discriminant `p`-length equals lattice rank.**
For a nondegenerate integral lattice `L` and any Jordan splitting `N` of `L.localIntegralForm p`
at a prime `p`, `Module.finrank ℤ_[p] (N 0) + L.discriminantPLength p = Module.finrank ℤ L`. -/
theorem finrank_jordanZero_add_discriminantPLength (L : IntegralLattice V) [L.IsNondegenerate]
    (p : ℕ) [Fact p.Prime] {N : ℕ → Submodule ℤ_[p] (L.LocalCarrier p)}
    (hN : (L.localIntegralForm p).IsJordanSplitting (p : ℤ_[p]) N) :
    Module.finrank ℤ_[p] (N 0) + L.discriminantPLength p = Module.finrank ℤ L := by
  have hp : p.Prime := Fact.out
  let e1 : L.discriminantPTorsion p ≃
      {a : AddCommGroup.primaryComponent L.DiscriminantGroup p // p • a = 0} :=
    { toFun := fun ⟨x, hx⟩ ↦
        ⟨⟨x, AddCommGroup.mem_primaryComponent.mpr ⟨1, by simpa using hx⟩⟩, Subtype.ext hx⟩
      invFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, congrArg Subtype.val hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hpow : p ^ L.discriminantPLength p =
      p ^ (Module.finrank ℤ L - Module.finrank ℤ_[p] (N 0)) := by
    let e2 := addEquivPTorsion (L.primaryComponentEquivLocalDiscriminantGroup p) p
    let e3 := addEquivPTorsion (L.localDiscriminantGroupEquivDualQuot p).toAddEquiv p
    rw [← L.card_discriminantPTorsion_eq_pow p, Nat.card_congr (e1.trans (e2.trans e3)),
      L.natCard_localPTorsion_eq_pow p hN]
  have hlen := Nat.pow_right_injective hp.two_le hpow
  have hle : Module.finrank ℤ_[p] (N 0) ≤ Module.finrank ℤ L := by
    have hbc : Module.finrank ℤ_[p] (L.LocalCarrier p) = Module.finrank ℤ L :=
      Module.finrank_baseChange
    rw [← hbc]
    exact Submodule.finrank_le (N 0)
  omega

end DiscriminantPTorsion

/-! ## Local `p`-adic hyperbolic plane splitting -/

section LocalHyperbolic

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- The standard hyperbolic form `U_p^k` of rank `2 k` over `ℤ_[p]`, defined on
`Fin k × Fin 2 → ℤ_[p]` by `B x y = ∑ i, (x (i, 0) * y (i, 1) + x (i, 1) * y (i, 0))`. -/
noncomputable def hyperbolicPlaneLocalPow (p : ℕ) [Fact p.Prime] (k : ℕ) :
    LinearMap.BilinForm ℤ_[p] (Fin k × Fin 2 → ℤ_[p]) :=
  LinearMap.mk₂ ℤ_[p]
    (fun x y ↦ ∑ i : Fin k, (x (i, 0) * y (i, 1) + x (i, 1) * y (i, 0)))
    (fun _ _ _ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Definitional expansion of `hyperbolicPlaneLocalPow`. -/
theorem hyperbolicPlaneLocalPow_def (p : ℕ) [Fact p.Prime] (k : ℕ)
    (x y : Fin k × Fin 2 → ℤ_[p]) :
    hyperbolicPlaneLocalPow p k x y =
      ∑ i : Fin k, (x (i, 0) * y (i, 1) + x (i, 1) * y (i, 0)) :=
  (rfl)

/-- Evaluation of `hyperbolicPlaneLocalPow`. -/
@[simp]
theorem hyperbolicPlaneLocalPow_apply (p : ℕ) [Fact p.Prime] (k : ℕ)
    (x y : Fin k × Fin 2 → ℤ_[p]) :
    hyperbolicPlaneLocalPow p k x y =
      ∑ i : Fin k, (x (i, 0) * y (i, 1) + x (i, 1) * y (i, 0)) :=
  (rfl)

/-- `hyperbolicPlaneLocalPow p k` is symmetric. -/
theorem isSymm_hyperbolicPlaneLocalPow (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (hyperbolicPlaneLocalPow p k).IsSymm :=
  ⟨fun _ _ ↦ by
    rw [hyperbolicPlaneLocalPow_apply, hyperbolicPlaneLocalPow_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩

/-- `hyperbolicPlaneLocalPow p k` is even (`2` divides every self-pairing). -/
theorem two_dvd_hyperbolicPlaneLocalPow_self (p : ℕ) [Fact p.Prime] (k : ℕ)
    (x : Fin k × Fin 2 → ℤ_[p]) :
    (2 : ℤ_[p]) ∣ hyperbolicPlaneLocalPow p k x x :=
  ⟨∑ i : Fin k, x (i, 0) * x (i, 1), by
    rw [hyperbolicPlaneLocalPow_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩

private def swapPairPerm (k : ℕ) : Equiv.Perm (Fin k × Fin 2) :=
  Equiv.prodCongr (Equiv.refl (Fin k)) (Equiv.swap (0 : Fin 2) 1)

private theorem hyperbolicPlaneLocalPow_piBasisFun (p : ℕ) [Fact p.Prime] (k : ℕ)
    (a b : Fin k × Fin 2) :
    hyperbolicPlaneLocalPow p k (Pi.basisFun ℤ_[p] (Fin k × Fin 2) a)
      (Pi.basisFun ℤ_[p] (Fin k × Fin 2) b) = if b = swapPairPerm k a then 1 else 0 := by
  rcases a with ⟨i, r⟩; rcases b with ⟨j, s⟩
  simp only [Pi.basisFun_apply, hyperbolicPlaneLocalPow_apply, Pi.single_apply, swapPairPerm,
    Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
  fin_cases r <;> fin_cases s <;> simp [Prod.mk.injEq, eq_comm]

/-- `hyperbolicPlaneLocalPow p k` is a perfect pairing (unimodular). -/
instance isPerfPair_hyperbolicPlaneLocalPow (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (hyperbolicPlaneLocalPow p k).IsPerfPair :=
  (Pi.basisFun ℤ_[p] (Fin k × Fin 2)).isPerfPair_of_apply_eq_ite
    (Pi.basisFun ℤ_[p] (Fin k × Fin 2)) _ (swapPairPerm k)
    (hyperbolicPlaneLocalPow_piBasisFun p k)

/-- The Gram determinant of `hyperbolicPlaneLocalPow p k` in the standard coordinate basis is
`(-1) ^ k`. -/
theorem det_toMatrix_hyperbolicPlaneLocalPow (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ((hyperbolicPlaneLocalPow p k).toMatrix (Pi.basisFun ℤ_[p] (Fin k × Fin 2))).det =
      (-1 : ℤ_[p]) ^ k := by
  have hmat :
      (hyperbolicPlaneLocalPow p k).toMatrix (Pi.basisFun ℤ_[p] (Fin k × Fin 2)) =
        Equiv.Perm.permMatrix ℤ_[p] (swapPairPerm k) := by
    ext a b
    rw [LinearMap.BilinForm.toMatrix_apply, hyperbolicPlaneLocalPow_piBasisFun,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    simp only [Option.mem_def, Option.some.injEq]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  rw [hmat, Matrix.det_permutation]
  have hsign : ∀ n : ℕ, Equiv.Perm.sign (swapPairPerm n) = (-1 : ℤˣ) ^ n := by
    intro n
    induction n with
    | zero => rw [show swapPairPerm 0 = 1 from Subsingleton.elim _ _, map_one, pow_zero]
    | succ n ih =>
      let e : (Fin (n + 1) × Fin 2) ≃ (Fin n × Fin 2) ⊕ Fin 2 :=
        { toFun := fun ⟨i, r⟩ ↦ Fin.cases (Sum.inr r) (fun j ↦ Sum.inl (j, r)) i
          invFun := Sum.elim (fun ⟨j, r⟩ ↦ (j.succ, r)) (fun r ↦ (0, r))
          left_inv := fun ⟨i, r⟩ ↦ by refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
          right_inv := fun x ↦ by rcases x with ⟨j, r⟩ | r <;> rfl }
      have hconj : swapPairPerm (n + 1) =
          e.symm.permCongr (Equiv.Perm.sumCongr (swapPairPerm n) (Equiv.swap (0 : Fin 2) 1)) := by
        ext ⟨i, r⟩
        · refine Fin.cases ?_ (fun j ↦ ?_) i <;> fin_cases r <;> simp [e, swapPairPerm]
        · refine Fin.cases ?_ (fun j ↦ ?_) i <;> fin_cases r <;> simp [e, swapPairPerm]
      rw [hconj, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, ih,
        Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), pow_succ]
  rw [hsign k]; simp

/-- `L` **splits `k` local hyperbolic planes at `p`** if `L_p = H ⊥ S` orthogonally with
`L_p|_H ≃ U_p^k`. -/
def SplitsLocalHyperbolic (L : IntegralLattice V) (p : ℕ) [Fact p.Prime] (k : ℕ) : Prop :=
  ∃ (H S : Submodule ℤ_[p] (L.LocalCarrier p)),
    IsCompl H S ∧
    (∀ x ∈ H, ∀ y ∈ S, L.localIntegralForm p x y = 0) ∧
    ((L.localIntegralForm p).restrict H).Equivalent (hyperbolicPlaneLocalPow p k)

/-- Definitional expansion of `SplitsLocalHyperbolic`. -/
theorem splitsLocalHyperbolic_def (L : IntegralLattice V) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    L.SplitsLocalHyperbolic p k ↔
      ∃ (H S : Submodule ℤ_[p] (L.LocalCarrier p)),
        IsCompl H S ∧
        (∀ x ∈ H, ∀ y ∈ S, L.localIntegralForm p x y = 0) ∧
        ((L.localIntegralForm p).restrict H).Equivalent (hyperbolicPlaneLocalPow p k) :=
  Iff.rfl

private theorem isCompl_orthogonal_of_equiv_hyperbolicPlaneLocalPow {p : ℕ} [Fact p.Prime]
    {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] {B : LinearMap.BilinForm ℤ_[p] M}
    (hB : B.IsSymm) (H : Submodule ℤ_[p] M) {k : ℕ}
    (iso : (B.restrict H).IsometryEquiv (hyperbolicPlaneLocalPow p k)) :
    IsCompl H (B.orthogonal H) := by
  have hbij : Function.Bijective (B.restrict H) := by
    have hfac : (B.restrict H : H →ₗ[ℤ_[p]] Module.Dual ℤ_[p] H) =
        iso.toLinearEquiv.dualMap.toLinearMap ∘ₗ
          (hyperbolicPlaneLocalPow p k : _ →ₗ[ℤ_[p]] _) ∘ₗ iso.toLinearEquiv.toLinearMap := by
      ext x y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.dualMap_apply]
      exact congrArg Subtype.val (iso.map_app y x).symm
    rw [hfac, LinearMap.coe_comp, LinearMap.coe_comp]
    exact iso.toLinearEquiv.dualMap.bijective.comp
      ((LinearMap.IsPerfPair.bijective_left (hyperbolicPlaneLocalPow p k)).comp
        iso.toLinearEquiv.bijective)
  exact B.isCompl_orthogonal_of_restrict_bijective H (hB.restrict H) hbij

private noncomputable def isometryEquiv_range_of_linearMap {p : ℕ} [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module ℤ_[p] M] {B : LinearMap.BilinForm ℤ_[p] M} {k : ℕ}
    (ι : (Fin k × Fin 2 → ℤ_[p]) →ₗ[ℤ_[p]] M)
    (hι : ∀ x y, B (ι x) (ι y) = hyperbolicPlaneLocalPow p k x y) :
    (B.restrict (LinearMap.range ι)).IsometryEquiv (hyperbolicPlaneLocalPow p k) := by
  have hinj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply (LinearMap.IsPerfPair.bijective_left (hyperbolicPlaneLocalPow p k)).injective
    apply LinearMap.ext; intro y
    rw [← hι x y, hx, map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  let e := LinearEquiv.ofInjective ι hinj
  refine { toLinearEquiv := e.symm, map_app' := fun x y ↦ ?_ }
  obtain ⟨u, rfl⟩ := e.surjective x
  obtain ⟨v, rfl⟩ := e.surjective y
  change hyperbolicPlaneLocalPow p k (e.symm (e u)) (e.symm (e v)) = B (ι u) (ι v)
  rw [e.symm_apply_apply, e.symm_apply_apply, hι u v]

private theorem splitsLocalHyperbolic_of_linearMap {L : IntegralLattice V} {p : ℕ} [Fact p.Prime]
    {k : ℕ} (ι : (Fin k × Fin 2 → ℤ_[p]) →ₗ[ℤ_[p]] L.LocalCarrier p)
    (hι : ∀ x y, L.localIntegralForm p (ι x) (ι y) = hyperbolicPlaneLocalPow p k x y) :
    L.SplitsLocalHyperbolic p k :=
  let iso := isometryEquiv_range_of_linearMap ι hι
  ⟨LinearMap.range ι, (L.localIntegralForm p).orthogonal (LinearMap.range ι),
    isCompl_orthogonal_of_equiv_hyperbolicPlaneLocalPow (L.isSymm_localIntegralForm p) _ iso,
    fun x hx _ hy ↦ hy x hx, ⟨iso⟩⟩

/-- Every lattice trivially splits `0` local hyperbolic planes at every prime `p`. -/
theorem splitsLocalHyperbolic_zero (L : IntegralLattice V) (p : ℕ) [Fact p.Prime] :
    L.SplitsLocalHyperbolic p 0 :=
  splitsLocalHyperbolic_of_linearMap 0 fun _ _ ↦ by simp [hyperbolicPlaneLocalPow_apply]

/-- Monotonicity of `SplitsLocalHyperbolic` in `k`. -/
theorem SplitsLocalHyperbolic.mono {L : IntegralLattice V} {p : ℕ} [Fact p.Prime] {k' k : ℕ}
    (h : L.SplitsLocalHyperbolic p k) (hk : k' ≤ k) : L.SplitsLocalHyperbolic p k' := by
  obtain ⟨H, _, _, _, ⟨e⟩⟩ := h
  let emb : (Fin k' × Fin 2 → ℤ_[p]) →ₗ[ℤ_[p]] (Fin k × Fin 2 → ℤ_[p]) :=
    { toFun := fun f a ↦ if hi : a.1.1 < k' then f (⟨a.1.1, hi⟩, a.2) else 0
      map_add' := fun _ _ ↦ funext fun a ↦ by by_cases hi : a.1.1 < k' <;> simp [hi]
      map_smul' := fun _ _ ↦ funext fun a ↦ by by_cases hi : a.1.1 < k' <;> simp [hi] }
  refine splitsLocalHyperbolic_of_linearMap
    (H.subtype.comp (e.symm.toLinearEquiv.toLinearMap.comp emb)) fun x y ↦ ?_
  have h1 : L.localIntegralForm p (e.symm (emb x) : L.LocalCarrier p)
      (e.symm (emb y) : L.LocalCarrier p) = hyperbolicPlaneLocalPow p k (emb x) (emb y) :=
    e.symm.map_app (emb y) (emb x)
  change L.localIntegralForm p (e.symm (emb x) : L.LocalCarrier p)
      (e.symm (emb y) : L.LocalCarrier p) = _
  rw [h1, hyperbolicPlaneLocalPow_apply, hyperbolicPlaneLocalPow_apply]
  have hsub : ∑ i ∈ Finset.univ.image (Fin.castLE hk),
      (emb x (i, 0) * emb y (i, 1) + emb x (i, 1) * emb y (i, 0)) =
      ∑ i : Fin k, (emb x (i, 0) * emb y (i, 1) + emb x (i, 1) * emb y (i, 0)) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hnot : ¬ i.1 < k' := fun hlt ↦
      hi (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [emb, hnot]
  rw [← hsub, Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hk hab]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [emb, i.2]

/-- Transporting `SplitsLocalHyperbolic` across an equivalence of local integral forms. -/
theorem SplitsLocalHyperbolic.of_equivalent {W : Type*} [AddCommGroup W] [Module ℚ W]
    {L : IntegralLattice V} {M : IntegralLattice W} {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hL : L.SplitsLocalHyperbolic p k)
    (heq : (L.localIntegralForm p).Equivalent (M.localIntegralForm p)) :
    M.SplitsLocalHyperbolic p k := by
  obtain ⟨H, _, _, _, ⟨eH⟩⟩ := hL
  obtain ⟨φ⟩ := heq
  refine splitsLocalHyperbolic_of_linearMap
    (φ.toLinearEquiv.toLinearMap.comp (H.subtype.comp eH.symm.toLinearEquiv.toLinearMap))
    fun x y ↦ ?_
  change M.localIntegralForm p (φ (eH.symm x : L.LocalCarrier p))
      (φ (eH.symm y : L.LocalCarrier p)) = _
  rw [φ.map_app]
  exact eH.symm.map_app y x

/-- **Odd prime local hyperbolic splitting.**
For an odd prime `p ≠ 2`, if `L` is nondegenerate and
`2 * k + 1 ≤ Module.finrank ℤ L - L.discriminantPLength p`, then `L.SplitsLocalHyperbolic p k`. -/
theorem splitsLocalHyperbolic_of_odd (L : IntegralLattice V) [L.IsNondegenerate]
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (k : ℕ)
    (hrk : 2 * k + 1 ≤ Module.finrank ℤ L - L.discriminantPLength p) :
    L.SplitsLocalHyperbolic p k := by
  have h2 : IsUnit (2 : ℤ_[p]) := PadicInt.isUnit_two hp
  have : Finite (IsLocalRing.ResidueField ℤ_[p]) := PadicInt.finite_residueField
  have : HenselianLocalRing ℤ_[p] := TauCeti.IsAdicComplete.henselianLocalRing ℤ_[p]
  obtain ⟨N, hN⟩ := L.exists_isJordanSplitting_localIntegralForm p L.form_nondegenerate
  have hfin := L.finrank_jordanZero_add_discriminantPLength p hN
  set a := Module.finrank ℤ_[p] (N 0)
  obtain ⟨r, hr⟩ : ∃ r, a = 2 * k + (r + 1) := ⟨a - (2 * k + 1), by omega⟩
  have : Module.Free ℤ_[p] (N 0) := hN.free 0
  have : Module.Finite ℤ_[p] (N 0) := hN.finite 0
  have hperf0 : ((L.localIntegralForm p).restrict (N 0)).IsPerfPair :=
    LinearMap.BilinForm.isModular_one_iff.mp (by simpa using hN.isModular 0)
  let b0 := Module.finBasis ℤ_[p] (N 0)
  have hdet0 : IsUnit (((L.localIntegralForm p).restrict (N 0)).toMatrix b0).det :=
    b0.isUnit_det_of_isPerfPair b0 _ hperf0
  let u : ℤ_[p] := (-1 : ℤ_[p]) ^ k * (((L.localIntegralForm p).restrict (N 0)).toMatrix b0).det
  let D : LinearMap.BilinForm ℤ_[p] (Fin (r + 1) → ℤ_[p]) :=
    LinearMap.mk₂ ℤ_[p]
      (fun x y ↦ u * x 0 * y 0 + ∑ i : Fin r, x i.succ * y i.succ)
      (fun _ _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring)
      (fun _ _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
        congr 1; · ring
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring)
      (fun _ _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
        congr 1; · ring
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hDsymm : D.IsSymm := ⟨fun _ _ ↦ by
    change u * _ * _ + ∑ i : Fin r, _ = u * _ * _ + ∑ i : Fin r, _
    congr 1; · ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩
  let M_form := (hyperbolicPlaneLocalPow p k).prod D
  have hMsymm : M_form.IsSymm :=
    LinearMap.BilinForm.isSymm_prod_iff.mpr ⟨isSymm_hyperbolicPlaneLocalPow p k, hDsymm⟩
  let bU := Pi.basisFun ℤ_[p] (Fin k × Fin 2)
  let bD := Pi.basisFun ℤ_[p] (Fin (r + 1))
  let eIdx : (Fin k × Fin 2) ⊕ Fin (r + 1) ≃ Fin a :=
    (Equiv.sumCongr (finProdFinEquiv.trans (finCongr (mul_comm k 2))) (Equiv.refl _)).trans
      (finSumFinEquiv.trans (finCongr hr.symm))
  let bM := (bU.prod bD).reindex eIdx
  have hDdet : (D.toMatrix bD).det = u := by
    have hDmat : D.toMatrix bD = Matrix.diagonal (Fin.cons u (fun _ : Fin r ↦ (1 : ℤ_[p]))) := by
      ext i j
      apply congrArg Subtype.val
      rw [LinearMap.BilinForm.toMatrix_apply, Matrix.diagonal_apply]
      change u * bD i 0 * bD j 0 + ∑ t : Fin r, bD i t.succ * bD j t.succ = _
      simp only [bD, Pi.basisFun_apply]
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp
      · simp [Fin.succ_ne_zero, eq_comm]
      · simp [Fin.succ_ne_zero]
      · simp [Fin.succ_ne_zero, Fin.succ_inj, Pi.single_apply, eq_comm]
    rw [hDmat, Matrix.det_diagonal, Fin.prod_univ_succ]; simp
  have hMdet_eq : (M_form.toMatrix bM).det =
      (((L.localIntegralForm p).restrict (N 0)).toMatrix b0).det := by
    have hMblock : M_form.toMatrix (bU.prod bD) =
        Matrix.fromBlocks ((hyperbolicPlaneLocalPow p k).toMatrix bU) 0 0 (D.toMatrix bD) := by
      ext (i | i) (j | j) <;> simp [M_form, LinearMap.BilinForm.toMatrix_apply]
    have hre : M_form.toMatrix bM =
        (M_form.toMatrix (bU.prod bD)).submatrix eIdx.symm eIdx.symm := by
      ext i j; simp [bM, LinearMap.BilinForm.toMatrix_apply]
    rw [hre, Matrix.det_submatrix_equiv_self, hMblock, Matrix.det_fromBlocks_zero₂₁,
      det_toMatrix_hyperbolicPlaneLocalPow, hDdet]
    simp only [u, ← mul_assoc, ← mul_pow]; simp
  obtain ⟨iso⟩ :=
    (((L.isSymm_localIntegralForm p).restrict (N 0)).equivalent_iff_isSquare_det_mul_det
      hMsymm h2 b0 bM hdet0 (hMdet_eq.symm ▸ hdet0)).mpr
      (by rw [hMdet_eq]; exact ⟨_, rfl⟩)
  refine splitsLocalHyperbolic_of_linearMap
    ((N 0).subtype.comp (iso.symm.toLinearEquiv.toLinearMap.comp
      (LinearMap.inl ℤ_[p] (Fin k × Fin 2 → ℤ_[p]) (Fin (r + 1) → ℤ_[p])))) fun x y ↦ ?_
  change ((L.localIntegralForm p).restrict (N 0)) (iso.symm (x, 0)) (iso.symm (y, 0)) = _
  rw [iso.symm.map_app]; simp [M_form]

/-- Helper: prepend an orthogonal hyperbolic pair `(e, f)` to an embedding of `U_2^k`. -/
private noncomputable def prependHyperbolicPair {M : Type*} [AddCommGroup M] [Module ℤ_[2] M]
    {k : ℕ} (e f : M) (ι₀ : (Fin k × Fin 2 → ℤ_[2]) →ₗ[ℤ_[2]] M) :
    (Fin (k + 1) × Fin 2 → ℤ_[2]) →ₗ[ℤ_[2]] M where
  toFun g := g (0, 0) • e + g (0, 1) • f + ι₀ (fun a ↦ g (a.1.succ, a.2))
  map_add' g₁ g₂ := by
    have : (fun a : Fin k × Fin 2 ↦ (g₁ + g₂) (a.1.succ, a.2)) =
        (fun a ↦ g₁ (a.1.succ, a.2)) + (fun a ↦ g₂ (a.1.succ, a.2)) := rfl
    rw [this, map_add, Pi.add_apply, Pi.add_apply, add_smul, add_smul]; abel
  map_smul' c g := by
    have : (fun a : Fin k × Fin 2 ↦ (c • g) (a.1.succ, a.2)) =
        c • (fun a ↦ g (a.1.succ, a.2)) := rfl
    rw [this, map_smul, RingHom.id_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_smul, mul_smul, smul_add, smul_add]

private theorem prependHyperbolicPair_preserves {M : Type*} [AddCommGroup M] [Module ℤ_[2] M]
    {B : LinearMap.BilinForm ℤ_[2] M} (hB : B.IsSymm) {k : ℕ} {e f : M}
    (hef : B e f = 1) (hee : B e e = 0) (hff : B f f = 0)
    {ι₀ : (Fin k × Fin 2 → ℤ_[2]) →ₗ[ℤ_[2]] M}
    (hι₀ : ∀ x y, B (ι₀ x) (ι₀ y) = hyperbolicPlaneLocalPow 2 k x y)
    (horth : ∀ g, B (ι₀ g) e = 0 ∧ B (ι₀ g) f = 0)
    (x y : Fin (k + 1) × Fin 2 → ℤ_[2]) :
    B (prependHyperbolicPair e f ι₀ x) (prependHyperbolicPair e f ι₀ y) =
      hyperbolicPlaneLocalPow 2 (k + 1) x y := by
  have hfe : B f e = 1 := by rw [← hB.eq, hef]
  let tx : Fin k × Fin 2 → ℤ_[2] := fun a ↦ x (a.1.succ, a.2)
  let ty : Fin k × Fin 2 → ℤ_[2] := fun a ↦ y (a.1.succ, a.2)
  have h1 := (horth ty).1; have h2 := (horth ty).2
  have h3 : B e (ι₀ ty) = 0 := by rw [hB.eq]; exact h1
  have h4 : B f (ι₀ ty) = 0 := by rw [hB.eq]; exact h2
  have h5 := (horth tx).1; have h6 := (horth tx).2
  rw [hyperbolicPlaneLocalPow_apply, Fin.sum_univ_succ]
  change B (x (0, 0) • e + x (0, 1) • f + ι₀ tx) (y (0, 0) • e + y (0, 1) • f + ι₀ ty) = _
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hee, hef, hfe, hff, h3, h4, h5, h6, hι₀ tx ty, hyperbolicPlaneLocalPow_apply]
  have hsum : ∑ i : Fin k, (tx (i, 0) * ty (i, 1) + tx (i, 1) * ty (i, 0)) =
      ∑ i : Fin k, (x (i.succ, 0) * y (i.succ, 1) + x (i.succ, 1) * y (i.succ, 0)) := rfl
  rw [hsum]; ring

private theorem exists_hyperbolic_pair_of_even_dyadic {M : Type*} [AddCommGroup M]
    [Module ℤ_[2] M] {B : LinearMap.BilinForm ℤ_[2] M} (hB : B.IsSymm)
    (heven : ∀ x : M, (2 : ℤ_[2]) ∣ B x x) {n : ℕ} (hn : 4 ≤ n)
    (b : Basis (Fin n) ℤ_[2] M) (hdet : IsUnit (B.toMatrix b).det) :
    ∃ e f : M, B e f = 1 ∧ B e e = 0 ∧ B f f = 0 := by
  have : HenselianLocalRing ℤ_[2] := TauCeti.IsAdicComplete.henselianLocalRing ℤ_[2]
  have hR : Nat.card (IsLocalRing.ResidueField ℤ_[2]) = 2 := PadicInt.card_residueField 2
  have h2m : (2 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] :=
    (IsLocalRing.mem_maximalIdeal _).mpr PadicInt.not_isUnit_two
  obtain ⟨m, rfl⟩ : ∃ m, n = (m + 2) + 2 := ⟨n - 4, by omega⟩
  obtain ⟨j, -, hj⟩ :=
    LinearMap.BilinForm.exists_index_ne_zero_isUnit_apply_of_not_isUnit_diag_of_isUnit_det B b
      (fun hu ↦ PadicInt.not_isUnit_two (isUnit_of_dvd_unit (heven (b 0)) hu)) hdet
  obtain ⟨e₁, f₁, h₁, hU₁ | hV₁⟩ := hB.exists_hyperbolic_or_exists_two_one_one_two hR heven hj
  · exact ⟨e₁, f₁, h₁, hU₁⟩
  let G₁ : Matrix (Fin 2) (Fin 2) ℤ_[2] := Matrix.of fun i j ↦ if i = j then 2 else 1
  have hG₁ : ∀ i j : Fin 2, B (![e₁, f₁] i) (![e₁, f₁] j) = G₁ i j := by
    have h₁' : B f₁ e₁ = 1 := by rw [← hB.eq, h₁]
    intro i j; fin_cases i <;> fin_cases j <;> simp [G₁, h₁, h₁', hV₁.1, hV₁.2]
  have hdetV : IsUnit G₁.det := by
    rw [Matrix.det_fin_two]
    convert IsLocalRing.isUnit_three_of_card_residueField_eq_two hR using 1
    simp [G₁]; norm_num
  obtain ⟨-, t, _, _, hdetT⟩ := hB.exists_basis_orthogonal b hG₁ hdetV
  have hTdet : IsUnit ((B.restrict _).toMatrix t).det := by
    rw [hdetT] at hdet; exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hdet)
  have hTeven (x : B.orthogonal (Submodule.span ℤ_[2] (Set.range ![e₁, f₁]))) :
      (2 : ℤ_[2]) ∣ B.restrict _ x x := heven x
  obtain ⟨j', -, hj'⟩ :=
    LinearMap.BilinForm.exists_index_ne_zero_isUnit_apply_of_not_isUnit_diag_of_isUnit_det
      (B.restrict _) t (fun hu ↦ PadicInt.not_isUnit_two (isUnit_of_dvd_unit (hTeven _) hu)) hTdet
  obtain ⟨e₂, f₂, h₂, hU₂ | hV₂⟩ :=
    (hB.restrict _).exists_hyperbolic_or_exists_two_one_one_two hR hTeven hj'
  · exact ⟨e₂, f₂, h₂, hU₂⟩
  obtain ⟨r, -, hr⟩ := TauCeti.HenselianRing.exists_sq_add_eq_of_mem
    ((IsLocalRing.maximalIdeal ℤ_[2]).neg_mem h2m)
  have horth (x : M) (hx : x ∈ B.orthogonal (Submodule.span ℤ_[2] (Set.range ![e₁, f₁]))) :
      B e₁ x = 0 ∧ B f₁ x = 0 :=
    ⟨hx e₁ (Submodule.subset_span ⟨0, rfl⟩), hx f₁ (Submodule.subset_span ⟨1, rfl⟩)⟩
  have hee := (horth _ e₂.2).1; have hef := (horth _ f₂.2).1
  have hfe := (horth _ e₂.2).2; have hff := (horth _ f₂.2).2
  have hee' : B e₂ e₁ = 0 := by rw [← hB.eq, hee]
  have hef' : B f₂ e₁ = 0 := by rw [← hB.eq, hef]
  have hfe' : B e₂ f₁ = 0 := by rw [← hB.eq, hfe]
  have hff' : B f₂ f₁ = 0 := by rw [← hB.eq, hff]
  have he2f2 : B e₂ f₂ = 1 := h₂; have hf2e2 : B f₂ e₂ = 1 := by rw [← hB.eq, he2f2]
  have he2e2 : B e₂ e₂ = 2 := hV₂.1; have hf2f2 : B f₂ f₂ = 2 := hV₂.2
  refine hB.exists_hyperbolic_of_apply_self_eq_zero (u := e₁ + r • (e₂ : M) + (f₂ : M))
    (w := f₁) (d := 1) ?_ (by simp [h₁, hfe', hff']) (by rw [hV₁.2, mul_one])
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hV₁.1,
    hee, hef, hee', he2e2, he2f2, hef', hf2e2, hf2f2]
  linear_combination 2 * hr

private theorem exists_linearMap_hyperbolic_of_even_dyadic :
    ∀ (k : ℕ) {M : Type*} [AddCommGroup M] [Module ℤ_[2] M] {B : LinearMap.BilinForm ℤ_[2] M},
      B.IsSymm → (∀ x : M, (2 : ℤ_[2]) ∣ B x x) → ∀ {r : ℕ}, 2 ≤ r →
      ∀ (b : Basis (Fin (2 * k + r)) ℤ_[2] M), IsUnit (B.toMatrix b).det →
      ∃ (ι : (Fin k × Fin 2 → ℤ_[2]) →ₗ[ℤ_[2]] M),
        (∀ x y, B (ι x) (ι y) = hyperbolicPlaneLocalPow 2 k x y) ∧
        ∃ t : Basis (Fin r) ℤ_[2] (B.orthogonal (LinearMap.range ι)),
          IsUnit ((B.restrict (B.orthogonal (LinearMap.range ι))).toMatrix t).det := by
  intro k
  induction k with
  | zero =>
    intro M _ _ B _ _ r _ b hdet
    have horth : B.orthogonal (LinearMap.range (0 : (Fin 0 × Fin 2 → ℤ_[2]) →ₗ[ℤ_[2]] M)) = ⊤ :=
      eq_top_iff.mpr fun _ _ x hx ↦ by
        rcases LinearMap.mem_range.mp hx with ⟨_, rfl⟩; simp
    let eTop : M ≃ₗ[ℤ_[2]] B.orthogonal (LinearMap.range (0 : _ →ₗ[ℤ_[2]] M)) :=
      Submodule.topEquiv.symm.trans (LinearEquiv.ofEq ⊤ _ horth.symm)
    let t := (b.reindex (finCongr (by omega : 2 * 0 + r = r))).map eTop
    refine ⟨0, fun _ _ ↦ by simp [hyperbolicPlaneLocalPow_apply], t, ?_⟩
    have hmat : (B.restrict _).toMatrix t =
        (B.toMatrix b).submatrix (finCongr (by omega : 2 * 0 + r = r)).symm
          (finCongr (by omega : 2 * 0 + r = r)).symm := by
      ext i j; simp [t, eTop, LinearMap.BilinForm.toMatrix_apply]
    rw [hmat, Matrix.det_submatrix_equiv_self]; exact hdet
  | succ k ih =>
    intro M _ _ B hB heven r hr b hdet
    obtain ⟨e, f, hef, hee, hff⟩ :=
      exists_hyperbolic_pair_of_even_dyadic hB heven (by omega : 4 ≤ 2 * (k + 1) + r) b hdet
    have hfe : B f e = 1 := by rw [← hB.eq, hef]
    let G : Matrix (Fin 2) (Fin 2) ℤ_[2] := Matrix.of fun i j ↦ if i = j then 0 else 1
    have hG : ∀ i j : Fin 2, B (![e, f] i) (![e, f] j) = G i j := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [G, hee, hef, hfe, hff]
    have hdetU : IsUnit G.det := by rw [Matrix.det_fin_two]; simp [G]
    let b' : Basis (Fin ((2 * k + r) + 2)) ℤ_[2] M := b.reindex (finCongr (by omega))
    have hdet' : IsUnit (B.toMatrix b').det := by
      have hre : B.toMatrix b' = (B.toMatrix b).submatrix (finCongr (by omega)).symm
          (finCongr (by omega)).symm := by ext i j; simp [b', LinearMap.BilinForm.toMatrix_apply]
      rw [hre, Matrix.det_submatrix_equiv_self]; exact hdet
    obtain ⟨-, t₁, _, _, hdetT₁⟩ := hB.exists_basis_orthogonal b' hG hdetU
    have hT₁det : IsUnit ((B.restrict _).toMatrix t₁).det := by
      rw [hdetT₁] at hdet'; exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hdet')
    let T₁ := B.orthogonal (Submodule.span ℤ_[2] (Set.range ![e, f]))
    obtain ⟨ι', hι', t₂, hdetT₂⟩ := ih (hB.restrict T₁) (fun x ↦ heven x) hr t₁ hT₁det
    let ι := prependHyperbolicPair e f (T₁.subtype.comp ι')
    have hι_app : ∀ x y, B (ι x) (ι y) = hyperbolicPlaneLocalPow 2 (k + 1) x y :=
      prependHyperbolicPair_preserves hB hef hee hff hι' fun g ↦
        ⟨by rw [hB.eq]; exact (ι' g).2 e (Submodule.subset_span ⟨0, rfl⟩),
         by rw [hB.eq]; exact (ι' g).2 f (Submodule.subset_span ⟨1, rfl⟩)⟩
    have hT₂_eq : ((B.restrict T₁).orthogonal (LinearMap.range ι')).map T₁.subtype =
        B.orthogonal (LinearMap.range ι) := by
      apply le_antisymm
      · rintro _ ⟨⟨z, hz⟩, hzo, rfl⟩ _ ⟨g, rfl⟩
        have h1 : B e z = 0 := hz e (Submodule.subset_span ⟨0, rfl⟩)
        have h2 : B f z = 0 := hz f (Submodule.subset_span ⟨1, rfl⟩)
        have h3 : B (ι' (fun a ↦ g (a.1.succ, a.2)) : M) z = 0 := hzo _ ⟨_, rfl⟩
        change B (g (0, 0) • e + g (0, 1) • f + (ι' (fun a ↦ g (a.1.succ, a.2)) : M)) z = 0
        simp [h1, h2, h3]
      · intro w hw
        have hwT₁ : w ∈ T₁ := by
          intro p hp
          refine Submodule.span_induction (p := fun p _ ↦ B p w = 0)
            (fun y hy ↦ ?_) (by simp)
            (fun a b _ _ ha hb ↦ by rw [map_add, LinearMap.add_apply, ha, hb, add_zero])
            (fun c a _ ha ↦ by rw [map_smul, LinearMap.smul_apply, ha, smul_zero]) hp
          rcases hy with ⟨i, rfl⟩
          fin_cases i
          · let ge : Fin (k + 1) × Fin 2 → ℤ_[2] :=
              fun a ↦ if a.1 = 0 ∧ a.2 = 0 then 1 else 0
            have h0 : (fun a : Fin k × Fin 2 ↦ ge (a.1.succ, a.2)) = 0 :=
              funext fun a ↦ by simp [ge, Fin.succ_ne_zero]
            exact hw e ⟨ge, by
              change ge (0, 0) • e + ge (0, 1) • f + (ι' (fun a ↦ ge (a.1.succ, a.2)) : M) = e
              rw [h0]; simp [ge]⟩
          · let gf : Fin (k + 1) × Fin 2 → ℤ_[2] :=
              fun a ↦ if a.1 = 0 ∧ a.2 = 1 then 1 else 0
            have h0 : (fun a : Fin k × Fin 2 ↦ gf (a.1.succ, a.2)) = 0 :=
              funext fun a ↦ by simp [gf, Fin.succ_ne_zero]
            exact hw f ⟨gf, by
              change gf (0, 0) • e + gf (0, 1) • f + (ι' (fun a ↦ gf (a.1.succ, a.2)) : M) = f
              rw [h0]; simp [gf]⟩
        refine ⟨⟨w, hwT₁⟩, fun _ ⟨g', hg'⟩ ↦ ?_, rfl⟩
        subst hg'
        let g : Fin (k + 1) × Fin 2 → ℤ_[2] := fun a ↦ Fin.cases 0 (fun j' ↦ g' (j', a.2)) a.1
        exact hw (ι' g' : M) ⟨g, by
          change g (0, 0) • e + g (0, 1) • f + (ι' (fun a ↦ g (a.1.succ, a.2)) : M) = _
          simp [g]⟩
    let eT₂ := (Submodule.equivMapOfInjective T₁.subtype T₁.injective_subtype _).trans
      (LinearEquiv.ofEq _ _ hT₂_eq)
    refine ⟨ι, hι_app, t₂.map eT₂, ?_⟩
    have hmat : (B.restrict _).toMatrix (t₂.map eT₂) =
        ((B.restrict T₁).restrict _).toMatrix t₂ := by
      ext i j; simp [eT₂, LinearMap.BilinForm.toMatrix_apply]
    rw [hmat]; exact hdetT₂

/-- **Dyadic `p = 2` local hyperbolic splitting (Case 1: `a₂ ≥ 2k + 2`).**
If `L` is nondegenerate and even, and `2 * k + 2 ≤ Module.finrank ℤ L - L.discriminantPLength 2`,
then `L.SplitsLocalHyperbolic 2 k`. -/
theorem splitsLocalHyperbolic_two_of_le (L : IntegralLattice V) [L.IsNondegenerate]
    (hL : L.IsEven) (k : ℕ)
    (hrk : 2 * k + 2 ≤ Module.finrank ℤ L - L.discriminantPLength 2) :
    L.SplitsLocalHyperbolic 2 k := by
  obtain ⟨N, hN⟩ := L.exists_isJordanSplitting_localIntegralForm 2 L.form_nondegenerate
  have hfin := L.finrank_jordanZero_add_discriminantPLength 2 hN
  set a := Module.finrank ℤ_[2] (N 0)
  have : Module.Free ℤ_[2] (N 0) := hN.free 0
  have : Module.Finite ℤ_[2] (N 0) := hN.finite 0
  have hperf0 : ((L.localIntegralForm 2).restrict (N 0)).IsPerfPair :=
    LinearMap.BilinForm.isModular_one_iff.mp (by simpa using hN.isModular 0)
  let b0 := Module.finBasisOfFinrankEq ℤ_[2] (N 0) (by omega : a = 2 * k + (a - 2 * k))
  obtain ⟨ι, hι, -, -⟩ :=
    exists_linearMap_hyperbolic_of_even_dyadic k ((L.isSymm_localIntegralForm 2).restrict (N 0))
      (fun x ↦ hL.two_dvd_localIntegralForm_apply_self (x : L.LocalCarrier 2))
      (by omega : 2 ≤ a - 2 * k) b0 (b0.isUnit_det_of_isPerfPair b0 _ hperf0)
  exact splitsLocalHyperbolic_of_linearMap ((N 0).subtype.comp ι) hι

private theorem exists_jordanOne_norm_two_mul_unit (L : IntegralLattice V)
    (hL : L.IsEven) {N : ℕ → Submodule ℤ_[2] (L.LocalCarrier 2)}
    (hN : (L.localIntegralForm 2).IsJordanSplitting (2 : ℤ_[2]) N)
    (hz : ∃ z ∈ L.discriminantPTorsion 2, 2 • L.discriminantQuadraticMap hL z ≠ 0) :
    ∃ w ∈ N 1, ∃ u : ℤ_[2]ˣ, L.localIntegralForm 2 w w = 2 * (u : ℤ_[2]) := by
  obtain ⟨z, hz2, hq⟩ := hz
  induction z using Submodule.Quotient.induction_on with
  | _ x =>
    have h2x_mem : (2 : ℤ) • (x : V) ∈ L.carrier := by
      have hmk : Submodule.Quotient.mk ((2 : ℕ) • x) = (0 : L.DiscriminantGroup) := by
        simpa [Submodule.Quotient.mk_smul] using (L.mem_discriminantPTorsion_iff 2 _).mp hz2
      simpa [two_nsmul, two_zsmul] using
        (L.mem_carrierInDual_iff _).mp ((Submodule.Quotient.mk_eq_zero _).mp hmk)
    let l : L := ⟨(2 : ℤ) • (x : V), h2x_mem⟩
    let y : L.LocalCarrier 2 := (1 : ℤ_[2]) ⊗ₜ l
    have hB_yy : L.localIntegralForm 2 y y = (L.integralForm l l : ℤ_[2]) := by simp [y]
    have hl_int : (L.integralForm l l : ℚ) = 4 * L.form x x := by
      rw [L.integralForm_cast]
      change L.form ((2 : ℤ) • (x : V)) ((2 : ℤ) • (x : V)) = 4 * L.form x x
      simp only [two_zsmul, map_add, LinearMap.add_apply]; ring
    have hnot4 : ¬ (4 : ℤ_[2]) ∣ L.localIntegralForm 2 y y := by
      rintro ⟨c, hc⟩
      have hmod := (PadicInt.toZModPow_eq_zero_iff_dvd 2 (L.integralForm l l : ℤ_[2])).mpr
        ⟨c, by rw [← hB_yy, hc]; ring⟩
      rw [map_intCast] at hmod
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ 2)).mp hmod
      apply hq
      rw [L.discriminantQuadraticMap_mk hL x, two_nsmul, ← AddCircle.coe_add, add_halves]
      refine (AddCircle.coe_eq_zero_iff_mem_one _).mpr (Submodule.mem_one.mpr ⟨k, ?_⟩)
      have hk' : (4 : ℚ) * L.form x x = 4 * (k : ℚ) := by rw [← hl_int, hk]; push_cast; ring
      simp [mul_left_cancel₀ (by norm_num : (4 : ℚ) ≠ 0) hk']
    have h2dvd_all : ∀ v : L.LocalCarrier 2, (2 : ℤ_[2]) ∣ L.localIntegralForm 2 y v := by
      intro v
      induction v using TensorProduct.inductionOn with
      | add _ _ hv₁ hv₂ => rw [map_add]; exact dvd_add hv₁ hv₂
      | tmul a w =>
        rw [localIntegralForm_tmul, one_mul]
        have hlw : L.integralForm l w = 2 * L.dualPairing x w := by
          apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℚ))
          rw [Int.cast_mul, Int.cast_ofNat, L.integralForm_cast, L.dualPairing_cast]
          change L.form ((2 : ℤ) • (x : V)) w = 2 * L.form x w
          simp only [two_zsmul, map_add, LinearMap.add_apply]; ring
        rw [hlw]; exact ⟨a * (L.dualPairing x w : ℤ_[2]), by push_cast; ring⟩
    have hy12 : y ∈ (⨆ i ∈ Set.Iic (1 : ℕ), N i) ⊔ (⨆ i ∈ Set.Ici (2 : ℕ), N i) := by
      rw [(hN.isCompl_biSup_Iic_biSup_Ici 1).sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hy12 with ⟨yle1, hyle1, y₂, hy₂, hy_eq⟩
    have hle01 : (⨆ i ∈ Set.Iic (1 : ℕ), N i) ≤ N 0 ⊔ N 1 :=
      iSup₂_le fun i (hi : i ≤ 1) ↦ by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
        · exact le_sup_left
        · exact le_sup_right
    rcases Submodule.mem_sup.mp (hle01 hyle1) with ⟨w₀, hw₀, y₁, hy₁, hy_eq01⟩
    have hy_decomp : y = w₀ + y₁ + y₂ := by rw [← hy_eq, ← hy_eq01]
    have h01 : L.localIntegralForm 2 w₀ y₁ = 0 := hN.apply_eq_zero 0 1 (by decide) w₀ hw₀ y₁ hy₁
    have h02 : L.localIntegralForm 2 w₀ y₂ = 0 := by
      have hw₀' : w₀ ∈ ⨆ i ∈ ({0} : Set ℕ), N i := by simpa using hw₀
      exact (L.localIntegralForm 2).apply_eq_zero_of_mem_biSup hN.apply_eq_zero
        (Set.disjoint_singleton_left.mpr (by simp)) hw₀' hy₂
    have h12 : L.localIntegralForm 2 y₁ y₂ = 0 := by
      have hy₁' : y₁ ∈ ⨆ i ∈ ({1} : Set ℕ), N i := by simpa using hy₁
      exact (L.localIntegralForm 2).apply_eq_zero_of_mem_biSup hN.apply_eq_zero
        (Set.disjoint_singleton_left.mpr (by simp)) hy₁' hy₂
    have hsymm := L.isSymm_localIntegralForm 2
    have h4w₀ : (4 : ℤ_[2]) ∣ L.localIntegralForm 2 w₀ w₀ := by
      have hperf0 : ((L.localIntegralForm 2).restrict (N 0)).IsPerfPair :=
        LinearMap.BilinForm.isModular_one_iff.mp (by simpa using hN.isModular 0)
      have hdiv0 (v : N 0) : (2 : ℤ_[2]) ∣ L.localIntegralForm 2 w₀ v := by
        have hv1 := hN.apply_eq_zero 1 0 (by decide) y₁ hy₁ v v.2
        have hv' : (v : L.LocalCarrier 2) ∈ ⨆ i ∈ ({0} : Set ℕ), N i := by simp [v.2]
        have hv2 := (L.localIntegralForm 2).apply_eq_zero_of_mem_biSup hN.apply_eq_zero
          (Set.disjoint_singleton_right.mpr (by simp)) hy₂ hv'
        have : L.localIntegralForm 2 y v = L.localIntegralForm 2 w₀ v := by
          rw [hy_decomp, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hv1, hv2,
            add_zero, add_zero]
        exact this ▸ h2dvd_all v
      have : Module.Free ℤ_[2] (N 0) := hN.free 0
      have : Module.Finite ℤ_[2] (N 0) := hN.finite 0
      let b0 := Module.finBasis ℤ_[2] (N 0)
      choose c hc using fun j ↦ hdiv0 (b0 j)
      obtain ⟨u₀, hu₀⟩ := hperf0.bijective_left.surjective (b0.constr ℤ_[2] c)
      have hw₀_eq : (⟨w₀, hw₀⟩ : N 0) = (2 : ℤ_[2]) • u₀ :=
        hperf0.bijective_left.injective <| b0.ext fun j ↦ by
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hu₀, Basis.constr_basis]
          exact hc j
      have hw₀_val : w₀ = (2 : ℤ_[2]) • (u₀ : L.LocalCarrier 2) := congrArg Subtype.val hw₀_eq
      rw [hw₀_val, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
      exact ⟨L.localIntegralForm 2 u₀ u₀, by ring⟩
    have h4y₂ : (4 : ℤ_[2]) ∣ L.localIntegralForm 2 y₂ y₂ := by
      have hle : ⨆ i ∈ Set.Ici (2 : ℕ), N i ≤
          Submodule.span ℤ_[2] {z | (4 : ℤ_[2]) ∣ L.localIntegralForm 2 z y₂} :=
        iSup₂_le fun i hi z hz ↦ Submodule.subset_span <|
          dvd_trans (by rw [show (4 : ℤ_[2]) = (2 : ℤ_[2]) ^ 2 by norm_num]; exact pow_dvd_pow _ hi)
            (hN.pow_dvd_apply hz y₂)
      refine Submodule.span_induction (p := fun z _ ↦ (4 : ℤ_[2]) ∣ L.localIntegralForm 2 z y₂)
        (fun _ hz ↦ hz) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add, LinearMap.add_apply]; exact dvd_add ha hb)
        (fun c _ _ ha ↦ by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact dvd_mul_of_dvd_right ha c)
        (hle hy₂)
    have hnot4_y₁ : ¬ (4 : ℤ_[2]) ∣ L.localIntegralForm 2 y₁ y₁ := fun h4y₁ ↦ hnot4 <| by
      have h10 : L.localIntegralForm 2 y₁ w₀ = 0 := by rw [hsymm.eq, h01]
      have h20 : L.localIntegralForm 2 y₂ w₀ = 0 := by rw [hsymm.eq, h02]
      have h21 : L.localIntegralForm 2 y₂ y₁ = 0 := by rw [hsymm.eq, h12]
      rw [hy_decomp]
      simp only [map_add, LinearMap.add_apply, h01, h02, h10, h12, h20, h21, add_zero, zero_add]
      exact dvd_add (dvd_add h4w₀ h4y₁) h4y₂
    obtain ⟨r, hr⟩ : (2 : ℤ_[2]) ∣ L.localIntegralForm 2 y₁ y₁ := by
      simpa using hN.pow_dvd_apply hy₁ y₁
    have hru : IsUnit r := by
      by_contra hnu
      have h2r : (2 : ℤ_[2]) ∣ r := by
        have hm := (IsLocalRing.mem_maximalIdeal _).mpr hnu
        rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
      obtain ⟨s, rfl⟩ := h2r
      exact hnot4_y₁ ⟨s, by rw [hr]; ring⟩
    exact ⟨y₁, hy₁, hru.unit, hr⟩

/-- **Dyadic `p = 2` local hyperbolic splitting (Case 2: sharp boundary `a₂ = 2k`, `1 ≤ k`,
with an odd `2`-torsion class).** -/
theorem splitsLocalHyperbolic_two_of_eq_of_exists_two_nsmul_quadratic_ne_zero
    (L : IntegralLattice V) [L.IsNondegenerate] (hL : L.IsEven) (k : ℕ) (hk : 1 ≤ k)
    (hrk : Module.finrank ℤ L - L.discriminantPLength 2 = 2 * k)
    (hz : ∃ z ∈ L.discriminantPTorsion 2, 2 • L.discriminantQuadraticMap hL z ≠ 0) :
    L.SplitsLocalHyperbolic 2 k := by
  have : HenselianLocalRing ℤ_[2] := TauCeti.IsAdicComplete.henselianLocalRing ℤ_[2]
  have hR : Nat.card (IsLocalRing.ResidueField ℤ_[2]) = 2 := PadicInt.card_residueField 2
  obtain ⟨N, hN⟩ := L.exists_isJordanSplitting_localIntegralForm 2 L.form_nondegenerate
  have hfin := L.finrank_jordanZero_add_discriminantPLength 2 hN
  have : Module.Free ℤ_[2] (N 0) := hN.free 0
  have : Module.Finite ℤ_[2] (N 0) := hN.finite 0
  have hperf0 : ((L.localIntegralForm 2).restrict (N 0)).IsPerfPair :=
    LinearMap.BilinForm.isModular_one_iff.mp (by simpa using hN.isModular 0)
  let b0 := Module.finBasisOfFinrankEq ℤ_[2] (N 0) (by omega :
    Module.finrank ℤ_[2] (N 0) = 2 * (k - 1) + 2)
  obtain ⟨ι₀, hι₀, bR₂, hdetR₂⟩ :=
    exists_linearMap_hyperbolic_of_even_dyadic (k - 1)
      ((L.isSymm_localIntegralForm 2).restrict (N 0))
      (fun x ↦ hL.two_dvd_localIntegralForm_apply_self (x : L.LocalCarrier 2))
      (le_refl 2) b0 (b0.isUnit_det_of_isPerfPair b0 _ hperf0)
  have hsymm := L.isSymm_localIntegralForm 2
  let R₂ := ((L.localIntegralForm 2).restrict (N 0)).orthogonal (LinearMap.range ι₀)
  have hR₂_even (x : R₂) :
      (2 : ℤ_[2]) ∣ (((L.localIntegralForm 2).restrict (N 0)).restrict R₂) x x :=
    hL.two_dvd_localIntegralForm_apply_self (x.1 : L.LocalCarrier 2)
  obtain ⟨j, -, hj⟩ :=
    LinearMap.BilinForm.exists_index_ne_zero_isUnit_apply_of_not_isUnit_diag_of_isUnit_det _ bR₂
      (fun hu ↦ PadicInt.not_isUnit_two (isUnit_of_dvd_unit (hR₂_even _) hu)) hdetR₂
  obtain ⟨e, f, hef, hUV⟩ :=
    ((hsymm.restrict (N 0)).restrict R₂).exists_hyperbolic_or_exists_two_one_one_two hR hR₂_even hj
  have hpair : ∃ e' f' : L.LocalCarrier 2,
      L.localIntegralForm 2 e' f' = 1 ∧ L.localIntegralForm 2 e' e' = 0 ∧
      L.localIntegralForm 2 f' f' = 0 ∧
      (∀ g, L.localIntegralForm 2 (ι₀ g : L.LocalCarrier 2) e' = 0 ∧
            L.localIntegralForm 2 (ι₀ g : L.LocalCarrier 2) f' = 0) := by
    rcases hUV with ⟨hee, hff⟩ | ⟨hee, hff⟩
    · exact ⟨e, f, hef, hee, hff, fun g ↦ ⟨e.2 _ ⟨g, rfl⟩, f.2 _ ⟨g, rfl⟩⟩⟩
    · obtain ⟨w, hw, u, hww⟩ := exists_jordanOne_norm_two_mul_unit L hL hN hz
      have hew : L.localIntegralForm 2 e w = 0 := hN.apply_eq_zero 0 1 (by decide) e e.1.2 w hw
      have hwe : L.localIntegralForm 2 w e = 0 := by rw [hsymm.eq, hew]
      have hfw : L.localIntegralForm 2 f w = 0 := hN.apply_eq_zero 0 1 (by decide) f f.1.2 w hw
      have hwf : L.localIntegralForm 2 w f = 0 := by rw [hsymm.eq, hfw]
      have hef' : L.localIntegralForm 2 e f = 1 := hef
      have hfe' : L.localIntegralForm 2 f e = 1 := by rw [← hsymm.eq, hef']
      have hee' : L.localIntegralForm 2 e e = 2 := hee
      have hff' : L.localIntegralForm 2 f f = 2 := hff
      have h1u : (1 : ℤ_[2]) + (u : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
        convert (IsLocalRing.maximalIdeal ℤ_[2]).add_mem
          (IsLocalRing.sub_one_mem_maximalIdeal_of_card_residueField_eq_two hR u.isUnit)
          (IsLocalRing.two_mem_maximalIdeal_of_card_residueField_eq_two hR) using 1; ring
      obtain ⟨t, ht, htm⟩ := Polynomial.exists_isRoot_sub_mem (J := IsLocalRing.maximalIdeal ℤ_[2])
        (Polynomial.C (1 : ℤ_[2]) * Polynomial.X ^ 2 + Polynomial.X +
          Polynomial.C (1 + (u : ℤ_[2]))) (a₀ := 0) (by simpa using h1u) (by simp)
      have ht' : t ^ 2 + t + (1 + (u : ℤ_[2])) = 0 := by simpa using ht
      have hs : IsUnit (1 + 2 * t) :=
        TauCeti.isUnit_add_of_isUnit_of_not_isUnit isUnit_one
          ((IsLocalRing.mem_maximalIdeal _).mp
            ((IsLocalRing.maximalIdeal ℤ_[2]).mul_mem_left 2 (by simpa using htm)))
      let u0 : L.LocalCarrier 2 := (e : L.LocalCarrier 2) + w + t • (f : L.LocalCarrier 2)
      let w0 : L.LocalCarrier 2 := (↑hs.unit⁻¹ : ℤ_[2]) • (f : L.LocalCarrier 2)
      have hu0u0 : L.localIntegralForm 2 u0 u0 = 0 := by
        simp only [u0, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hew, hwe, hfw, hwf, hww, hef', hfe', hee', hff']
        linear_combination 2 * ht'
      have hu0w0 : L.localIntegralForm 2 u0 w0 = 1 := by
        simp only [u0, w0, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, hwf, hef', hff']
        linear_combination hs.val_inv_mul
      have hw0w0 : L.localIntegralForm 2 w0 w0 = 2 * ((↑hs.unit⁻¹ : ℤ_[2]) ^ 2) := by
        simp only [w0, map_smul, LinearMap.smul_apply, smul_eq_mul, hff']; ring
      refine ⟨u0, w0 - ((↑hs.unit⁻¹ : ℤ_[2]) ^ 2) • u0, by simp [hu0u0, hu0w0], hu0u0, ?_,
        fun g ↦ ?_⟩
      · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hu0u0, hu0w0, hw0w0, hsymm.eq w0 u0]; ring
      · have hge : L.localIntegralForm 2 (ι₀ g : L.LocalCarrier 2) e = 0 := e.2 _ ⟨g, rfl⟩
        have hgf : L.localIntegralForm 2 (ι₀ g : L.LocalCarrier 2) f = 0 := f.2 _ ⟨g, rfl⟩
        have hgw : L.localIntegralForm 2 (ι₀ g : L.LocalCarrier 2) w = 0 :=
          hN.apply_eq_zero 0 1 (by decide) (ι₀ g) (ι₀ g).2 w hw
        have hgu0 : L.localIntegralForm 2 (ι₀ g : L.LocalCarrier 2) u0 = 0 := by
          simp [u0, hge, hgf, hgw]
        exact ⟨hgu0, by simp [w0, hgf, hgu0]⟩
  obtain ⟨e', f', hef', hee', hff', horth₀⟩ := hpair
  have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  let reidx : (Fin k × Fin 2 → ℤ_[2]) →ₗ[ℤ_[2]] (Fin ((k - 1) + 1) × Fin 2 → ℤ_[2]) :=
    { toFun := fun g a ↦ g (finCongr hk_eq a.1, a.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine splitsLocalHyperbolic_of_linearMap
    ((prependHyperbolicPair e' f' ((N 0).subtype.comp ι₀)).comp reidx) fun x y ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    prependHyperbolicPair_preserves hsymm hef' hee' hff' hι₀ horth₀,
    hyperbolicPlaneLocalPow_apply, hyperbolicPlaneLocalPow_apply, ← Equiv.sum_comp (finCongr hk_eq)]
  rfl

/-- **Combined rank-`≥ 12` local hyperbolic splitting criterion.**
If `L` is even and nondegenerate of rank `≥ 12`, with `ℓ_p(A_L) ≤ 5` for every odd prime `p`,
`ℓ_2(A_L) ≤ 6`, and if `ℓ_2(A_L) = 6` then `∃ z ∈ A_L[2], 2 • q_L(z) ≠ 0`, then
`L.SplitsLocalHyperbolic p 3` at every prime `p`. -/
theorem splitsLocalHyperbolic_three_of_rank_ge_twelve (L : IntegralLattice V) [L.IsNondegenerate]
    (hL : L.IsEven) (hrk : 12 ≤ Module.finrank ℤ L)
    (hodd : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → L.discriminantPLength p ≤ 5)
    (h2_le : L.discriminantPLength 2 ≤ 6)
    (h2_eq : L.discriminantPLength 2 = 6 →
      ∃ z ∈ L.discriminantPTorsion 2, 2 • L.discriminantQuadraticMap hL z ≠ 0) :
    ∀ (p : ℕ) [Fact p.Prime], L.SplitsLocalHyperbolic p 3 := by
  intro p _
  by_cases hp : p = 2
  · subst hp
    by_cases h8 : 8 ≤ Module.finrank ℤ L - L.discriminantPLength 2
    · exact L.splitsLocalHyperbolic_two_of_le hL 3 h8
    · obtain ⟨N, hN⟩ := L.exists_isJordanSplitting_localIntegralForm 2 L.form_nondegenerate
      have hfin := L.finrank_jordanZero_add_discriminantPLength 2 hN
      have : Module.Free ℤ_[2] (N 0) := hN.free 0
      have : Module.Finite ℤ_[2] (N 0) := hN.finite 0
      have hperf0 : ((L.localIntegralForm 2).restrict (N 0)).IsPerfPair :=
        LinearMap.BilinForm.isModular_one_iff.mp (by simpa using hN.isModular 0)
      obtain ⟨m, hm⟩ : Even (Module.finrank ℤ_[2] (N 0)) :=
        ((L.isSymm_localIntegralForm 2).restrict (N 0)).even_finrank_of_isPerfPair _ fun x hu ↦
          PadicInt.not_isUnit_two
            (isUnit_of_dvd_unit (hL.two_dvd_localIntegralForm_apply_self (x : L.LocalCarrier 2)) hu)
      exact L.splitsLocalHyperbolic_two_of_eq_of_exists_two_nsmul_quadratic_ne_zero hL 3
        (by decide) (by omega) (h2_eq (by omega))
  · exact L.splitsLocalHyperbolic_of_odd p hp 3 (by have := hodd p hp; omega)

end LocalHyperbolic

/-! ## Overlattice discriminant-kernel finite index and scalar refinement -/

section CongruenceRefinement

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

private theorem le_ofIsotropicSubgroup_carrier (L : IntegralLattice V) [L.IsNondegenerate]
    (hL : L.IsEven) {H : AddSubgroup L.DiscriminantGroup}
    (hH : (L.discriminantQuadraticModule hL).IsIsotropic H) :
    L.carrier ≤ (L.ofIsotropicSubgroup hL H hH).carrier := by
  rw [L.ofIsotropicSubgroup_carrier hL H hH]
  exact (L.intermediateCarrierOfDiscriminantSubgroup H).2.1

private theorem ofIsotropicSubgroup_carrier_le_dualCarrier (L : IntegralLattice V)
    [L.IsNondegenerate] (hL : L.IsEven) {H : AddSubgroup L.DiscriminantGroup}
    (hH : (L.discriminantQuadraticModule hL).IsIsotropic H) :
    (L.ofIsotropicSubgroup hL H hH).carrier ≤ L.dualCarrier := by
  rw [L.ofIsotropicSubgroup_carrier hL H hH]
  exact (L.intermediateCarrierOfDiscriminantSubgroup H).2.2

/-- For an even nondegenerate lattice `L` and an isotropic subgroup `H ≤ A_L` with overlattice
`M := L.ofIsotropicSubgroup hL H hH`, the image of `Õ(L)` under `evenOverlatticeLiftHom` lies in
`Õ(M)`. -/
theorem map_discriminantKernel_evenOverlatticeLiftHom_le (L : IntegralLattice V)
    [L.IsNondegenerate] (hL : L.IsEven) {H : AddSubgroup L.DiscriminantGroup}
    (hH : (L.discriminantQuadraticModule hL).IsIsotropic H) :
    ((Isometry.discriminantKernel L).subgroupOf (L.overlatticeStabilizer H)).map
        (L.evenOverlatticeLiftHom hL hH) ≤
      Isometry.discriminantKernel (L.ofIsotropicSubgroup hL H hH) := by
  rintro _ ⟨g, hg, rfl⟩
  have hg' : (g : Isometry L L) ∈ Isometry.discriminantKernel L := hg
  rw [Isometry.mem_discriminantKernel_iff] at hg' ⊢
  intro x hx
  have hxL : x ∈ L.dualCarrier := by
    rw [LinearMap.BilinForm.mem_dualSubmodule] at hx ⊢
    intro z hz
    have hxz := hx z (L.le_ofIsotropicSubgroup_carrier hL hH hz)
    rwa [L.ofIsotropicSubgroup_form hL H hH] at hxz
  rw [L.evenOverlatticeLiftHom_apply hL hH g x]
  exact L.le_ofIsotropicSubgroup_carrier hL hH (hg' x hxL)

/-- **Overlattice discriminant-kernel finite index in `O(M)`.**
The image of `Õ(L)` under `evenOverlatticeLiftHom` contains `congruenceSubgroup M (|A_L| ^ 2)`,
and hence has finite index in `O(M)`. -/
theorem finiteIndex_map_discriminantKernel_evenOverlatticeLiftHom (L : IntegralLattice V)
    [L.IsNondegenerate] (hL : L.IsEven) {H : AddSubgroup L.DiscriminantGroup}
    (hH : (L.discriminantQuadraticModule hL).IsIsotropic H) :
    (((Isometry.discriminantKernel L).subgroupOf (L.overlatticeStabilizer H)).map
      (L.evenOverlatticeLiftHom hL hH)).FiniteIndex := by
  let M := L.ofIsotropicSubgroup hL H hH
  let d : ℤ := (Nat.card L.DiscriminantGroup : ℤ)
  have hd_ne : d ≠ 0 := Int.natCast_ne_zero.mpr (Nat.card_pos (α := L.DiscriminantGroup)).ne'
  have hd_ann : ∀ x : V, x ∈ L.dualCarrier → (d : ℚ) • x ∈ L.carrier := by
    intro x hx
    let : Fintype L.DiscriminantGroup := Fintype.ofFinite _
    have hord : Nat.card L.DiscriminantGroup •
        (Submodule.Quotient.mk ⟨x, hx⟩ : L.DiscriminantGroup) = 0 := by
      rw [Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hord
    have hmem := (L.mem_carrierInDual_iff _).mp hord
    have hcoe : (d : ℚ) • x = Nat.card L.DiscriminantGroup • x := by
      simp [d, ← Nat.cast_smul_eq_nsmul ℚ]
    rwa [hcoe]
  have hM_le_dual := L.ofIsotropicSubgroup_carrier_le_dualCarrier hL hH
  have hL_le_M := L.le_ofIsotropicSubgroup_carrier hL hH
  have hcong_le : Isometry.congruenceSubgroup M (d ^ 2) ≤
      ((Isometry.discriminantKernel L).subgroupOf (L.overlatticeStabilizer H)).map
        (L.evenOverlatticeLiftHom hL hH) := by
    intro f hf
    have hpres : ∀ (φ : Isometry M M), φ ∈ Isometry.congruenceSubgroup M (d ^ 2) →
        ∀ x ∈ L.carrier, φ x ∈ L.carrier := by
      intro φ hφ x hx
      obtain ⟨y, hy⟩ := (Isometry.mem_congruenceSubgroup_iff.mp hφ) ⟨x, hL_le_M hx⟩
      have hval : φ x - x = (d ^ 2 : ℤ) • (y : V) := by
        simpa [Isometry.coe_carrierEquiv_apply] using congrArg Subtype.val hy
      have hd2y : (d ^ 2 : ℤ) • (y : V) ∈ L.carrier := by
        convert L.carrier.smul_mem d (hd_ann y (hM_le_dual y.2)) using 1
        rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow, sq, mul_smul]
      have hsum := L.carrier.add_mem hd2y hx
      rwa [← hval, sub_add_cancel] at hsum
    let g : Isometry L L :=
      { toIsometryEquiv :=
          { toLinearEquiv := f.toIsometryEquiv.toLinearEquiv
            map_app' := fun x y ↦ by simpa [M] using f.map_app x y }
        map_carrier := by
          apply le_antisymm
          · rintro _ ⟨x, hx, rfl⟩; exact hpres f hf x hx
          · intro x hx
            exact ⟨f⁻¹ x, hpres f⁻¹ (inv_mem hf) x hx, f.apply_symm_apply x⟩ }
    have hg_ker : g ∈ Isometry.discriminantKernel L := by
      rw [Isometry.mem_discriminantKernel_iff]
      intro x hx
      obtain ⟨y, hy⟩ :=
        (Isometry.mem_congruenceSubgroup_iff.mp hf) ⟨(d : ℚ) • x, hL_le_M (hd_ann x hx)⟩
      have hval : f ((d : ℚ) • x) - (d : ℚ) • x = (d ^ 2 : ℤ) • (y : V) := by
        simpa [Isometry.coe_carrierEquiv_apply] using congrArg Subtype.val hy
      have hdiff : (d : ℚ) • (f x - x) = (d : ℚ) • ((d : ℚ) • (y : V)) := by
        rw [smul_sub, ← map_smul, hval, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow, sq, mul_smul]
      have hgx : g x = f x := rfl
      rw [hgx, smul_right_injective V (Int.cast_ne_zero.mpr hd_ne) hdiff]
      exact hd_ann y (hM_le_dual y.2)
    have hg_stab := L.discriminantKernel_le_overlatticeStabilizer H hg_ker
    exact ⟨⟨g, hg_stab⟩, hg_ker, Isometry.ext fun x ↦ L.evenOverlatticeLiftHom_apply hL hH _ x⟩
  have := Isometry.finiteIndex_congruenceSubgroup M (pow_ne_zero 2 hd_ne)
  exact Subgroup.finiteIndex_of_le hcong_le

/-- **Overlattice discriminant-kernel finite index in `Õ(M)`.** -/
theorem finiteIndex_map_discriminantKernel_evenOverlatticeLiftHom_in_discriminantKernel
    (L : IntegralLattice V) [L.IsNondegenerate] (hL : L.IsEven)
    {H : AddSubgroup L.DiscriminantGroup}
    (hH : (L.discriminantQuadraticModule hL).IsIsotropic H) :
    ((((Isometry.discriminantKernel L).subgroupOf (L.overlatticeStabilizer H)).map
        (L.evenOverlatticeLiftHom hL hH)).subgroupOf
      (Isometry.discriminantKernel (L.ofIsotropicSubgroup hL H hH))).FiniteIndex := by
  have := L.finiteIndex_map_discriminantKernel_evenOverlatticeLiftHom hL hH
  infer_instance

private theorem mem_carrierDilation_iff (L : IntegralLattice V) (a : ℤ) (ha : a ≠ 0) (x : V) :
    x ∈ (L.carrierDilation a ha).carrier ↔ ∃ y ∈ L.carrier, (a : ℚ) • y = x := by
  simp [carrierDilation_carrier, LinearEquiv.smulOfNeZero_apply]

private theorem carrierDilation_isometry_mem_carrier (L : IntegralLattice V) (a : ℤ) (ha : a ≠ 0)
    (g : Isometry (L.carrierDilation a ha) (L.carrierDilation a ha)) (x : V) (hx : x ∈ L.carrier) :
    g x ∈ L.carrier := by
  have haq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  obtain ⟨y, hy, hy_eq⟩ := (L.mem_carrierDilation_iff a ha _).mp
    ((g.apply_mem_carrier_iff _).mpr ((L.mem_carrierDilation_iff a ha _).mpr ⟨x, hx, rfl⟩))
  have hyx : y = g x := smul_right_injective V haq (hy_eq.trans (map_smul g (a : ℚ) x))
  exact hyx ▸ hy

/-- Carrier dilation by `a ≠ 0` induces a canonical group isomorphism `O(a L) ≃* O(L)` acting by
the same ambient map on `V`. -/
noncomputable def carrierDilationIsometryEquiv (L : IntegralLattice V) (a : ℤ) (ha : a ≠ 0) :
    Isometry (L.carrierDilation a ha) (L.carrierDilation a ha) ≃* Isometry L L where
  toFun g :=
    { toIsometryEquiv :=
        { toLinearEquiv := g.toIsometryEquiv.toLinearEquiv
          map_app' := fun x y ↦ by simpa [carrierDilation_form] using g.map_app x y }
      map_carrier := le_antisymm
        (by rintro _ ⟨x, hx, rfl⟩; exact L.carrierDilation_isometry_mem_carrier a ha g x hx)
        (fun x hx ↦ ⟨g.symm x, L.carrierDilation_isometry_mem_carrier a ha g.symm x hx,
          g.apply_symm_apply x⟩) }
  invFun g :=
    { toIsometryEquiv :=
        { toLinearEquiv := g.toIsometryEquiv.toLinearEquiv
          map_app' := fun x y ↦ by rw [L.carrierDilation_form a ha]; exact g.map_app x y }
      map_carrier := le_antisymm
        (by
          rintro _ ⟨x, hx, rfl⟩
          obtain ⟨y, hy, rfl⟩ := (L.mem_carrierDilation_iff a ha x).mp hx
          exact (L.mem_carrierDilation_iff a ha _).mpr
            ⟨g y, (g.apply_mem_carrier_iff y).mpr hy, (map_smul g (a : ℚ) y).symm⟩)
        (fun x hx ↦ by
          obtain ⟨y, hy, rfl⟩ := (L.mem_carrierDilation_iff a ha x).mp hx
          refine ⟨(a : ℚ) • g.symm y, (L.mem_carrierDilation_iff a ha _).mpr
            ⟨g.symm y, (g.symm.apply_mem_carrier_iff y).mpr hy, rfl⟩, ?_⟩
          change g ((a : ℚ) • g.symm y) = (a : ℚ) • y
          rw [map_smul, g.apply_symm_apply]) }
  left_inv _ := Isometry.ext fun _ ↦ rfl
  right_inv _ := Isometry.ext fun _ ↦ rfl
  map_mul' f g := Isometry.ext fun x ↦ by
    rw [Isometry.mul_apply]
    exact Isometry.mul_apply f g x

/-- Evaluation of `carrierDilationIsometryEquiv` on the ambient vector space `V`. -/
@[simp]
theorem carrierDilationIsometryEquiv_apply (L : IntegralLattice V) (a : ℤ) (ha : a ≠ 0)
    (g : Isometry (L.carrierDilation a ha) (L.carrierDilation a ha)) (x : V) :
    L.carrierDilationIsometryEquiv a ha g x = g x :=
  (rfl)

/-- Evaluation of `(carrierDilationIsometryEquiv L a ha).symm` on the ambient vector space `V`. -/
@[simp]
theorem carrierDilationIsometryEquiv_symm_apply (L : IntegralLattice V) (a : ℤ) (ha : a ≠ 0)
    (g : Isometry L L) (x : V) :
    (L.carrierDilationIsometryEquiv a ha).symm g x = g x :=
  (rfl)

/-- Carrier dilation preserves evenness of an integral lattice. -/
theorem isEven_carrierDilation (L : IntegralLattice V) (a : ℤ) (ha : a ≠ 0) (hL : L.IsEven) :
    (L.carrierDilation a ha).IsEven := by
  rw [isEven_iff_forall_norm]
  intro x
  obtain ⟨y, rfl⟩ := (L.carrierDilationEquiv a ha).surjective x
  obtain ⟨k, hk⟩ := hL.exists_norm_eq_two_mul y
  refine ⟨a ^ 2 * k, ?_⟩
  rw [norm_apply, L.carrierDilation_form a ha, L.coe_carrierDilationEquiv_apply a ha y,
    LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, ← norm_apply, hk]
  push_cast; ring

/-- Carrier dilation leaves the signature unchanged. -/
theorem signature_carrierDilation (L : IntegralLattice V) (a : ℤ) (ha : a ≠ 0) :
    (L.carrierDilation a ha).signature = L.signature :=
  signature_eq_of_equivalent (L.carrierDilation_form a ha ▸ LinearMap.BilinForm.Equivalent.refl _)

/-- **Scalar refinement inclusion (`Õ(a L) ≤ Γ_L(a²)`).**
Under `carrierDilationIsometryEquiv`, `Õ(a L)` maps into `congruenceSubgroup L (a ^ 2)`. -/
theorem discriminantKernel_carrierDilation_le_congruenceSubgroup (L : IntegralLattice V)
    (a : ℤ) (ha : a ≠ 0) :
    (Isometry.discriminantKernel (L.carrierDilation a ha)).map
        (L.carrierDilationIsometryEquiv a ha).toMonoidHom ≤
      Isometry.congruenceSubgroup L (a ^ 2) := by
  have haq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  rintro _ ⟨g, hg, rfl⟩
  have hg' : g ∈ Isometry.discriminantKernel (L.carrierDilation a ha) := hg
  rw [Isometry.mem_discriminantKernel_iff] at hg'
  rw [Isometry.mem_congruenceSubgroup_iff]
  intro x
  have hdual : (a : ℚ)⁻¹ • (x : V) ∈ (L.carrierDilation a ha).dualCarrier := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro z hz
    obtain ⟨y, hy, rfl⟩ := (L.mem_carrierDilation_iff a ha z).mp hz
    rw [carrierDilation_form, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
      ← mul_assoc, inv_mul_cancel₀ haq, one_mul]
    exact L.form_mem_one x ⟨y, hy⟩
  obtain ⟨y, hy, hy_eq⟩ := (L.mem_carrierDilation_iff a ha _).mp (hg' _ hdual)
  refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
  have hmul : g x - x = ((a : ℚ) * (a : ℚ)) • y := by
    have h1 := congrArg ((a : ℚ) • ·) hy_eq.symm
    rw [smul_sub, ← map_smul g, ← mul_smul, ← mul_smul, mul_inv_cancel₀ haq, one_smul] at h1
    exact h1
  rw [Submodule.coe_sub, Isometry.coe_carrierEquiv_apply, MulEquiv.coe_toMonoidHom,
    carrierDilationIsometryEquiv_apply, hmul, AddSubgroupClass.coe_zsmul,
    ← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow, sq]

/-- **Scalar refinement into arbitrary congruence subgroups.**
For any nonzero integer `m` and any subgroup `Γ ≤ O(L)` containing `congruenceSubgroup L m`, there
exists `a > 0` such that the image of `Õ(a L)` in `O(L)` lies inside `Γ`. -/
theorem exists_carrierDilation_discriminantKernel_le (L : IntegralLattice V)
    {m : ℤ} (hm : m ≠ 0) {Γ : Subgroup (Isometry L L)}
    (hΓ : Isometry.congruenceSubgroup L m ≤ Γ) :
    ∃ (a : ℤ) (ha : 0 < a),
      (Isometry.discriminantKernel (L.carrierDilation a ha.ne')).map
          (L.carrierDilationIsometryEquiv a ha.ne').toMonoidHom ≤ Γ := by
  refine ⟨(m.natAbs : ℤ), Int.natCast_pos.mpr (Int.natAbs_pos.mpr hm), ?_⟩
  have hle : Isometry.congruenceSubgroup L ((m.natAbs : ℤ) ^ 2) ≤
      Isometry.congruenceSubgroup L m := by
    intro g hg
    rw [Isometry.mem_congruenceSubgroup_iff] at hg ⊢
    intro x
    obtain ⟨y, hy⟩ := hg x
    obtain ⟨c, hc⟩ : m ∣ ((m.natAbs : ℤ) ^ 2) :=
      dvd_trans Int.dvd_natAbs_self (dvd_pow_self _ two_ne_zero)
    exact ⟨c • y, by rw [hy, hc, mul_smul]⟩
  exact ((L.discriminantKernel_carrierDilation_le_congruenceSubgroup _ _).trans hle).trans hΓ

end CongruenceRefinement

/-! ## Nontrivial witnesses -/

section Witnesses

/-- **Positive witness**: the integral hyperbolic plane `U` splits `U_p^1` at every prime `p`. -/
theorem hyperbolicPlane_splitsLocalHyperbolic_one (p : ℕ) [Fact p.Prime] :
    hyperbolicPlane.SplitsLocalHyperbolic p 1 := by
  let b := hyperbolicPlaneBasis.baseChange ℤ_[p]
  have hgram (i j : Fin 2) :
      hyperbolicPlane.localIntegralForm p (b i) (b j) =
        (Matrix.of fun a c : Fin 2 ↦ if a = c then (0 : ℤ_[p]) else 1) i j := by
    have hij := congrFun (congrFun (hyperbolicPlane.toMatrix_localIntegralForm p
      hyperbolicPlaneBasis) i) j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.map_apply,
      gramMatrix_hyperbolicPlaneBasis] at hij
    fin_cases i <;> fin_cases j <;> simpa [b] using hij
  let ι : (Fin 1 × Fin 2 → ℤ_[p]) →ₗ[ℤ_[p]] hyperbolicPlane.LocalCarrier p :=
    { toFun := fun w ↦ w (0, 0) • b 0 + w (0, 1) • b 1
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add] }
  refine splitsLocalHyperbolic_of_linearMap ι fun u v ↦ ?_
  change hyperbolicPlane.localIntegralForm p (u (0, 0) • b 0 + u (0, 1) • b 1)
      (v (0, 0) • b 0 + v (0, 1) • b 1) = _
  simp only [hyperbolicPlaneLocalPow_apply, Fin.sum_univ_one, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hgram 0 0, hgram 0 1, hgram 1 0, hgram 1 1, Matrix.of_apply]
  norm_num; ring

/-- **Negative witness**: the rank-1 lattice `rankOne 2` does not split `U_p^1` at any prime `p`. -/
theorem not_rankOne_splitsLocalHyperbolic_one (p : ℕ) [Fact p.Prime] :
    ¬ (rankOne 2).SplitsLocalHyperbolic p 1 := by
  rintro ⟨H, _, _, _, ⟨iso⟩⟩
  have hH : Module.finrank ℤ_[p] H = 2 := by
    rw [iso.toLinearEquiv.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  have hle := Submodule.finrank_le H
  have hrk : Module.finrank ℤ_[p] ((rankOne 2).LocalCarrier p) = 1 := by
    rw [Module.finrank_baseChange, finrank_rankOne]
  omega

end Witnesses

end TauCeti.IntegralLattice
