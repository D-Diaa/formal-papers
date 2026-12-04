/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.RingTheory.Henselian.Basic
public import TauCeti.RingTheory.RootsOfUnity.Henselian

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Ring.ULift
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.RingTheory.DiscreteValuationRing.AdjoinRoot

/-!
# Unramified Cyclotomic Splitting DVRs, Klingen Symplectic Seeds, and Equivariant Galois Subcarriers

Establishes the unramified cyclotomic splitting discrete valuation ring over $\mathbb{Z}_\ell$,
finite-length local module finiteness and scalar-extension length bounds, the Henselian
$\ell$-adic Teichmüller character lift, the $4$-character Klingen symplectic Galois seed for finite
Galois number fields, and the equivariant involution-twisted Galois subcarrier construction for
finite abelian groups under standard Lean axioms.

## Main definitions

* `padicTeichmullerLift`: Henselian Teichmüller lift homomorphism
  $\omega_{\mathrm{Teich}} \colon \mathbb{Z}_\ell^\times \to \mathbb{Z}_\ell^\times$.
* `galRatToCMHom`: Galois restriction homomorphism
  $G_{\mathbb{Q}} \to \mathrm{Gal}(E / \mathbb{Q})$.
* `SymplecticKlingenSeed`, `symplecticKlingenDiagChar`: $4$-character Klingen symplectic Galois seed
  and its diagonal character tuple.
* `cmKlingenGaloisSeed`: Klingen symplectic Galois seed attached to a character
  $\psi \colon \mathrm{Gal}(E / \mathbb{Q}) \to R^\times$ at prime $\ell$ and weight parameter $m$.

## Main results

* `isAdicComplete_padicInt`, `exists_unramified_splitting_dvr`, `natCard_hom_and_exists_odd_char`:
  $(\ell)$-adic completeness of $\mathbb{Z}_\ell$, unramified cyclotomic splitting DVR construction,
  and exact finite abelian character cardinality with odd-character existence.
* `finite_of_local_length_lt_top`, `scalarExtension_injection_and_length_bound`: finiteness of
  finite-length modules over finite-residue local rings and tensor scalar-extension length bounds.
* `padicTeichmullerLift_pow_pred_eq_one`, `padicTeichmullerLift_sub_mem_span_p`,
  `primitiveRoot_pow_half_eq_neg_one`, `padicTeichmullerLift_pow_half_sq_eq_one`,
  `symplecticKlingenDiagChar_symplectic_mul`, `cmKlingenGaloisSeed_properties`: Teichmüller order
  and congruence properties, even-order primitive root half-power identity, and symplectic pairing
  identities.
* `abelianCm_two_le_finrank`, `exists_equivariant_subcarrier`: lower degree bound $[E : \mathbb{Q}]
  \ge 2$ for abelian CM fields and equivariant involution-twisted Galois subcarrier construction.

## References

* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter II (§§4–7).
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Springer, 1997, Chapters 4–5.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008,
  Chapter I (§6).
* J. Bellaïche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
  *Astérisque* **324**, Société Mathématique de France, 2009, Chapters 1 and 8.
-/

public section

noncomputable section

open IsLocalRing NumberField Polynomial
open scoped BigOperators IsMulCommutative NumberField TensorProduct

namespace PaperLib.NumberTheory.Automorphic.SymplecticGsp4.ShapiroGaloisSeed

/-! ### 1. Unramified Cyclotomic Splitting DVR over $\mathbb{Z}_\ell$ -/

section UnramifiedSplittingDvr

private theorem exists_monic_irreducible_dvd_cyclotomic_residue
    {ℓ d : ℕ} [Fact ℓ.Prime] (hd : 1 ≤ d) :
    ∃ g₀ : (ResidueField ℤ_[ℓ])[X],
      g₀.Monic ∧ Irreducible g₀ ∧ g₀ ∣ Polynomial.cyclotomic d (ResidueField ℤ_[ℓ]) ∧
      1 ≤ g₀.natDegree ∧ g₀.natDegree ≤ d := by
  let k := ResidueField ℤ_[ℓ]
  let P : k[X] := Polynomial.cyclotomic d k
  have hP_monic : P.Monic := Polynomial.cyclotomic.monic d k
  have hdeg_P : P.natDegree = d.totient := Polynomial.natDegree_cyclotomic d k
  have htot_pos : 0 < d.totient := Nat.totient_pos.mpr hd
  have hP_not_unit : ¬ IsUnit P :=
    Polynomial.not_isUnit_of_natDegree_pos P (hdeg_P.symm ▸ htot_pos)
  obtain ⟨f₀, hf₀_irr, hf₀_dvd⟩ :=
    WfDvdMonoid.exists_irreducible_factor hP_not_unit hP_monic.ne_zero
  have hlc_ne : f₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf₀_irr.ne_zero
  let g₀ : k[X] := f₀ * Polynomial.C f₀.leadingCoeff⁻¹
  have hg₀_monic : g₀.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      mul_inv_cancel₀ hlc_ne]
  have hu_C : IsUnit (Polynomial.C f₀.leadingCoeff⁻¹ : k[X]) :=
    (Ne.isUnit (inv_ne_zero hlc_ne)).map Polynomial.C
  have hg₀_irr : Irreducible g₀ := (irreducible_mul_isUnit hu_C).mpr hf₀_irr
  have hg₀_dvd : g₀ ∣ P := by
    rcases hf₀_dvd with ⟨q, hq⟩
    refine ⟨Polynomial.C f₀.leadingCoeff * q, ?_⟩
    calc P = f₀ * q := hq
      _ = (f₀ * Polynomial.C f₀.leadingCoeff⁻¹) * (Polynomial.C f₀.leadingCoeff * q) := by
          rw [mul_assoc, ← mul_assoc (Polynomial.C f₀.leadingCoeff⁻¹), ← Polynomial.C.map_mul,
            inv_mul_cancel₀ hlc_ne, Polynomial.C.map_one, one_mul]
  have hdeg_pos : 1 ≤ g₀.natDegree :=
    Nat.succ_le_of_lt hg₀_irr.natDegree_pos
  have hdeg_le_P : g₀.natDegree ≤ P.natDegree :=
    Polynomial.natDegree_le_of_dvd hg₀_dvd hP_monic.ne_zero
  have hdeg_le_d : g₀.natDegree ≤ d :=
    hdeg_le_P.trans (hdeg_P.trans_le (Nat.totient_le d))
  exact ⟨g₀, hg₀_monic, hg₀_irr, hg₀_dvd, hdeg_pos, hdeg_le_d⟩

private theorem exists_monic_lift_over_padicInt {ℓ : ℕ} [Fact ℓ.Prime]
    (g₀ : (ResidueField ℤ_[ℓ])[X]) (hg₀ : g₀.Monic) :
    ∃ g : ℤ_[ℓ][X], g.Monic ∧ g.natDegree = g₀.natDegree ∧
      g.map (IsLocalRing.residue ℤ_[ℓ]) = g₀ := by
  have hsurj : Function.Surjective (IsLocalRing.residue ℤ_[ℓ]) := Ideal.Quotient.mk_surjective
  have hmem : g₀ ∈ Polynomial.lifts (IsLocalRing.residue ℤ_[ℓ]) :=
    Polynomial.map_surjective (IsLocalRing.residue ℤ_[ℓ]) hsurj g₀
  obtain ⟨g, hg_map, hg_deg, hg_monic⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hmem hg₀
  exact ⟨g, hg_monic, hg_deg, hg_map⟩

/-- $(\ell)$-adic completeness of $\mathbb{Z}_\ell$ with respect to $(\ell)$. -/
theorem isAdicComplete_padicInt (ℓ : ℕ) [Fact ℓ.Prime] :
    IsAdicComplete (Ideal.span {(ℓ : ℤ_[ℓ])}) ℤ_[ℓ] where
  haus' x hx := by
    refine PadicInt.ext_of_toZModPow.mp fun n ↦ ?_
    rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← Ideal.span_singleton_pow]
    have htop := SModEq.zero.mp (hx n)
    rwa [smul_eq_mul, Ideal.mul_top] at htop
  prec' {f} hf := by
    let z : ℕ → ℤ := fun i ↦ (((f i).toZModPow i).val : ℤ)
    have hz_dvd : ∀ i : ℕ, (ℓ : ℤ) ^ i ∣ z (i + 1) - z i := by
      intro i
      have hsub := SModEq.sub_mem.mp (hf (Nat.le_succ i))
      rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero,
        ← PadicInt.cast_toZModPow i (i + 1) (Nat.le_succ i) (f (i + 1))] at hsub
      rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
      dsimp only [z]
      rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact hsub.trans (ZMod.cast_eq_val ((f (i + 1)).toZModPow (i + 1)))
    let L : ℤ_[ℓ] := PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub z ℓ hz_dvd)
    refine ⟨L, fun n ↦ ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
    have hLn := PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub z ℓ hz_dvd n
    rw [hLn]
    dsimp only [z]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem mem_maxIdeal_pow_adjoinRoot_iff {ℓ : ℕ} [Fact ℓ.Prime]
    {g : ℤ_[ℓ][X]} (hg : g.Monic) (hirr : Irreducible (g.map (IsLocalRing.residue ℤ_[ℓ])))
    [IsDomain (AdjoinRoot g)] [IsDiscreteValuationRing (AdjoinRoot g)]
    (n : ℕ) (x : AdjoinRoot g) :
    x ∈ (IsLocalRing.maximalIdeal (AdjoinRoot g)) ^ n ↔
      ∀ i : Fin (AdjoinRoot.powerBasis' hg).dim,
        (AdjoinRoot.powerBasis' hg).basis.repr x i ∈ Ideal.span {(ℓ : ℤ_[ℓ])} ^ n := by
  let pb := AdjoinRoot.powerBasis' hg
  have hmax_p : IsLocalRing.maximalIdeal ℤ_[ℓ] = Ideal.span {(ℓ : ℤ_[ℓ])} :=
    PadicInt.maximalIdeal_eq_span_p
  have hmax_S : IsLocalRing.maximalIdeal (AdjoinRoot g) = Ideal.span {(ℓ : AdjoinRoot g)} := by
    rw [AdjoinRoot.maximalIdeal_eq_map hirr, hmax_p, Ideal.map_span, Set.image_singleton,
      map_natCast]
  rw [hmax_S, Ideal.span_singleton_pow, Ideal.span_singleton_pow]
  constructor
  · intro hx i
    rw [Ideal.mem_span_singleton] at hx ⊢
    rcases hx with ⟨y, rfl⟩
    have hsmul : ((ℓ : AdjoinRoot g) ^ n) * y = ((ℓ : ℤ_[ℓ]) ^ n) • y := by
      rw [Algebra.smul_def, map_pow, map_natCast]
    rw [hsmul, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact ⟨pb.basis.repr y i, rfl⟩
  · intro hcoord
    rw [Ideal.mem_span_singleton]
    have hdiv : ∀ i : Fin pb.dim, ∃ c : ℤ_[ℓ], pb.basis.repr x i = (ℓ : ℤ_[ℓ]) ^ n * c :=
      fun i ↦ Ideal.mem_span_singleton.mp (hcoord i)
    choose c hc using hdiv
    refine ⟨∑ i : Fin pb.dim, c i • pb.basis i, ?_⟩
    conv_lhs => rw [← pb.basis.sum_repr x]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc i, mul_smul, Algebra.smul_def, map_pow, map_natCast]

private theorem isAdicComplete_adjoinRoot {ℓ : ℕ} [Fact ℓ.Prime]
    {g : ℤ_[ℓ][X]} (hg : g.Monic) (hirr : Irreducible (g.map (IsLocalRing.residue ℤ_[ℓ])))
    [IsDomain (AdjoinRoot g)] [IsDiscreteValuationRing (AdjoinRoot g)] :
    IsAdicComplete (IsLocalRing.maximalIdeal (AdjoinRoot g)) (AdjoinRoot g) where
  haus' x hx := by
    let pb := AdjoinRoot.powerBasis' hg
    have hadic_Z := isAdicComplete_padicInt ℓ
    apply pb.basis.repr.injective
    refine Finsupp.ext fun i ↦ ?_
    rw [map_zero, Finsupp.zero_apply]
    refine hadic_Z.haus' (pb.basis.repr x i) fun n ↦ ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    have htop := SModEq.zero.mp (hx n)
    rw [smul_eq_mul, Ideal.mul_top] at htop
    exact (mem_maxIdeal_pow_adjoinRoot_iff hg hirr n x).mp htop i
  prec' {f} hf := by
    let pb := AdjoinRoot.powerBasis' hg
    have hadic_Z := isAdicComplete_padicInt ℓ
    have hcoord : ∀ i : Fin pb.dim, ∃ Li : ℤ_[ℓ], ∀ n : ℕ,
        pb.basis.repr (f n) i ≡
          Li [SMOD (Ideal.span {(ℓ : ℤ_[ℓ])} ^ n) • (⊤ : Submodule ℤ_[ℓ] ℤ_[ℓ])] := by
      intro i
      refine hadic_Z.prec' (f := fun n ↦ pb.basis.repr (f n) i) fun {m n} hmn ↦ ?_
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Finsupp.sub_apply, ← map_sub]
      have hsub := SModEq.sub_mem.mp (hf hmn)
      rw [smul_eq_mul, Ideal.mul_top] at hsub
      exact (mem_maxIdeal_pow_adjoinRoot_iff hg hirr m (f m - f n)).mp hsub i
    choose L hL using hcoord
    refine ⟨∑ i : Fin pb.dim, L i • pb.basis i, fun n ↦ ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top,
      mem_maxIdeal_pow_adjoinRoot_iff hg hirr n]
    intro i
    rw [map_sub, map_sum, Finsupp.sub_apply, Finset.sum_apply']
    have hsum_L : (∑ j : Fin pb.dim, (pb.basis.repr (L j • pb.basis j)) i) = L i := by
      rw [Fintype.sum_eq_single i]
      · rw [LinearEquiv.map_smul, pb.basis.repr_self, Finsupp.smul_single, smul_eq_mul,
          mul_one, Finsupp.single_eq_same]
      · intro j hj
        rw [LinearEquiv.map_smul, pb.basis.repr_self, Finsupp.smul_single,
          Finsupp.single_eq_of_ne (Ne.symm hj)]
    rw [hsum_L]
    have hn := SModEq.sub_mem.mp (hL i n)
    rwa [smul_eq_mul, Ideal.mul_top] at hn

private theorem finite_residueField_adjoinRoot {ℓ : ℕ} [Fact ℓ.Prime]
    {g : ℤ_[ℓ][X]} (hg : g.Monic) (hirr : Irreducible (g.map (IsLocalRing.residue ℤ_[ℓ])))
    [IsDomain (AdjoinRoot g)] [IsDiscreteValuationRing (AdjoinRoot g)] :
    Finite (AdjoinRoot g ⧸ IsLocalRing.maximalIdeal (AdjoinRoot g)) := by
  let S₀ := AdjoinRoot g
  let pb := AdjoinRoot.powerBasis' hg
  let Qp := ResidueField ℤ_[ℓ]
  have _ : Finite Qp := Finite.of_equiv (ZMod ℓ) PadicInt.residueField.symm.toEquiv
  let φ₀ : ℤ_[ℓ] →+* (S₀ ⧸ IsLocalRing.maximalIdeal S₀) :=
    (Ideal.Quotient.mk (IsLocalRing.maximalIdeal S₀)).comp (algebraMap ℤ_[ℓ] S₀)
  have hφ₀_ker : ∀ r ∈ IsLocalRing.maximalIdeal ℤ_[ℓ], φ₀ r = 0 := by
    intro r hr
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal S₀) (algebraMap ℤ_[ℓ] S₀ r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, AdjoinRoot.maximalIdeal_eq_map hirr]
    exact Ideal.mem_map_of_mem _ hr
  let liftRes : Qp →+* (S₀ ⧸ IsLocalRing.maximalIdeal S₀) :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal ℤ_[ℓ]) φ₀ hφ₀_ker
  let surjMap : (Fin pb.dim → Qp) → (S₀ ⧸ IsLocalRing.maximalIdeal S₀) :=
    fun v ↦ ∑ i : Fin pb.dim,
      liftRes (v i) * Ideal.Quotient.mk (IsLocalRing.maximalIdeal S₀) (pb.basis i)
  have hsurj : Function.Surjective surjMap := by
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨fun i ↦ IsLocalRing.residue ℤ_[ℓ] (pb.basis.repr x i), ?_⟩
    conv_rhs => rw [← pb.basis.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlift_i : liftRes (IsLocalRing.residue ℤ_[ℓ] (pb.basis.repr x i)) =
        φ₀ (pb.basis.repr x i) :=
      Ideal.Quotient.lift_mk (IsLocalRing.maximalIdeal ℤ_[ℓ]) φ₀ hφ₀_ker
    rw [hlift_i, Algebra.smul_def, map_mul]
    rfl
  exact Finite.of_surjective surjMap hsurj

private theorem exists_primitiveRoot_adjoinRoot {ℓ d : ℕ} [Fact ℓ.Prime]
    (hd : 2 ≤ d) (hcop : Nat.Coprime ℓ d) :
    ∃ (g : ℤ_[ℓ][X]) (hg : g.Monic)
      (hirr : Irreducible (g.map (IsLocalRing.residue ℤ_[ℓ]))),
      1 ≤ g.natDegree ∧ g.natDegree ≤ d ∧
      (let _ : IsDomain (AdjoinRoot g) := hg.isDomain_adjoinRoot hirr
       let _ : IsDiscreteValuationRing (AdjoinRoot g) := hg.isDiscreteValuationRing_adjoinRoot hirr
       ∃ ζ₀ : (AdjoinRoot g)ˣ, IsPrimitiveRoot (ζ₀ : AdjoinRoot g) d) := by
  obtain ⟨g₀, hg₀_monic, hg₀_irr, hg₀_dvd, hdeg_pos, hdeg_le⟩ :=
    exists_monic_irreducible_dvd_cyclotomic_residue (ℓ := ℓ) (by omega : 1 ≤ d)
  obtain ⟨g, hg_monic, hg_deg, hg_map⟩ := exists_monic_lift_over_padicInt g₀ hg₀_monic
  have hirr : Irreducible (g.map (IsLocalRing.residue ℤ_[ℓ])) := hg_map.symm ▸ hg₀_irr
  refine ⟨g, hg_monic, hirr, hg_deg.symm ▸ hdeg_pos, hg_deg.symm ▸ hdeg_le, ?_⟩
  let S₀ := AdjoinRoot g
  let _ : IsDomain S₀ := hg_monic.isDomain_adjoinRoot hirr
  let _ : IsDiscreteValuationRing S₀ := hg_monic.isDiscreteValuationRing_adjoinRoot hirr
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal S₀) S₀ :=
    isAdicComplete_adjoinRoot hg_monic hirr
  have _ : HenselianLocalRing S₀ := TauCeti.IsAdicComplete.henselianLocalRing S₀
  have hd_unit_Z : IsUnit (d : ℤ_[ℓ]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hcop)
  have hd_unit_S : IsUnit (d : S₀) := by
    rw [← map_natCast (algebraMap ℤ_[ℓ] S₀)]
    exact hd_unit_Z.map (algebraMap ℤ_[ℓ] S₀)
  let φ₀ : ℤ_[ℓ] →+* ResidueField S₀ := (IsLocalRing.residue S₀).comp (algebraMap ℤ_[ℓ] S₀)
  have hφ₀_ker : ∀ r ∈ IsLocalRing.maximalIdeal ℤ_[ℓ], φ₀ r = 0 := by
    intro r hr
    change IsLocalRing.residue S₀ (algebraMap ℤ_[ℓ] S₀ r) = 0
    rw [IsLocalRing.residue_eq_zero_iff, AdjoinRoot.maximalIdeal_eq_map hirr]
    exact Ideal.mem_map_of_mem _ hr
  let ι_res : ResidueField ℤ_[ℓ] →+* ResidueField S₀ :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal ℤ_[ℓ]) φ₀ hφ₀_ker
  have hcomp_res : ι_res.comp (IsLocalRing.residue ℤ_[ℓ]) = φ₀ :=
    RingHom.ext fun _ ↦ Ideal.Quotient.lift_mk (IsLocalRing.maximalIdeal ℤ_[ℓ]) φ₀ hφ₀_ker
  let αbar : ResidueField S₀ := IsLocalRing.residue S₀ (AdjoinRoot.root g)
  have hroot_g₀ : Polynomial.eval₂ ι_res αbar g₀ = 0 := by
    rw [← hg_map, Polynomial.eval₂_map, hcomp_res]
    change Polynomial.eval₂ ((IsLocalRing.residue S₀).comp (algebraMap ℤ_[ℓ] S₀))
      (IsLocalRing.residue S₀ (AdjoinRoot.root g)) g = 0
    rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self,
      map_zero]
  have hdvd_cyc : Polynomial.map ι_res g₀ ∣ Polynomial.cyclotomic d (ResidueField S₀) := by
    rw [← Polynomial.map_cyclotomic d ι_res]
    exact Polynomial.map_dvd ι_res hg₀_dvd
  have hroot_cyc : Polynomial.IsRoot (Polynomial.cyclotomic d (ResidueField S₀)) αbar := by
    rcases hdvd_cyc with ⟨q, hq⟩
    rw [Polynomial.IsRoot.def, hq, Polynomial.eval_mul, Polynomial.eval_map, hroot_g₀, zero_mul]
  have hd_unit_res : IsUnit (d : ResidueField S₀) := by
    rw [← map_natCast (IsLocalRing.residue S₀)]
    exact hd_unit_S.map (IsLocalRing.residue S₀)
  have _ : NeZero (d : ResidueField S₀) := ⟨hd_unit_res.ne_zero⟩
  have _ : NeZero d := ⟨by omega⟩
  have hprim_bar : IsPrimitiveRoot αbar d := Polynomial.isRoot_cyclotomic_iff.mp hroot_cyc
  let u_bar : (ResidueField S₀)ˣ := hprim_bar.isUnit (by omega) |>.unit
  have hu_bar_mem : u_bar ∈ rootsOfUnity d (ResidueField S₀) := by
    rw [mem_rootsOfUnity]
    ext
    exact hprim_bar.pow_eq_one
  let ζ_sub : rootsOfUnity d S₀ :=
    (TauCeti.rootsOfUnityEquivResidueField hd_unit_S).symm ⟨u_bar, hu_bar_mem⟩
  let ζ₀ : S₀ˣ := ζ_sub.1
  refine ⟨ζ₀, ?_⟩
  rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf]
  have hord_eq : orderOf ζ_sub = orderOf (⟨u_bar, hu_bar_mem⟩ : rootsOfUnity d (ResidueField S₀)) :=
    MulEquiv.orderOf_eq (TauCeti.rootsOfUnityEquivResidueField hd_unit_S).symm ⟨u_bar, hu_bar_mem⟩
  have hord_sub : orderOf ζ₀ = orderOf ζ_sub :=
    Subgroup.orderOf_coe ζ_sub
  have hord_bar : orderOf (⟨u_bar, hu_bar_mem⟩ : rootsOfUnity d (ResidueField S₀)) = d := by
    rw [← Subgroup.orderOf_coe]
    have hprim_u : IsPrimitiveRoot u_bar d := hprim_bar.isUnit_unit (by omega)
    exact hprim_u.eq_orderOf.symm
  exact hord_sub.trans (hord_eq.trans hord_bar)

private def zmodPowMonoidHom {M : Type*} [CommMonoid M] {m : ℕ} [NeZero m]
    (u : M) (hu : u ^ m = 1) : Multiplicative (ZMod m) →* M where
  toFun x := u ^ (Multiplicative.toAdd x).val
  map_one' := by
    change u ^ (0 : ZMod m).val = 1
    rw [ZMod.val_zero, pow_zero]
  map_mul' x y := by
    let a : ZMod m := Multiplicative.toAdd x
    let b : ZMod m := Multiplicative.toAdd y
    change u ^ (a + b).val = u ^ a.val * u ^ b.val
    rw [ZMod.val_add]
    have hdiv := Nat.div_add_mod (a.val + b.val) m
    calc u ^ ((a.val + b.val) % m)
        = (u ^ m) ^ ((a.val + b.val) / m) * u ^ ((a.val + b.val) % m) := by
          rw [hu, one_pow, one_mul]
      _ = u ^ (m * ((a.val + b.val) / m) + (a.val + b.val) % m) := by
          rw [← pow_mul, ← pow_add]
      _ = u ^ (a.val + b.val) := by rw [hdiv]
      _ = u ^ a.val * u ^ b.val := pow_add u a.val b.val

private theorem natCard_zmod_hom_eq {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} (hm : 1 < m) {ζ : Rˣ} (hζ : IsPrimitiveRoot (ζ : R) m) :
    Nat.card (Multiplicative (ZMod m) →* Rˣ) = m := by
  have _ : NeZero m := ⟨by omega⟩
  have hζu : IsPrimitiveRoot ζ m := IsPrimitiveRoot.coe_units_iff.mp hζ
  let e : (Multiplicative (ZMod m) →* Rˣ) ≃ rootsOfUnity m R :=
    { toFun := fun f ↦ ⟨f (Multiplicative.ofAdd 1), by
        rw [mem_rootsOfUnity, ← map_pow]
        have h1m : (Multiplicative.ofAdd (1 : ZMod m)) ^ m = 1 := by
          rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]
        rw [h1m, map_one]⟩
      invFun := fun u ↦ zmodPowMonoidHom u.1 ((mem_rootsOfUnity m u.1).mp u.2)
      left_inv := fun f ↦ MonoidHom.ext fun x ↦ by
        let a : ZMod m := Multiplicative.toAdd x
        change f (Multiplicative.ofAdd 1) ^ a.val = f (Multiplicative.ofAdd a)
        rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
      right_inv := fun u ↦ Subtype.ext <| by
        change u.1 ^ (1 : ZMod m).val = u.1
        have hval1 : (1 : ZMod m).val = 1 := ZMod.val_one'' (by omega)
        rw [hval1, pow_one] }
  have hcard_le : Nat.card (rootsOfUnity m R) ≤ m := card_rootsOfUnity R m
  let injFin : Fin m → rootsOfUnity m R := fun j ↦
    ⟨ζ ^ (j : ℕ), by
      rw [mem_rootsOfUnity, ← pow_mul, mul_comm, pow_mul, hζu.pow_eq_one, one_pow]⟩
  have hinj : Function.Injective injFin := by
    intro i j hij
    have hpow : ζ ^ (i : ℕ) = ζ ^ (j : ℕ) := congrArg Subtype.val hij
    exact Fin.ext (hζu.pow_inj i.2 j.2 hpow)
  have hcard_ge : m ≤ Nat.card (rootsOfUnity m R) := by
    calc m = Nat.card (Fin m) := (Nat.card_fin m).symm
      _ ≤ Nat.card (rootsOfUnity m R) := Nat.card_le_card_of_injective injFin hinj
  rw [Nat.card_congr e]
  exact le_antisymm hcard_le hcard_ge

private def piMonoidHomEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Type*) [∀ i, CommGroup (A i)] (M : Type*) [CommGroup M] :
    (((i : ι) → A i) →* M) ≃ ((i : ι) → (A i →* M)) where
  toFun Φ i := Φ.comp
    { toFun := Pi.mulSingle i
      map_one' := Pi.mulSingle_one i
      map_mul' := fun a b ↦ Pi.mulSingle_mul i a b }
  invFun φ :=
    { toFun := fun x ↦ ∏ i : ι, φ i (x i)
      map_one' := Finset.prod_eq_one fun i _ ↦ (φ i).map_one
      map_mul' := fun x y ↦ by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ (φ i).map_mul (x i) (y i) }
  left_inv Φ := MonoidHom.ext fun x ↦ by
    change (∏ i : ι, Φ (Pi.mulSingle i (x i))) = Φ x
    rw [← map_prod]
    refine congrArg Φ (funext fun j ↦ ?_)
    rw [Finset.prod_apply, Fintype.prod_eq_single j]
    · exact Pi.mulSingle_eq_same j (x j)
    · intro i hij
      exact Pi.mulSingle_eq_of_ne hij.symm (x i)
  right_inv φ := funext fun i ↦ MonoidHom.ext fun a ↦ by
    change (∏ j : ι, φ j (Pi.mulSingle i a j)) = φ i a
    rw [Fintype.prod_eq_single i]
    · rw [Pi.mulSingle_eq_same]
    · intro j hj
      rw [Pi.mulSingle_eq_of_ne hj, (φ j).map_one]

/-- Over an integral domain `R` containing a primitive `|G|`-th root of unity, a finite abelian
group `G` with a nontrivial involution `c ^ 2 = 1` (`c ≠ 1`) has character group `G →* Rˣ` of
cardinality `|G|` and admits an odd character `ψ : G →* Rˣ` satisfying `ψ c = -1`. -/
theorem natCard_hom_and_exists_odd_char
    {G R : Type*} [CommGroup G] [Fintype G] [CommRing R] [IsDomain R]
    {ζ : Rˣ} (hζ : IsPrimitiveRoot (ζ : R) (Fintype.card G))
    (c : G) (hc_sq : c ^ 2 = 1) (hc_ne : c ≠ 1) :
    Nat.card (G →* Rˣ) = Fintype.card G ∧
      ∃ ψ : G →* Rˣ, ψ c = -1 := by
  let d := Fintype.card G
  have hd_pos : 0 < d := Fintype.card_pos
  obtain ⟨ι, instFin, n, hn_gt1, ⟨eG⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  let _ : DecidableEq ι := Classical.decEq ι
  have _ : ∀ i : ι, NeZero (n i) :=
    fun i ↦ ⟨Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one (hn_gt1 i))⟩
  have hd_eq_prod : d = ∏ i : ι, n i := by
    calc d = Fintype.card ((i : ι) → Multiplicative (ZMod (n i))) := Fintype.card_congr eG.toEquiv
      _ = ∏ i : ι, Fintype.card (Multiplicative (ZMod (n i))) := Fintype.card_pi
      _ = ∏ i : ι, n i := Finset.prod_congr rfl fun i _ ↦ by
          rw [Fintype.card_multiplicative, ZMod.card]
  have hdvd_d : ∀ i : ι, n i ∣ d := by
    intro i
    let gi : G := eG.symm (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (n i))))
    have hpow1 : gi ^ d = 1 := pow_card_eq_one
    have hmap : eG (gi ^ d) = 1 := by rw [hpow1, map_one]
    rw [map_pow, eG.apply_symm_apply] at hmap
    have heval := congrFun hmap i
    rw [Pi.pow_apply, Pi.mulSingle_eq_same, ← ofAdd_nsmul, nsmul_one, Pi.one_apply] at heval
    have hz : ((d : ℕ) : ZMod (n i)) = 0 := Multiplicative.ofAdd.injective heval
    exact (ZMod.natCast_eq_zero_iff d (n i)).mp hz
  have hprim_i : ∀ i : ι, IsPrimitiveRoot ((ζ ^ (d / n i) : Rˣ) : R) (n i) := by
    intro i
    have hni_pos : 0 < n i := Nat.lt_trans Nat.zero_lt_one (hn_gt1 i)
    rcases hdvd_d i with ⟨q, hq⟩
    have hdiv_eq : d / n i = q := Nat.mul_div_cancel_left q hni_pos ▸ hq ▸ rfl
    rw [Units.val_pow_eq_pow_val, hdiv_eq]
    exact hζ.pow hd_pos (hq.trans (mul_comm (n i) q))
  let pe := piMonoidHomEquiv (fun i ↦ Multiplicative (ZMod (n i))) Rˣ
  let eHom : (G →* Rˣ) ≃ ((i : ι) → (Multiplicative (ZMod (n i)) →* Rˣ)) :=
    { toFun := fun Φ ↦ pe (Φ.comp eG.symm.toMonoidHom)
      invFun := fun φ ↦ (pe.symm φ).comp eG.toMonoidHom
      left_inv := fun Φ ↦ MonoidHom.ext fun g ↦ by
        change (pe.symm (pe (Φ.comp eG.symm.toMonoidHom))) (eG g) = Φ g
        rw [pe.symm_apply_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          eG.symm_apply_apply]
      right_inv := fun φ ↦ by
        have hcomp : ((pe.symm φ).comp eG.toMonoidHom).comp eG.symm.toMonoidHom = pe.symm φ :=
          MonoidHom.ext fun x ↦ congrArg (pe.symm φ) (eG.apply_symm_apply x)
        change pe (((pe.symm φ).comp eG.toMonoidHom).comp eG.symm.toMonoidHom) = φ
        rw [hcomp, pe.apply_symm_apply] }
  have hcard_hom : Nat.card (G →* Rˣ) = d := by
    rw [Nat.card_congr eHom, Nat.card_pi, hd_eq_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact natCard_zmod_hom_eq (hn_gt1 i) (hprim_i i)
  have hec_ne : eG c ≠ 1 := fun h ↦ hc_ne (eG.injective (h.trans eG.map_one.symm))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, eG c i₀ ≠ 1 := Function.ne_iff.mp hec_ne
  let ζi : Rˣ := ζ ^ (d / n i₀)
  have hζi : IsPrimitiveRoot (ζi : R) (n i₀) := hprim_i i₀
  have hζi_pow : ζi ^ n i₀ = 1 := Units.ext hζi.pow_eq_one
  let φ₀ : Multiplicative (ZMod (n i₀)) →* Rˣ := zmodPowMonoidHom ζi hζi_pow
  let ψ_odd : G →* Rˣ := (φ₀.comp (Pi.evalMonoidHom _ i₀)).comp eG.toMonoidHom
  refine ⟨hcard_hom, ψ_odd, ?_⟩
  let x₀ : ZMod (n i₀) := Multiplicative.toAdd (eG c i₀)
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hi₀ (Multiplicative.toAdd.injective h0)
  have hx₀_pos : 0 < x₀.val :=
    Nat.pos_of_ne_zero fun h0 ↦ hx₀_ne ((ZMod.val_eq_zero x₀).mp h0)
  have hx₀_lt : x₀.val < n i₀ := x₀.val_lt
  have hψ_sq : (ψ_odd c : R) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hc_sq, map_one, Units.val_one]
  have hψ_ne_one : (ψ_odd c : R) ≠ 1 := by
    change ((ζi ^ x₀.val : Rˣ) : R) ≠ 1
    rw [Units.val_pow_eq_pow_val]
    exact hζi.pow_ne_one_of_pos_of_lt hx₀_pos.ne' hx₀_lt
  rcases sq_eq_one_iff.mp hψ_sq with h1 | hm1
  · exact False.elim (hψ_ne_one h1)
  · exact Units.ext hm1

private theorem isDomain_ulift.{u} (R : Type) [CommRing R] [IsDomain R] :
    IsDomain (ULift.{u} R) :=
  Function.Injective.isDomain (ULift.ringEquiv (R := R)).toRingHom ULift.down_injective

private theorem isDiscreteValuationRing_ulift.{u} (R : Type) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsDomain (ULift.{u} R)] :
    IsDiscreteValuationRing (ULift.{u} R) := by
  let e : R ≃+* ULift.{u} R := (ULift.ringEquiv (R := R)).symm
  have _ : IsPrincipalIdealRing (ULift.{u} R) :=
    IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  have _ : IsLocalRing (ULift.{u} R) :=
    IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ by
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (e.symm a) with hu | hu1
      · left
        have heq : e (e.symm a) = a := e.apply_symm_apply a
        exact heq ▸ hu.map e.toRingHom
      · right
        have heq : e (1 - e.symm a) = 1 - a := by
          rw [map_sub, map_one, e.apply_symm_apply]
        exact heq ▸ hu1.map e.toRingHom
  refine { not_a_field' := ?_ }
  intro hbot
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have he_mem : e ϖ ∈ IsLocalRing.maximalIdeal (ULift.{u} R) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hu_R : IsUnit (e.symm (e ϖ)) := hu.map e.symm.toRingHom
    rw [e.symm_apply_apply] at hu_R
    exact hϖ.not_isUnit hu_R
  rw [hbot, Ideal.mem_bot] at he_mem
  exact hϖ.ne_zero (e.injective (he_mem.trans e.map_zero.symm))

private theorem finite_residueField_ulift.{u} (R : Type) [CommRing R] [IsLocalRing R]
    [Finite (R ⧸ IsLocalRing.maximalIdeal R)] [IsLocalRing (ULift.{u} R)] :
    Finite (ULift.{u} R ⧸ IsLocalRing.maximalIdeal (ULift.{u} R)) := by
  let e : R ≃+* ULift.{u} R := (ULift.ringEquiv (R := R)).symm
  let φ : R →+* (ULift.{u} R ⧸ IsLocalRing.maximalIdeal (ULift.{u} R)) :=
    (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ULift.{u} R))).comp e.toRingHom
  have hker : ∀ r ∈ IsLocalRing.maximalIdeal R, φ r = 0 := by
    intro r hr
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ULift.{u} R)) (e r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hr
    intro hu
    have hu_R : IsUnit (e.symm (e r)) := hu.map e.symm.toRingHom
    rw [e.symm_apply_apply] at hu_R
    exact hr hu_R
  let ψ : (R ⧸ IsLocalRing.maximalIdeal R) →+*
      (ULift.{u} R ⧸ IsLocalRing.maximalIdeal (ULift.{u} R)) :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal R) φ hker
  have hsurj : Function.Surjective ψ := by
    intro q
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (e.symm y), ?_⟩
    change φ (e.symm y) = Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ULift.{u} R)) y
    change Ideal.Quotient.mk _ (e (e.symm y)) = _
    rw [e.apply_symm_apply]
  exact Finite.of_surjective ψ hsurj

/-- For every integer $d \ge 2$ coprime to $\ell$, there exists an unramified discrete valuation
ring $\mathcal{O}$ in `Type u`, finite and free over $\mathbb{Z}_\ell$ with
$\ell \mathcal{O} = \mathfrak{m}_{\mathcal{O}}$,
$1 \le \mathrm{finrank}_{\mathbb{Z}_\ell}(\mathcal{O}) \le d$, and finite residue field, admitting a
primitive $d$-th root of unity in $\mathcal{O}^\times$. -/
theorem exists_unramified_splitting_dvr.{u} {ℓ d : ℕ} [Fact ℓ.Prime]
    (hd : 2 ≤ d) (hcop : Nat.Coprime ℓ d) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (_ : Algebra ℤ_[ℓ] R) (_ : Module.Finite ℤ_[ℓ] R) (_ : Module.Free ℤ_[ℓ] R),
      Finite (R ⧸ IsLocalRing.maximalIdeal R) ∧
      Ideal.span {(ℓ : R)} = IsLocalRing.maximalIdeal R ∧
      (1 ≤ Module.finrank ℤ_[ℓ] R ∧ Module.finrank ℤ_[ℓ] R ≤ d) ∧
      ∃ ζ : Rˣ, IsPrimitiveRoot (ζ : R) d := by
  obtain ⟨g, hg_monic, hirr, hdeg_lo, hdeg_hi, hprim⟩ :=
    exists_primitiveRoot_adjoinRoot (ℓ := ℓ) hd hcop
  let S₀ := AdjoinRoot g
  let _ : IsDomain S₀ := hg_monic.isDomain_adjoinRoot hirr
  let _ : IsDiscreteValuationRing S₀ := hg_monic.isDiscreteValuationRing_adjoinRoot hirr
  obtain ⟨ζ₀, hζ₀⟩ := hprim
  let pb := AdjoinRoot.powerBasis' hg_monic
  have _ : Module.Finite ℤ_[ℓ] S₀ := pb.finite
  have _ : Module.Free ℤ_[ℓ] S₀ := Module.Free.of_basis pb.basis
  have _ : Finite (S₀ ⧸ IsLocalRing.maximalIdeal S₀) :=
    finite_residueField_adjoinRoot hg_monic hirr
  have hmax_S : IsLocalRing.maximalIdeal S₀ = Ideal.span {(ℓ : S₀)} := by
    rw [AdjoinRoot.maximalIdeal_eq_map hirr, PadicInt.maximalIdeal_eq_span_p,
      Ideal.map_span, Set.image_singleton, map_natCast]
  let R := ULift.{u} S₀
  let _ : IsDomain R := isDomain_ulift.{u} S₀
  let _ : IsDiscreteValuationRing R := isDiscreteValuationRing_ulift.{u} S₀
  let eMod : R ≃ₗ[ℤ_[ℓ]] S₀ := ULift.moduleEquiv (R := ℤ_[ℓ]) (M := S₀)
  let _ : Module.Finite ℤ_[ℓ] R := Module.Finite.equiv eMod.symm
  let _ : Module.Free ℤ_[ℓ] R := Module.Free.of_equiv eMod.symm
  have hfin_res : Finite (R ⧸ IsLocalRing.maximalIdeal R) := finite_residueField_ulift.{u} S₀
  have hrank_eq : Module.finrank ℤ_[ℓ] R = g.natDegree := by
    rw [eMod.finrank_eq, Module.finrank_eq_card_basis pb.basis, Fintype.card_fin,
      AdjoinRoot.powerBasis'_dim hg_monic]
  let eRing : S₀ ≃+* R := (ULift.ringEquiv (R := S₀)).symm
  have hunram : Ideal.span {(ℓ : R)} = IsLocalRing.maximalIdeal R := by
    ext x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    have hx_unit : IsUnit x ↔ IsUnit (eRing.symm x) :=
      ⟨fun hu ↦ hu.map eRing.symm.toRingHom,
       fun hu ↦ eRing.apply_symm_apply x ▸ hu.map eRing.toRingHom⟩
    rw [hx_unit, ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, hmax_S,
      Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨eRing.symm y, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨eRing z, ?_⟩⟩
    · rw [← map_natCast eRing.symm, ← map_mul, ← hy]
    · have heq := congrArg eRing hz
      rwa [eRing.apply_symm_apply, map_mul, map_natCast] at heq
  let ζ : Rˣ := Units.map eRing.toMonoidHom ζ₀
  have hζ : IsPrimitiveRoot (ζ : R) d := hζ₀.map_of_injective eRing.injective
  exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hfin_res, hunram, ⟨hrank_eq ▸ hdeg_lo, hrank_eq ▸ hdeg_hi⟩, ⟨ζ, hζ⟩⟩

end UnramifiedSplittingDvr

/-! ### 2. Finite-Length Local Modules and Scalar Extension -/

section FiniteLengthAndScalarExtension

private theorem finite_of_finite_submodule_and_quotient {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (N : Submodule R M) [Finite N] [Finite (M ⧸ N)] :
    Finite M := by
  let s : (M ⧸ N) → M := Function.surjInv (Submodule.mkQ_surjective N)
  have hs : ∀ q : M ⧸ N, Submodule.mkQ N (s q) = q :=
    Function.surjInv_eq (Submodule.mkQ_surjective N)
  let φ : M → (M ⧸ N) × N := fun x ↦
    (Submodule.mkQ N x,
      ⟨x - s (Submodule.mkQ N x), by
        have hker : Submodule.mkQ N (x - s (Submodule.mkQ N x)) = 0 := by
          rw [map_sub, hs (Submodule.mkQ N x), sub_self]
        have hmem : x - s (Submodule.mkQ N x) ∈ LinearMap.ker (Submodule.mkQ N) :=
          LinearMap.mem_ker.mpr hker
        rwa [Submodule.ker_mkQ] at hmem⟩)
  have hinj : Function.Injective φ := by
    intro x y hxy
    have hq : Submodule.mkQ N x = Submodule.mkQ N y := congrArg Prod.fst hxy
    have hsub : x - s (Submodule.mkQ N x) = y - s (Submodule.mkQ N y) :=
      congrArg (fun p : (M ⧸ N) × N ↦ (p.2 : M)) hxy
    rw [hq] at hsub
    exact sub_left_inj.mp hsub
  exact Finite.of_injective φ hinj

private theorem finite_of_isFiniteLength_local {R M : Type*} [CommRing R] [IsLocalRing R]
    [Finite (R ⧸ IsLocalRing.maximalIdeal R)] [AddCommGroup M] [Module R M]
    (hfl : IsFiniteLength R M) :
    Finite M := by
  induction hfl with
  | of_subsingleton => exact inferInstance
  | @of_simple_quotient M₀ _ _ N hsimp _ ih =>
    let _ : Finite N := ih
    obtain ⟨I, hI_max, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimp
    have hI_eq : I = IsLocalRing.maximalIdeal R := IsLocalRing.eq_maximalIdeal hI_max
    subst hI_eq
    let _ : Finite (M₀ ⧸ N) := Finite.of_equiv (R ⧸ IsLocalRing.maximalIdeal R) e.symm.toEquiv
    exact finite_of_finite_submodule_and_quotient N

/-- Every finite-length module over a commutative local ring with finite residue field is a finite
type. -/
theorem finite_of_local_length_lt_top {R M : Type*} [CommRing R]
    [IsLocalRing R] [Finite (R ⧸ IsLocalRing.maximalIdeal R)] [AddCommGroup M] [Module R M]
    (hlen : Module.length R M < ⊤) :
    Finite M :=
  finite_of_isFiniteLength_local (Module.length_ne_top_iff.mp (ne_of_lt hlen))

private def tensorPiEquiv.{u} {ℓ : ℕ} [Fact ℓ.Prime] (R P : Type u)
    [CommRing R] [Algebra ℤ_[ℓ] R] [Module.Finite ℤ_[ℓ] R] [Module.Free ℤ_[ℓ] R]
    [AddCommGroup P] [Module ℤ_[ℓ] P] :
    (Module.Free.ChooseBasisIndex ℤ_[ℓ] R → P) ≃ₗ[ℤ_[ℓ]] TensorProduct ℤ_[ℓ] R P := by
  let ι_B := Module.Free.ChooseBasisIndex ℤ_[ℓ] R
  let b : Module.Basis ι_B ℤ_[ℓ] R := Module.Free.chooseBasis ℤ_[ℓ] R
  let bil : R →ₗ[ℤ_[ℓ]] (P →ₗ[ℤ_[ℓ]] (ι_B → P)) :=
    { toFun := fun r ↦
        { toFun := fun p i ↦ (b.repr r i) • p
          map_add' := fun p₁ p₂ ↦ funext fun i ↦ smul_add (b.repr r i) p₁ p₂
          map_smul' := fun z p ↦ funext fun i ↦ smul_comm (b.repr r i) z p }
      map_add' := fun r₁ r₂ ↦ LinearMap.ext fun p ↦ funext fun i ↦ by
        change (b.repr (r₁ + r₂) i) • p = (b.repr r₁ i) • p + (b.repr r₂ i) • p
        rw [map_add, Finsupp.add_apply, add_smul]
      map_smul' := fun z r ↦ LinearMap.ext fun p ↦ funext fun i ↦ by
        change (b.repr (z • r) i) • p = z • ((b.repr r i) • p)
        rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul] }
  let bwdHom : TensorProduct ℤ_[ℓ] R P →ₗ[ℤ_[ℓ]] (ι_B → P) := TensorProduct.lift bil
  let fwdHom : (ι_B → P) →ₗ[ℤ_[ℓ]] TensorProduct ℤ_[ℓ] R P :=
    { toFun := fun v ↦ ∑ i : ι_B, (b i) ⊗ₜ[ℤ_[ℓ]] (v i)
      map_add' := fun v₁ v₂ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ TensorProduct.tmul_add (b i) (v₁ i) (v₂ i)
      map_smul' := fun z v ↦ by
        change (∑ i : ι_B, (b i) ⊗ₜ[ℤ_[ℓ]] (z • v i)) =
          z • ∑ i : ι_B, (b i) ⊗ₜ[ℤ_[ℓ]] (v i)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul'] }
  refine LinearEquiv.ofLinearMap fwdHom bwdHom ?_ ?_
  · refine LinearMap.ext fun t ↦ ?_
    induction t using TensorProduct.inductionOn with
    | tmul r p =>
      rw [LinearMap.comp_apply, TensorProduct.lift.tmul]
      change (∑ i : ι_B, (b i) ⊗ₜ[ℤ_[ℓ]] ((b.repr r i) • p)) = LinearMap.id (r ⊗ₜ[ℤ_[ℓ]] p)
      have hsum :
          (∑ i : ι_B, (b i) ⊗ₜ[ℤ_[ℓ]] ((b.repr r i) • p)) =
            (∑ i : ι_B, (b.repr r i) • b i) ⊗ₜ[ℤ_[ℓ]] p := by
        rw [TensorProduct.sum_tmul]
        exact Finset.sum_congr rfl fun i _ ↦ (TensorProduct.smul_tmul (b.repr r i) (b i) p).symm
      rw [hsum, b.sum_repr]
      rfl
    | add x y hx hy =>
      rw [map_add, hx, hy, map_add]
  · refine LinearMap.ext fun v ↦ ?_
    ext j
    change (bwdHom (∑ i : ι_B, (b i) ⊗ₜ[ℤ_[ℓ]] (v i))) j = v j
    rw [map_sum, Finset.sum_apply, Fintype.sum_eq_single j]
    · rw [TensorProduct.lift.tmul]
      change (b.repr (b j) j) • v j = v j
      rw [b.repr_self, Finsupp.single_eq_same, one_smul]
    · intro i hij
      rw [TensorProduct.lift.tmul]
      change (b.repr (b i) j) • v i = 0
      rw [b.repr_self, Finsupp.single_eq_of_ne (Ne.symm hij), zero_smul]

/-- For any commutative `ℤ_[ℓ]`-algebra `R` finite and free of positive `ℤ_[ℓ]`-rank and any
`ℤ_[ℓ]`-module `P`, scalar extension `R ⊗_{ℤ_[ℓ]} P` admits an injective `ℤ_[ℓ]`-linear map from
`P` and satisfies `Module.length R (R ⊗_{ℤ_[ℓ]} P) ≤ finrank ℤ_[ℓ] R * Module.length ℤ_[ℓ] P`. -/
theorem scalarExtension_injection_and_length_bound.{u} {ℓ : ℕ} [Fact ℓ.Prime]
    (R P : Type u) [CommRing R] [Algebra ℤ_[ℓ] R] [Module.Finite ℤ_[ℓ] R] [Module.Free ℤ_[ℓ] R]
    (hrank : 1 ≤ Module.finrank ℤ_[ℓ] R) [AddCommGroup P] [Module ℤ_[ℓ] P] :
    (let _ : Module ℤ_[ℓ] (TensorProduct ℤ_[ℓ] R P) :=
       Module.compHom (TensorProduct ℤ_[ℓ] R P) (algebraMap ℤ_[ℓ] R)
     ∃ ι : P →ₗ[ℤ_[ℓ]] TensorProduct ℤ_[ℓ] R P, Function.Injective ι) ∧
      Module.length R (TensorProduct ℤ_[ℓ] R P) ≤
        (Module.finrank ℤ_[ℓ] R : ℕ∞) * Module.length ℤ_[ℓ] P := by
  let ι_B := Module.Free.ChooseBasisIndex ℤ_[ℓ] R
  let _ : DecidableEq ι_B := Classical.decEq ι_B
  let b : Module.Basis ι_B ℤ_[ℓ] R := Module.Free.chooseBasis ℤ_[ℓ] R
  have hcard_eq : Module.finrank ℤ_[ℓ] R = Fintype.card ι_B :=
    Module.finrank_eq_card_basis b
  have hpos : 0 < Fintype.card ι_B := by omega
  have _ : Nonempty ι_B := Fintype.card_pos_iff.mp hpos
  let i₀ : ι_B := Classical.arbitrary ι_B
  let M_ext := TensorProduct ℤ_[ℓ] R P
  let e : (ι_B → P) ≃ₗ[ℤ_[ℓ]] M_ext := tensorPiEquiv R P
  let ι₀ : P →ₗ[ℤ_[ℓ]] M_ext := e.toLinearMap.comp (LinearMap.single ℤ_[ℓ] (fun _ : ι_B ↦ P) i₀)
  have hι₀_inj : Function.Injective ι₀ :=
    e.injective.comp (Pi.single_injective (M := fun _ : ι_B ↦ P) i₀)
  have hadd_comp : ∀ p₁ p₂ : P, ι₀ (p₁ + p₂) = ι₀ p₁ + ι₀ p₂ := ι₀.map_add
  have hsmul_comp : ∀ (z : ℤ_[ℓ]) (p : P), ι₀ (z • p) = (algebraMap ℤ_[ℓ] R z) • ι₀ p :=
    fun z p ↦ by rw [ι₀.map_smul, algebraMap_smul]
  have hinj_comp :
      (let _ : Module ℤ_[ℓ] M_ext := Module.compHom M_ext (algebraMap ℤ_[ℓ] R)
       ∃ ι : P →ₗ[ℤ_[ℓ]] M_ext, Function.Injective ι) := by
    let _ : Module ℤ_[ℓ] M_ext := Module.compHom M_ext (algebraMap ℤ_[ℓ] R)
    exact ⟨{ toFun := fun p ↦ ι₀ p, map_add' := hadd_comp, map_smul' := hsmul_comp }, hι₀_inj⟩
  have hstrict : StrictMono (Submodule.restrictScalars ℤ_[ℓ] :
      Submodule R M_ext → Submodule ℤ_[ℓ] M_ext) :=
    fun _ _ hlt ↦ hlt
  have hkrull : Order.krullDim (Submodule R M_ext) ≤ Order.krullDim (Submodule ℤ_[ℓ] M_ext) :=
    Order.krullDim_le_of_strictMono _ hstrict
  have hlen_le_Z : Module.length R M_ext ≤ Module.length ℤ_[ℓ] M_ext := by
    apply WithBot.coe_le_coe.mp
    rw [Module.coe_length, Module.coe_length]
    exact hkrull
  have hlen_Z_eq : Module.length ℤ_[ℓ] M_ext =
      (Module.finrank ℤ_[ℓ] R : ℕ∞) * Module.length ℤ_[ℓ] P := by
    rw [← e.length_eq, Module.length_pi, ENat.card_eq_coe_fintype_card, ← hcard_eq]
  exact ⟨hinj_comp, hlen_le_Z.trans hlen_Z_eq.le⟩

end FiniteLengthAndScalarExtension

/-! ### 3. Henselian Teichmüller Lift and $4$-Character Klingen Symplectic Galois Seed -/

section KlingenSymplecticSeed

/-- Henselian Teichmüller lift homomorphism $\omega_{\mathrm{Teich}} \colon \mathbb{Z}_\ell^\times
\to \mathbb{Z}_\ell^\times$ splitting mod-$\ell$ reduction onto $(\ell - 1)$-th roots of unity. -/
@[expose]
def padicTeichmullerLift (ℓ : ℕ) [hℓ : Fact ℓ.Prime] : ℤ_[ℓ]ˣ →* ℤ_[ℓ]ˣ := by
  have h2 : 2 ≤ ℓ := hℓ.out.two_le
  let _ : NeZero (ℓ - 1) := ⟨by omega⟩
  have hcop : Nat.Coprime ℓ (ℓ - 1) := by
    refine hℓ.out.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have hle : ℓ ≤ ℓ - 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hu_Z : IsUnit (((ℓ - 1 : ℕ) : ℤ_[ℓ])) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hcop)
  have hmax_Z : IsLocalRing.maximalIdeal ℤ_[ℓ] = Ideal.span {(ℓ : ℤ_[ℓ])} :=
    PadicInt.maximalIdeal_eq_span_p
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal ℤ_[ℓ]) ℤ_[ℓ] :=
    hmax_Z ▸ isAdicComplete_padicInt ℓ
  have _ : HenselianLocalRing ℤ_[ℓ] := TauCeti.IsAdicComplete.henselianLocalRing ℤ_[ℓ]
  let eUnits : (ResidueField ℤ_[ℓ])ˣ ≃* (ZMod ℓ)ˣ :=
    Units.mapEquiv PadicInt.residueField.toMulEquiv
  let _ : Fintype (ResidueField ℤ_[ℓ])ˣ :=
    Fintype.ofEquiv (ZMod ℓ)ˣ eUnits.symm.toEquiv
  have hcard : Fintype.card (ResidueField ℤ_[ℓ])ˣ = ℓ - 1 := by
    rw [Fintype.card_congr eUnits.toEquiv, ZMod.card_units_eq_totient, Nat.totient_prime hℓ.out]
  let toResRoots : ℤ_[ℓ]ˣ →* rootsOfUnity (ℓ - 1) (ResidueField ℤ_[ℓ]) :=
    { toFun := fun u ↦
        ⟨Units.map (IsLocalRing.residue ℤ_[ℓ]).toMonoidHom u, by
          rw [mem_rootsOfUnity, ← hcard]
          exact pow_card_eq_one⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun u v ↦ Subtype.ext (map_mul _ u v) }
  exact (Subgroup.subtype (rootsOfUnity (ℓ - 1) ℤ_[ℓ])).comp
    ((TauCeti.rootsOfUnityEquivResidueField hu_Z).symm.toMonoidHom.comp toResRoots)

private theorem padicTeichmullerLift_pow_and_sub (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ) :
    (padicTeichmullerLift ℓ u) ^ (ℓ - 1) = 1 ∧
      ((padicTeichmullerLift ℓ u : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - (u : ℤ_[ℓ]) ∈
        Ideal.span {(ℓ : ℤ_[ℓ])} := by
  have h2 : 2 ≤ ℓ := hℓ.out.two_le
  let _ : NeZero (ℓ - 1) := ⟨by omega⟩
  have hcop : Nat.Coprime ℓ (ℓ - 1) :=
    hℓ.out.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have := Nat.le_of_dvd (by omega) hdvd
      omega
  have hu_Z : IsUnit (((ℓ - 1 : ℕ) : ℤ_[ℓ])) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hcop)
  have hmax_Z : IsLocalRing.maximalIdeal ℤ_[ℓ] = Ideal.span {(ℓ : ℤ_[ℓ])} :=
    PadicInt.maximalIdeal_eq_span_p
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal ℤ_[ℓ]) ℤ_[ℓ] :=
    hmax_Z ▸ isAdicComplete_padicInt ℓ
  have _ : HenselianLocalRing ℤ_[ℓ] := TauCeti.IsAdicComplete.henselianLocalRing ℤ_[ℓ]
  let eUnits : (ResidueField ℤ_[ℓ])ˣ ≃* (ZMod ℓ)ˣ :=
    Units.mapEquiv PadicInt.residueField.toMulEquiv
  let _ : Fintype (ResidueField ℤ_[ℓ])ˣ := Fintype.ofEquiv (ZMod ℓ)ˣ eUnits.symm.toEquiv
  have hcard : Fintype.card (ResidueField ℤ_[ℓ])ˣ = ℓ - 1 := by
    rw [Fintype.card_congr eUnits.toEquiv, ZMod.card_units_eq_totient, Nat.totient_prime hℓ.out]
  let rbar : rootsOfUnity (ℓ - 1) (ResidueField ℤ_[ℓ]) :=
    ⟨Units.map (IsLocalRing.residue ℤ_[ℓ]).toMonoidHom u, by
      rw [mem_rootsOfUnity, ← hcard]
      exact pow_card_eq_one⟩
  refine ⟨(mem_rootsOfUnity (ℓ - 1) _).mp
    ((TauCeti.rootsOfUnityEquivResidueField hu_Z).symm rbar).2, ?_⟩
  have hres := TauCeti.coe_rootsOfUnityEquivResidueField hu_Z
    ((TauCeti.rootsOfUnityEquivResidueField hu_Z).symm rbar)
  rw [MulEquiv.apply_symm_apply] at hres
  have hdef : padicTeichmullerLift ℓ u =
      (((TauCeti.rootsOfUnityEquivResidueField hu_Z).symm rbar) : ℤ_[ℓ]ˣ) := rfl
  have hrbar : ((rbar : (ResidueField ℤ_[ℓ])ˣ) : ResidueField ℤ_[ℓ]) =
      IsLocalRing.residue ℤ_[ℓ] (u : ℤ_[ℓ]) := rfl
  have hmem : ((padicTeichmullerLift ℓ u : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - (u : ℤ_[ℓ]) ∈
      IsLocalRing.maximalIdeal ℤ_[ℓ] :=
    (IsLocalRing.residue_eq_zero_iff _).mp (by
      rw [map_sub, hdef, ← hres, hrbar, sub_self])
  rwa [hmax_Z] at hmem

/-- Every value of `padicTeichmullerLift ℓ` has multiplicative order dividing $\ell - 1$. -/
@[simp]
theorem padicTeichmullerLift_pow_pred_eq_one (ℓ : ℕ) [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ) :
    (padicTeichmullerLift ℓ u) ^ (ℓ - 1) = 1 :=
  (padicTeichmullerLift_pow_and_sub ℓ u).1

/-- Every value of `padicTeichmullerLift ℓ u` is congruent to `u` modulo `(ℓ : ℤ_[ℓ])`. -/
theorem padicTeichmullerLift_sub_mem_span_p (ℓ : ℕ) [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ) :
    ((padicTeichmullerLift ℓ u : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - (u : ℤ_[ℓ]) ∈ Ideal.span {(ℓ : ℤ_[ℓ])} :=
  (padicTeichmullerLift_pow_and_sub ℓ u).2

/-- Over an integral domain `R`, any primitive `d`-th root of unity `ζ : Rˣ` of even order `2 ∣ d`
(`2 ≤ d`) satisfies `ζ ^ (d / 2) = -1`. -/
theorem primitiveRoot_pow_half_eq_neg_one {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    (hd : 2 ≤ d) (heven : 2 ∣ d) {ζ : Rˣ} (hζ : IsPrimitiveRoot (ζ : R) d) :
    ζ ^ (d / 2) = -1 := by
  have hd_half_pos : 0 < d / 2 := by omega
  have hd_half_lt : d / 2 < d := Nat.div_lt_self (by omega) (by omega)
  have hmul : d / 2 * 2 = d := Nat.div_mul_cancel heven
  have hsq : ((ζ ^ (d / 2) : Rˣ) : R) ^ 2 = 1 := by
    rw [Units.val_pow_eq_pow_val, ← pow_mul, hmul]
    exact hζ.pow_eq_one
  have hne_one : ((ζ ^ (d / 2) : Rˣ) : R) ≠ 1 := by
    rw [Units.val_pow_eq_pow_val]
    exact hζ.pow_ne_one_of_pos_of_lt hd_half_pos.ne' hd_half_lt
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exact False.elim (hne_one h1)
  · exact Units.ext hm1

/-- For any odd prime `ℓ ≠ 2`, the half-order Teichmüller power
`(padicTeichmullerLift ℓ u) ^ ((ℓ - 1) / 2)` is quadratic (`^ 2 = 1`). -/
theorem padicTeichmullerLift_pow_half_sq_eq_one (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    (u : ℤ_[ℓ]ˣ) :
    ((padicTeichmullerLift ℓ u) ^ ((ℓ - 1) / 2)) ^ 2 = 1 := by
  have hℓ_odd : ℓ % 2 = 1 := hℓ.out.eq_two_or_odd.resolve_left hodd
  rw [← pow_mul, show (ℓ - 1) / 2 * 2 = ℓ - 1 by omega]
  exact padicTeichmullerLift_pow_pred_eq_one ℓ u

/-- Galois restriction homomorphism $G_{\mathbb{Q}} \to \mathrm{Gal}(E / \mathbb{Q})$ for a finite
Galois number field $E / \mathbb{Q}$. -/
@[expose]
def galRatToCMHom.{u} (E : Type u) [Field E] [NumberField E] [IsGalois ℚ E] :
    Field.absoluteGaloisGroup ℚ →* (E ≃ₐ[ℚ] E) :=
  have _ : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.of_finite ℚ E
  (IsAlgClosed.lift : E →ₐ[ℚ] AlgebraicClosure ℚ).restrictNormalHom

/-- Surjectivity of `galRatToCMHom E` onto $\mathrm{Gal}(E / \mathbb{Q})$. -/
theorem galRatToCMHom_surjective.{u} (E : Type u) [Field E] [NumberField E] [IsGalois ℚ E] :
    Function.Surjective (galRatToCMHom E) := by
  have _ : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.of_finite ℚ E
  exact (IsAlgClosed.lift : E →ₐ[ℚ] AlgebraicClosure ℚ).restrictNormalHom_surjective

/-- Four-character Klingen symplectic $\mathrm{GSp}_4$ reducible Galois seed over a commutative
ring `R` at half-weight parameter `weightParam` ($m$), packaging the cyclotomic character and
inflated CM character. -/
structure SymplecticKlingenSeed (G : Type*) [Group G] (R : Type*) [CommRing R] where
  /-- Cyclotomic character $\chi_{\mathrm{cyc}} : G \to R^\times$. -/
  cycChar : G →* Rˣ
  /-- Inflated CM character $\psi_{\mathrm{CM}} : G \to R^\times$. -/
  cmSignChar : G →* Rˣ
  /-- Half-weight parameter $m$ corresponding to Siegel weight $(2 m + 2, 3)$. -/
  weightParam : ℕ

/-- Canonical producer for `SymplecticKlingenSeed` via trivial characters at weight parameter
`m`. -/
theorem exists_trivial_symplecticKlingenSeed (G : Type*) [Group G] (R : Type*) [CommRing R]
    (m : ℕ) :
    ∃ S : SymplecticKlingenSeed G R, S.weightParam = m ∧ S.cycChar = 1 ∧ S.cmSignChar = 1 :=
  ⟨{ cycChar := 1, cmSignChar := 1, weightParam := m }, rfl, rfl, rfl⟩

/-- Four-tuple of diagonal characters
`![1, cycChar⁻¹, (cycChar⁻¹)^(2m+1) * cmSignChar, (cycChar⁻¹)^(2m+2) * cmSignChar]` of a
reducible Klingen symplectic $\mathrm{GSp}_4$ representation at Hodge--Tate weights
$(0, 1, 2 m + 1, 2 m + 2)$. -/
@[expose]
def symplecticKlingenDiagChar {G R : Type*} [Group G] [CommRing R]
    (S : SymplecticKlingenSeed G R) : Fin 4 → (G →* Rˣ)
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => S.cycChar⁻¹
  | ⟨2, _⟩ => ((powMonoidHom (2 * S.weightParam + 1)).comp S.cycChar⁻¹) * S.cmSignChar
  | ⟨3, _⟩ => ((powMonoidHom (2 * S.weightParam + 2)).comp S.cycChar⁻¹) * S.cmSignChar
  | ⟨n + 4, hn⟩ => absurd hn (by omega)

/-- Symplectic similitude pairing identity $\chi_0 \chi_3 = \chi_1 \chi_2 =
\chi_{\mathrm{cyc}}^{-(2 m + 2)} \psi_{\mathrm{CM}}$ for `symplecticKlingenDiagChar`. -/
theorem symplecticKlingenDiagChar_symplectic_mul {G R : Type*} [Group G] [CommRing R]
    (S : SymplecticKlingenSeed G R) (g : G) :
    symplecticKlingenDiagChar S 0 g * symplecticKlingenDiagChar S 3 g =
      symplecticKlingenDiagChar S 1 g * symplecticKlingenDiagChar S 2 g := by
  change 1 * (((S.cycChar g)⁻¹ ^ (2 * S.weightParam + 2)) * S.cmSignChar g) =
    (S.cycChar g)⁻¹ * (((S.cycChar g)⁻¹ ^ (2 * S.weightParam + 1)) * S.cmSignChar g)
  rw [one_mul, ← mul_assoc, ← pow_succ']

/-- Four-character Klingen symplectic $\mathrm{GSp}_4$ Galois seed attached to a character
$\psi \colon \mathrm{Gal}(E / \mathbb{Q}) \to R^\times$ at prime $\ell$ and Siegel weight parameter
$m$. -/
@[expose]
def cmKlingenGaloisSeed.{u} (E : Type u) [Field E] [NumberField E] [IsGalois ℚ E]
    (R : Type u) [CommRing R] (ℓ m : ℕ) [Fact ℓ.Prime] [Algebra ℤ_[ℓ] R]
    (ψ : (E ≃ₐ[ℚ] E) →* Rˣ) :
    SymplecticKlingenSeed (Field.absoluteGaloisGroup ℚ) R where
  cycChar :=
    (Units.map (algebraMap ℤ_[ℓ] R).toMonoidHom).comp (TauCeti.localCyclotomicCharacter ℓ ℚ)
  cmSignChar := ψ.comp (galRatToCMHom E)
  weightParam := m

/-- Projection `(cmKlingenGaloisSeed E R ℓ m ψ).weightParam = m`. -/
@[simp]
theorem cmKlingenGaloisSeed_weightParam.{u} (E : Type u) [Field E] [NumberField E] [IsGalois ℚ E]
    (R : Type u) [CommRing R] (ℓ m : ℕ) [Fact ℓ.Prime] [Algebra ℤ_[ℓ] R]
    (ψ : (E ≃ₐ[ℚ] E) →* Rˣ) :
    (cmKlingenGaloisSeed E R ℓ m ψ).weightParam = m :=
  rfl

/-- Projection `(cmKlingenGaloisSeed E R ℓ m ψ).cmSignChar = ψ.comp (galRatToCMHom E)`. -/
@[simp]
theorem cmKlingenGaloisSeed_cmSignChar.{u} (E : Type u) [Field E] [NumberField E] [IsGalois ℚ E]
    (R : Type u) [CommRing R] (ℓ m : ℕ) [Fact ℓ.Prime] [Algebra ℤ_[ℓ] R]
    (ψ : (E ≃ₐ[ℚ] E) →* Rˣ) :
    (cmKlingenGaloisSeed E R ℓ m ψ).cmSignChar = ψ.comp (galRatToCMHom E) :=
  rfl

/-- Projection for `(cmKlingenGaloisSeed E R ℓ m ψ).cycChar`. -/
@[simp]
theorem cmKlingenGaloisSeed_cycChar.{u} (E : Type u) [Field E] [NumberField E] [IsGalois ℚ E]
    (R : Type u) [CommRing R] (ℓ m : ℕ) [Fact ℓ.Prime] [Algebra ℤ_[ℓ] R]
    (ψ : (E ≃ₐ[ℚ] E) →* Rˣ) :
    (cmKlingenGaloisSeed E R ℓ m ψ).cycChar =
      (Units.map (algebraMap ℤ_[ℓ] R).toMonoidHom).comp (TauCeti.localCyclotomicCharacter ℓ ℚ) :=
  rfl

/-- Structural invariants of `cmKlingenGaloisSeed`: weight parameter $m$, inflation of $\psi$, and
explicit symplectic similitude product $\chi_0(g) \chi_3(g) = \chi_1(g) \chi_2(g) =
\chi_{\mathrm{cyc}}(g)^{-(2 m + 2)} \psi(\mathrm{res}_{E / \mathbb{Q}}(g))$ over
$G_{\mathbb{Q}}$. -/
theorem cmKlingenGaloisSeed_properties.{u} (E : Type u) [Field E] [NumberField E] [IsGalois ℚ E]
    (R : Type u) [CommRing R] (ℓ m : ℕ) [Fact ℓ.Prime] [Algebra ℤ_[ℓ] R]
    (ψ : (E ≃ₐ[ℚ] E) →* Rˣ) :
    let S := cmKlingenGaloisSeed E R ℓ m ψ
    S.weightParam = m ∧
      S.cmSignChar = ψ.comp (galRatToCMHom E) ∧
      ∀ g : Field.absoluteGaloisGroup ℚ,
        symplecticKlingenDiagChar S 0 g * symplecticKlingenDiagChar S 3 g =
          (S.cycChar g)⁻¹ ^ (2 * m + 2) * ψ (galRatToCMHom E g) ∧
        symplecticKlingenDiagChar S 1 g * symplecticKlingenDiagChar S 2 g =
          (S.cycChar g)⁻¹ ^ (2 * m + 2) * ψ (galRatToCMHom E g) := by
  refine ⟨rfl, rfl, fun g ↦ ⟨?_, ?_⟩⟩
  · change 1 * (((cmKlingenGaloisSeed E R ℓ m ψ).cycChar g)⁻¹ ^ (2 * m + 2) *
      ψ (galRatToCMHom E g)) = _
    rw [one_mul]
  · rw [← symplecticKlingenDiagChar_symplectic_mul]
    change 1 * (((cmKlingenGaloisSeed E R ℓ m ψ).cycChar g)⁻¹ ^ (2 * m + 2) *
      ψ (galRatToCMHom E g)) = _
    rw [one_mul]

end KlingenSymplecticSeed

/-! ### 4. Abelian CM Degree and Equivariant Involution-Twisted Galois Subcarriers -/

section EquivariantSubcarrier

/-- Every abelian CM number field $E / \mathbb{Q}$ has degree $[E : \mathbb{Q}] \ge 2$. -/
theorem abelianCm_two_le_finrank.{u}
    (E : Type u) [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] :
    2 ≤ Module.finrank ℚ E := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let τ : E ≃ₐ[ℚ] E := (IsCMField.complexConj E).restrictScalars ℚ
  have hτ_ne : τ ≠ 1 := fun h ↦
    IsCMField.complexConj_ne_one E (AlgEquiv.ext fun x ↦ DFunLike.congr_fun h x)
  have hτ_sq : τ ^ 2 = 1 := AlgEquiv.ext fun x ↦ by
    rw [sq, AlgEquiv.mul_apply]
    exact IsCMField.complexConj_apply_apply E x
  have hord : orderOf τ = 2 := orderOf_eq_prime hτ_sq hτ_ne
  have hdvd : 2 ∣ Module.finrank ℚ E := by
    rw [← IsGalois.card_aut_eq_finrank ℚ E, ← hord]
    exact orderOf_dvd_natCard τ
  exact Nat.le_of_dvd Module.finrank_pos hdvd

private def rLinearLTensor {ℓ : ℕ} [Fact ℓ.Prime] (R : Type*) [CommRing R] [Algebra ℤ_[ℓ] R]
    {N₁ N₂ : Type*} [AddCommGroup N₁] [Module ℤ_[ℓ] N₁] [AddCommGroup N₂] [Module ℤ_[ℓ] N₂]
    (f : N₁ →ₗ[ℤ_[ℓ]] N₂) : TensorProduct ℤ_[ℓ] R N₁ →ₗ[R] TensorProduct ℤ_[ℓ] R N₂ where
  toFun := LinearMap.lTensor R f
  map_add' := (LinearMap.lTensor R f).map_add
  map_smul' c t := by
    induction t using TensorProduct.inductionOn with
    | tmul r y =>
      change LinearMap.lTensor R f (c • (r ⊗ₜ[ℤ_[ℓ]] y)) =
        c • LinearMap.lTensor R f (r ⊗ₜ[ℤ_[ℓ]] y)
      rw [TensorProduct.smul_tmul', LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        TensorProduct.smul_tmul']
    | add u v hu hv =>
      rw [smul_add, map_add, hu, hv, map_add, smul_add]

/-- For any finite abelian group `G` with involution `cG ^ 2 = 1`, finite free `ℤ_[ℓ]`-algebra `R`
in which `2` is a unit, odd character `ψ_odd cG = -1`, and injective `ℤ_[ℓ]`-linear map
`infP : P →ₗ[ℤ_[ℓ]] H` into a `ℤ_[ℓ]`-module `H` with `G`-action `actH`, constructs an `R`-submodule
`W ⊆ R ⊗_{ℤ_[ℓ]} H` generated by the `G`-orbit of `1 ⊗ infP(P)` on which `cG` acts as `-id`,
intertwining `actH` on minus-eigenvectors and bounding `Module.length R W` by
`(finrank ℤ_[ℓ] R * |G|) * Module.length ℤ_[ℓ] P`. -/
theorem exists_equivariant_subcarrier.{u} {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type u} [Group G] [IsMulCommutative G] [Fintype G]
    (cG : G) (hc_sq : cG ^ 2 = 1)
    (R : Type u) [CommRing R] [Algebra ℤ_[ℓ] R] [Module.Finite ℤ_[ℓ] R] [Module.Free ℤ_[ℓ] R]
    (hrank_lo : 1 ≤ Module.finrank ℤ_[ℓ] R)
    (π1 : R →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (hπ1_one : π1 1 = 1)
    (hu2_R : IsUnit (2 : R))
    (ψ_odd : G →* Rˣ) (hψ_odd : ψ_odd cG = -1)
    {P H : Type u} [AddCommGroup P] [Module ℤ_[ℓ] P] [AddCommGroup H] [Module ℤ_[ℓ] H]
    (actH : G →* (H →ₗ[ℤ_[ℓ]] H))
    (infP : P →ₗ[ℤ_[ℓ]] H) (hinfP_inj : Function.Injective infP) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module R W) (galAct : G →* (W →ₗ[R] W)),
      let _ : Module ℤ_[ℓ] W := Module.compHom W (algebraMap ℤ_[ℓ] R)
      galAct cG = -LinearMap.id ∧
      (∃ (ι : P →ₗ[ℤ_[ℓ]] W) (j_gal : W →ₗ[R] TensorProduct ℤ_[ℓ] R H),
        Function.Injective ι ∧
        Function.Injective j_gal ∧
        (∀ x : P, j_gal (ι x) = (1 : R) ⊗ₜ[ℤ_[ℓ]] infP x) ∧
        (∀ (σ : G) (z : W),
          LinearMap.lTensor R (actH cG) (j_gal z) = -(j_gal z) →
            j_gal (galAct σ z) = LinearMap.lTensor R (actH σ) (j_gal z)) ∧
        (∀ (σ : G) (z : W),
          j_gal (galAct σ z) - LinearMap.lTensor R (actH cG) (j_gal (galAct σ z)) =
            LinearMap.lTensor R (actH σ)
              (j_gal z - LinearMap.lTensor R (actH cG) (j_gal z))) ∧
        Submodule.span R (⋃ σ : G, Set.range (fun x : P ↦ galAct σ (ι x))) = ⊤) ∧
      Module.length R W ≤
        ((Module.finrank ℤ_[ℓ] R * Fintype.card G : ℕ) : ℕ∞) * Module.length ℤ_[ℓ] P := by
  classical
  let M_amb := TensorProduct ℤ_[ℓ] R H
  let _ : AddCommGroup M_amb := TensorProduct.addCommGroup
  let _ : Module R M_amb := TensorProduct.leftModule
  let _ : Module ℤ_[ℓ] M_amb := inferInstance
  let retrAmb : M_amb →ₗ[ℤ_[ℓ]] H :=
    (TensorProduct.lid ℤ_[ℓ] H).toLinearMap.comp (LinearMap.rTensor H π1)
  have htmul_one_inj : Function.Injective (fun y : H ↦ (1 : R) ⊗ₜ[ℤ_[ℓ]] y) := by
    refine Function.LeftInverse.injective (g := retrAmb) fun y ↦ ?_
    change (TensorProduct.lid ℤ_[ℓ] H) (LinearMap.rTensor H π1 ((1 : R) ⊗ₜ[ℤ_[ℓ]] y)) = y
    rw [LinearMap.rTensor_tmul, hπ1_one, TensorProduct.lid_tmul, one_smul]
  let inv2 : R := ↑(hu2_R.unit⁻¹)
  have hmul2 : inv2 * (2 : R) = 1 := hu2_R.val_inv_mul
  have htwo_smul : ∀ w : M_amb, inv2 • (w + w) = w := fun w ↦ by
    have h2 : w + w = (2 : R) • w := by
      rw [show (2 : R) = 1 + 1 by norm_num, add_smul, one_smul]
    rw [h2, smul_smul, hmul2, one_smul]
  let T0 : G → (M_amb →ₗ[R] M_amb) := fun σ ↦ rLinearLTensor R (actH σ)
  have hT0_one : ∀ w : M_amb, T0 1 w = w := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul r y =>
      change LinearMap.lTensor R (actH 1) (r ⊗ₜ[ℤ_[ℓ]] y) = r ⊗ₜ[ℤ_[ℓ]] y
      rw [LinearMap.lTensor_tmul, map_one]
      rfl
    | add u v hu hv =>
      rw [map_add, hu, hv]
  have hT0_mul : ∀ (σ τ : G) (w : M_amb), T0 (σ * τ) w = T0 σ (T0 τ w) := fun σ τ w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul r y =>
      change LinearMap.lTensor R (actH (σ * τ)) (r ⊗ₜ[ℤ_[ℓ]] y) =
        LinearMap.lTensor R (actH σ) (LinearMap.lTensor R (actH τ) (r ⊗ₜ[ℤ_[ℓ]] y))
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, map_mul]
      rfl
    | add u v hu hv =>
      rw [map_add, hu, hv, map_add, map_add]
  let Tc : M_amb →ₗ[R] M_amb := T0 cG
  have hTc_sq : ∀ w : M_amb, Tc (Tc w) = w := fun w ↦ by
    change T0 cG (T0 cG w) = w
    rw [← hT0_mul cG cG w, ← sq, hc_sq, hT0_one]
  have hT0_comm : ∀ (σ : G) (w : M_amb), T0 σ (Tc w) = Tc (T0 σ w) := fun σ w ↦ by
    change T0 σ (T0 cG w) = T0 cG (T0 σ w)
    rw [← hT0_mul σ cG w, ← hT0_mul cG σ w, mul_comm σ cG]
  let pMinus : M_amb →ₗ[R] M_amb := inv2 • (LinearMap.id - Tc)
  let pPlus : M_amb →ₗ[R] M_amb := inv2 • (LinearMap.id + Tc)
  have hp_sum : ∀ w : M_amb, pMinus w + pPlus w = w := fun w ↦ by
    change inv2 • (w - Tc w) + inv2 • (w + Tc w) = w
    rw [← smul_add, sub_add_add_cancel]
    exact htwo_smul w
  have hTc_pMinus : ∀ w : M_amb, Tc (pMinus w) = -pMinus w := fun w ↦ by
    change Tc (inv2 • (w - Tc w)) = -(inv2 • (w - Tc w))
    rw [map_smul, map_sub, hTc_sq, ← smul_neg, neg_sub]
  have hTc_pPlus : ∀ w : M_amb, Tc (pPlus w) = pPlus w := fun w ↦ by
    change Tc (inv2 • (w + Tc w)) = inv2 • (w + Tc w)
    rw [map_smul, map_add, hTc_sq, add_comm (Tc w) w]
  have hpMinus_idem : ∀ w : M_amb, pMinus (pMinus w) = pMinus w := fun w ↦ by
    change inv2 • (pMinus w - Tc (pMinus w)) = pMinus w
    rw [hTc_pMinus, sub_neg_eq_add]
    exact htwo_smul (pMinus w)
  have hpPlus_idem : ∀ w : M_amb, pPlus (pPlus w) = pPlus w := fun w ↦ by
    change inv2 • (pPlus w + Tc (pPlus w)) = pPlus w
    rw [hTc_pPlus]
    exact htwo_smul (pPlus w)
  have hpMinus_pPlus : ∀ w : M_amb, pMinus (pPlus w) = 0 := fun w ↦ by
    change inv2 • (pPlus w - Tc (pPlus w)) = 0
    rw [hTc_pPlus, sub_self, smul_zero]
  have hpPlus_pMinus : ∀ w : M_amb, pPlus (pMinus w) = 0 := fun w ↦ by
    change inv2 • (pMinus w + Tc (pMinus w)) = 0
    rw [hTc_pMinus, add_neg_cancel, smul_zero]
  have hT0_pMinus : ∀ (σ : G) (w : M_amb), pMinus (T0 σ w) = T0 σ (pMinus w) := fun σ w ↦ by
    change inv2 • (T0 σ w - Tc (T0 σ w)) = T0 σ (inv2 • (w - Tc w))
    rw [map_smul, map_sub, hT0_comm]
  have hT0_pPlus : ∀ (σ : G) (w : M_amb), pPlus (T0 σ w) = T0 σ (pPlus w) := fun σ w ↦ by
    change inv2 • (T0 σ w + Tc (T0 σ w)) = T0 σ (inv2 • (w + Tc w))
    rw [map_smul, map_add, hT0_comm]
  let T_amb : G →* (M_amb →ₗ[R] M_amb) :=
    { toFun := fun σ ↦ (T0 σ).comp pMinus + ((ψ_odd σ : Rˣ) : R) • ((T0 σ).comp pPlus)
      map_one' := LinearMap.ext fun w ↦ by
        change T0 1 (pMinus w) + ((ψ_odd 1 : Rˣ) : R) • T0 1 (pPlus w) = w
        rw [map_one, Units.val_one, one_smul, hT0_one, hT0_one]
        exact hp_sum w
      map_mul' := fun σ τ ↦ LinearMap.ext fun w ↦ by
        let a := T0 τ (pMinus w)
        let b := T0 τ (pPlus w)
        let cτ : R := ((ψ_odd τ : Rˣ) : R)
        let cσ : R := ((ψ_odd σ : Rˣ) : R)
        change T0 (σ * τ) (pMinus w) + ((ψ_odd (σ * τ) : Rˣ) : R) • T0 (σ * τ) (pPlus w) =
          T0 σ (pMinus (a + cτ • b)) + cσ • T0 σ (pPlus (a + cτ • b))
        have hpMa : pMinus a = a := by
          dsimp only [a]
          rw [hT0_pMinus, hpMinus_idem]
        have hpMb : pMinus b = 0 := by
          dsimp only [b]
          rw [hT0_pMinus, hpMinus_pPlus, map_zero]
        have hpPa : pPlus a = 0 := by
          dsimp only [a]
          rw [hT0_pPlus, hpPlus_pMinus, map_zero]
        have hpPb : pPlus b = b := by
          dsimp only [b]
          rw [hT0_pPlus, hpPlus_idem]
        rw [map_add, map_smul, hpMa, hpMb, smul_zero, add_zero,
          map_add, map_smul, hpPa, hpPb, zero_add, map_smul, smul_smul,
          hT0_mul σ τ (pMinus w), hT0_mul σ τ (pPlus w), map_mul, Units.val_mul] }
  have hTamb_c : T_amb cG = -LinearMap.id := LinearMap.ext fun w ↦ by
    change Tc (pMinus w) + ((ψ_odd cG : Rˣ) : R) • Tc (pPlus w) = -w
    rw [hTc_pMinus, hTc_pPlus, hψ_odd, Units.val_neg, Units.val_one, neg_one_smul, ← neg_add,
      hp_sum]
  have hTamb_minus : ∀ (σ : G) (w : M_amb), Tc w = -w → T_amb σ w = T0 σ w := fun σ w hneg ↦ by
    have hpP_zero : pPlus w = 0 := by
      change inv2 • (w + Tc w) = 0
      rw [hneg, add_neg_cancel, smul_zero]
    have hpM_eq : pMinus w = w := by
      have hs := hp_sum w
      rwa [hpP_zero, add_zero] at hs
    change T0 σ (pMinus w) + ((ψ_odd σ : Rˣ) : R) • T0 σ (pPlus w) = T0 σ w
    rw [hpM_eq, hpP_zero, map_zero, smul_zero, add_zero]
  have htwo_inv2 : ∀ u : M_amb, (2 : R) • (inv2 • u) = u := fun u ↦ by
    rw [smul_smul, mul_comm, hmul2, one_smul]
  have hTamb_proj : ∀ (σ : G) (w : M_amb),
      T_amb σ w - Tc (T_amb σ w) = T0 σ (w - Tc w) := fun σ w ↦ by
    have hpM_Tamb : pMinus (T_amb σ w) = T0 σ (pMinus w) := by
      change pMinus (T0 σ (pMinus w) + ((ψ_odd σ : Rˣ) : R) • T0 σ (pPlus w)) = T0 σ (pMinus w)
      rw [map_add, map_smul, hT0_pMinus, hpMinus_idem, hT0_pMinus, hpMinus_pPlus, map_zero,
        smul_zero, add_zero]
    have hmul_two := congrArg (fun u : M_amb ↦ (2 : R) • u) hpM_Tamb
    dsimp only [pMinus] at hmul_two
    rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, htwo_inv2] at hmul_two
    rw [hmul_two, ← map_smul, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      htwo_inv2]
  let genSet : Set M_amb := ⋃ σ : G, Set.range (fun x : P ↦ T_amb σ ((1 : R) ⊗ₜ[ℤ_[ℓ]] infP x))
  let W_ext : Submodule R M_amb := Submodule.span R genSet
  let _ : AddCommGroup ↥W_ext := W_ext.addCommGroup
  let _ : Module R ↥W_ext := W_ext.module
  have hW_inv : ∀ (τ : G) {w : M_amb}, w ∈ W_ext → T_amb τ w ∈ W_ext := by
    intro τ w hw
    have hmap_le : Submodule.map (T_amb τ) W_ext ≤ W_ext := by
      rw [Submodule.map_span_le]
      intro u hu
      rcases Set.mem_iUnion.mp hu with ⟨σ, x, rfl⟩
      refine Submodule.subset_span (Set.mem_iUnion.mpr ⟨τ * σ, x, ?_⟩)
      rw [map_mul]
      rfl
    exact hmap_le (Submodule.mem_map_of_mem hw)
  let galAct : G →* (↥W_ext →ₗ[R] ↥W_ext) :=
    { toFun := fun σ ↦ (T_amb σ).restrict fun _ hw ↦ hW_inv σ hw
      map_one' := LinearMap.ext fun z ↦ Subtype.ext <| by
        change T_amb 1 z.1 = z.1
        rw [map_one]
        rfl
      map_mul' := fun σ τ ↦ LinearMap.ext fun z ↦ Subtype.ext <| by
        change T_amb (σ * τ) z.1 = T_amb σ (T_amb τ z.1)
        rw [map_mul]
        rfl }
  have hgal_c : galAct cG = -LinearMap.id := LinearMap.ext fun z ↦ Subtype.ext <| by
    change T_amb cG z.1 = -z.1
    rw [hTamb_c]
    rfl
  let j_gal : ↥W_ext →ₗ[R] M_amb := W_ext.subtype
  have hj_inj : Function.Injective j_gal := Submodule.subtype_injective W_ext
  let φ_σ : G → (TensorProduct ℤ_[ℓ] R P →ₗ[R] ↥W_ext) := fun σ ↦
    ((T_amb σ).comp (rLinearLTensor R infP)).codRestrict W_ext fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul r x =>
        have h1 : (rLinearLTensor R infP) (r ⊗ₜ[ℤ_[ℓ]] x) =
            r • ((1 : R) ⊗ₜ[ℤ_[ℓ]] infP x) := by
          change LinearMap.lTensor R infP (r ⊗ₜ[ℤ_[ℓ]] x) = r • ((1 : R) ⊗ₜ[ℤ_[ℓ]] infP x)
          rw [LinearMap.lTensor_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        change T_amb σ ((rLinearLTensor R infP) (r ⊗ₜ[ℤ_[ℓ]] x)) ∈ W_ext
        rw [h1, map_smul]
        exact W_ext.smul_mem r (Submodule.subset_span (Set.mem_iUnion.mpr ⟨σ, x, rfl⟩))
      | add u v hu hv =>
        rw [map_add]
        exact W_ext.add_mem hu hv
  let Ψ : (G → TensorProduct ℤ_[ℓ] R P) →ₗ[R] ↥W_ext :=
    { toFun := fun f ↦ ∑ σ : G, φ_σ σ (f σ)
      map_add' := fun f₁ f₂ ↦ by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun r f ↦ by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }
  have hΨ_app : ∀ f : G → TensorProduct ℤ_[ℓ] R P, Ψ f = ∑ τ : G, φ_σ τ (f τ) := fun _ ↦ rfl
  have hΨ_surj : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.map_injective_of_injective hj_inj
    rw [Submodule.map_top, Submodule.range_subtype]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨z, _, rfl⟩
      exact z.2
    · rw [Submodule.span_le]
      intro w hw
      rcases Set.mem_iUnion.mp hw with ⟨σ, x, rfl⟩
      let f₀ : G → TensorProduct ℤ_[ℓ] R P := fun τ ↦ if τ = σ then (1 : R) ⊗ₜ[ℤ_[ℓ]] x else 0
      refine ⟨Ψ f₀, LinearMap.mem_range_self Ψ f₀, ?_⟩
      rw [hΨ_app, Fintype.sum_eq_single σ]
      · have hf₀_eq : f₀ σ = (1 : R) ⊗ₜ[ℤ_[ℓ]] x := ite_eq_left rfl
        rw [hf₀_eq]
        change T_amb σ (LinearMap.lTensor R infP ((1 : R) ⊗ₜ[ℤ_[ℓ]] x)) =
          T_amb σ ((1 : R) ⊗ₜ[ℤ_[ℓ]] infP x)
        rw [LinearMap.lTensor_tmul]
      · intro τ hτ
        have hf₀_ne : f₀ τ = 0 := ite_eq_right hτ
        rw [hf₀_ne, map_zero]
  have hext_P := scalarExtension_injection_and_length_bound R P hrank_lo
  have hlen_W :
      Module.length R ↥W_ext ≤
        ((Module.finrank ℤ_[ℓ] R * Fintype.card G : ℕ) : ℕ∞) * Module.length ℤ_[ℓ] P := by
    calc Module.length R ↥W_ext
        ≤ Module.length R (G → TensorProduct ℤ_[ℓ] R P) :=
          Module.length_le_of_surjective Ψ hΨ_surj
      _ = ENat.card G * Module.length R (TensorProduct ℤ_[ℓ] R P) :=
          Module.length_pi
      _ ≤ (Fintype.card G : ℕ∞) *
            ((Module.finrank ℤ_[ℓ] R : ℕ∞) * Module.length ℤ_[ℓ] P) := by
          rw [ENat.card_eq_coe_fintype_card]
          exact mul_le_mul_of_nonneg_left hext_P.2 zero_le
      _ = ((Module.finrank ℤ_[ℓ] R * Fintype.card G : ℕ) : ℕ∞) * Module.length ℤ_[ℓ] P := by
          rw [Nat.cast_mul, mul_left_comm (Fintype.card G : ℕ∞), mul_assoc]
  have hmem_one : ∀ x : P, ((1 : R) ⊗ₜ[ℤ_[ℓ]] infP x) ∈ W_ext := fun x ↦ by
    refine Submodule.subset_span (Set.mem_iUnion.mpr ⟨1, x, ?_⟩)
    rw [map_one]
    rfl
  let _ : Module ℤ_[ℓ] ↥W_ext := Module.compHom (↥W_ext) (algebraMap ℤ_[ℓ] R)
  let ι_map : P →ₗ[ℤ_[ℓ]] ↥W_ext :=
    { toFun := fun x ↦ ⟨(1 : R) ⊗ₜ[ℤ_[ℓ]] infP x, hmem_one x⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext <| by
        change (1 : R) ⊗ₜ[ℤ_[ℓ]] infP (x₁ + x₂) =
          (1 : R) ⊗ₜ[ℤ_[ℓ]] infP x₁ + (1 : R) ⊗ₜ[ℤ_[ℓ]] infP x₂
        rw [map_add, TensorProduct.tmul_add]
      map_smul' := fun z x ↦ Subtype.ext <| by
        change (1 : R) ⊗ₜ[ℤ_[ℓ]] infP (z • x) =
          (algebraMap ℤ_[ℓ] R z) • ((1 : R) ⊗ₜ[ℤ_[ℓ]] infP x)
        rw [map_smul, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one] }
  have hι_inj : Function.Injective ι_map := fun x₁ x₂ h ↦
    hinfP_inj (htmul_one_inj (congrArg Subtype.val h))
  have hspan_top :
      Submodule.span R (⋃ σ : G, Set.range (fun x : P ↦ galAct σ (ι_map x))) = ⊤ := by
    apply Submodule.map_injective_of_injective hj_inj
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    congr 1
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases Set.mem_iUnion.mp hz with ⟨σ, x, rfl⟩
      exact Set.mem_iUnion.mpr ⟨σ, x, rfl⟩
    · intro hw
      rcases Set.mem_iUnion.mp hw with ⟨σ, x, rfl⟩
      exact ⟨galAct σ (ι_map x), Set.mem_iUnion.mpr ⟨σ, x, rfl⟩, rfl⟩
  exact ⟨↥W_ext, inferInstance, inferInstance, galAct, hgal_c,
    ⟨ι_map, j_gal, hι_inj, hj_inj, fun _ ↦ rfl, fun σ z hz ↦ hTamb_minus σ z.1 hz,
      fun σ z ↦ hTamb_proj σ z.1, hspan_top⟩,
    hlen_W⟩

end EquivariantSubcarrier

end PaperLib.NumberTheory.Automorphic.SymplecticGsp4.ShapiroGaloisSeed

end
