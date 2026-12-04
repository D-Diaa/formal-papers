/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import PaperLib.NumberTheory.Padics.PrismaticDieudonne.WachModuleLattice

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fontaine--Laffaille Integral Lattice Bounds and Congruence Modules

Integral Fontaine--Laffaille theory over a commutative ring $R$ (prototypically a discrete
valuation ring such as $\mathbb{Z}_p$) with Hodge--Tate weights in $[0, p - 2]$, building on
`PaperLib.NumberTheory.Padics.PrismaticDieudonne.WachModuleLattice` under standard Lean axioms:
data-only Fontaine--Laffaille modules and mod-$a$ reduction (`FontaineLaffailleModule`,
`IsFontaineLaffaille`, `flModQuotDatum`), the Wach--Nygaard bridge (`wachNygaardFiltration`),
Euler--Poincare and DVR determinant $H^1_f$ length bounds (`fontaineLaffaille_H1f_length_bound`,
`fontaineLaffailleShift_H1f_length_eq`), Ribet gluing and Frobenius-$\mathrm{Ext}^1$ congruence
bounds (`CongruenceLattice`, `fontaineLaffaille_congruenceModule_length_le`), closed ground
witnesses over $\mathbb{Z}_5$, and drop-one sharpness counterexamples.

## References

* J.-M. Fontaine and G. Laffaille, *Construction de représentations $p$-adiques*, Ann. Sci. École
  Norm. Sup. (4) **15** (1982), no. 4, 547--608, MR0684652, DOI `10.24033/asens.1437`.
* L. Berger, *Limites de représentations cristallines*, Compositio Math. **140** (2004),
  no. 6, 1473--1498, MR2098398, DOI `10.1112/S0010437X04000879`.
* N. Wach, *Représentations $p$-adiques potentiellement cristallines*, Bull. Soc. Math. France
  **124** (1996), no. 3, 375--400, MR1415732, DOI `10.24033/bsmf.2285`.
-/

public section

namespace PaperLib.PrismaticDieudonne

/-! ### 1. Fontaine--Laffaille data, mod-$a$ reduction, and the Wach--Nygaard bridge -/

section FontaineLaffailleDefs

/-- Pure data of a filtered divided-Frobenius (Fontaine--Laffaille) module on `(M, σ)`. -/
structure FontaineLaffailleModule (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (σ : R →+* R) where
  /-- Decreasing `ℤ`-indexed Hodge filtration `Fil^i M ≤ M`. -/
  fil : ℤ → Submodule R M
  /-- Divided Frobenius maps `φ_i : Fil^i M →_{σ} M`. -/
  phiDiv : (i : ℤ) → fil i →ₛₗ[σ] M
  /-- Upper Hodge--Tate weight bound `a ∈ ℕ` (typically `a ≤ p - 2`). -/
  weightBound : ℕ

/-- Strongly divisible Fontaine--Laffaille module of Hodge--Tate weights in `[0, p - 2]`. -/
@[expose] def IsFontaineLaffaille {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {σ : R →+* R} (p : ℕ) (F : FontaineLaffailleModule R M σ) : Prop :=
  (F.weightBound + 2 ≤ p) ∧ Antitone F.fil ∧ (F.fil 0 = ⊤) ∧
  (F.fil (F.weightBound + 1 : ℤ) = ⊥) ∧
  (∀ (i : ℤ) (x : M) (hx : x ∈ F.fil (i + 1)) (hx' : x ∈ F.fil i),
    F.phiDiv i ⟨x, hx'⟩ = (p : R) • F.phiDiv (i + 1) ⟨x, hx⟩) ∧
  (⨆ i ∈ Finset.Icc (0 : ℤ) (F.weightBound : ℤ),
    Submodule.span R (Set.range (F.phiDiv i)) = ⊤)

/-- Shifted Fontaine--Laffaille predicate for weights `[wmin, wmax]` with `wmax - wmin ≤ p - 2`. -/
@[expose] def IsFontaineLaffailleShift {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {σ : R →+* R} (p : ℕ) (wmin wmax : ℤ) (F : FontaineLaffailleModule R M σ) : Prop :=
  (wmin ≤ wmax) ∧ (wmax - wmin + 2 ≤ (p : ℤ)) ∧ Antitone F.fil ∧ (F.fil wmin = ⊤) ∧
  (F.fil (wmax + 1) = ⊥) ∧
  (∀ (i : ℤ) (x : M) (hx : x ∈ F.fil (i + 1)) (hx' : x ∈ F.fil i),
    F.phiDiv i ⟨x, hx'⟩ = (p : R) • F.phiDiv (i + 1) ⟨x, hx⟩) ∧
  (⨆ i ∈ Finset.Icc wmin wmax, Submodule.span R (Set.range (F.phiDiv i)) = ⊤)

/-- `s`-saturation of the filtration of `F`: `M / Fil^i M` has no `s`-torsion for every `i : ℤ`. -/
@[expose] def IsSaturatedFiltration {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {σ : R →+* R} (s : R) (F : FontaineLaffailleModule R M σ) : Prop :=
  ∀ (i : ℤ) (y : M), s • y ∈ F.fil i → y ∈ F.fil i

/-- If a filtration is `s`-saturated, then it is `s^n`-saturated for every `n : ℕ`. -/
theorem isSaturatedFiltration_pow {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {σ : R →+* R} {s : R} {F : FontaineLaffailleModule R M σ}
    (hsat : IsSaturatedFiltration s F) (n : ℕ) : IsSaturatedFiltration (s ^ n) F := by
  induction n with
  | zero => intro i y hy; simpa using hy
  | succ k ih => intro i y hy; rw [pow_succ', mul_smul] at hy; exact ih i y (hsat i _ hy)

/-- Canonical mod-`a` reduction `F_a` of an `a`-saturated Fontaine--Laffaille datum `F`. -/
@[expose] noncomputable def flModQuotDatum {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (F : FontaineLaffailleModule R M (RingHom.id R)) (a : R) (hsat : IsSaturatedFiltration a F) :
    FontaineLaffailleModule R (M ⧸ LinearMap.range (LinearMap.lsmul R M a)) (RingHom.id R) where
  fil i := (F.fil i).map (LinearMap.range (LinearMap.lsmul R M a)).mkQ
  phiDiv i :=
    let N := LinearMap.range (LinearMap.lsmul R M a)
    let π := N.mkQ.submoduleMap (F.fil i)
    have hsurj : Function.Surjective π := fun ⟨_, ⟨x, hx, rfl⟩⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
    have hker : LinearMap.ker π ≤ LinearMap.ker (N.mkQ.comp (F.phiDiv i)) := by
      rintro ⟨x, hx⟩ h0
      rw [LinearMap.mem_ker] at h0 ⊢
      have hmk : N.mkQ x = 0 := congrArg Subtype.val h0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk
      rcases hmk with ⟨y, hy⟩
      have hay : a • y = x := hy
      have hyF : y ∈ F.fil i := hsat i y (hay.symm ▸ hx)
      have hxeq : (⟨x, hx⟩ : F.fil i) = a • ⟨y, hyF⟩ := Subtype.ext hay.symm
      rw [LinearMap.comp_apply, hxeq, map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨F.phiDiv i ⟨y, hyF⟩, rfl⟩
    (LinearMap.ker π).liftQ (N.mkQ.comp (F.phiDiv i)) hker ∘ₗ
      (π.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  weightBound := F.weightBound

private lemma flModQuotDatum_phiDiv_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (F : FontaineLaffailleModule R M (RingHom.id R)) (a : R) (hsat : IsSaturatedFiltration a F)
    (i : ℤ) (x : M) (hx : x ∈ F.fil i) :
    (flModQuotDatum F a hsat).phiDiv i
        ⟨(LinearMap.range (LinearMap.lsmul R M a)).mkQ x, ⟨x, hx, rfl⟩⟩ =
      (LinearMap.range (LinearMap.lsmul R M a)).mkQ (F.phiDiv i ⟨x, hx⟩) := by
  unfold flModQuotDatum; dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  refine congrArg _ (?_ : _ = (LinearMap.ker
      ((LinearMap.range (LinearMap.lsmul R M a)).mkQ.submoduleMap (F.fil i))).mkQ ⟨x, hx⟩)
  rw [LinearEquiv.symm_apply_eq]; rfl

/-- Mod-`a` reduction preserves `IsFontaineLaffaille p`. -/
theorem isFontaineLaffaille_flModQuotDatum {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {p : ℕ} {F : FontaineLaffailleModule R M (RingHom.id R)} {a : R}
    (hFL : IsFontaineLaffaille p F) (hsat : IsSaturatedFiltration a F) :
    IsFontaineLaffaille p (flModQuotDatum F a hsat) := by
  let N := LinearMap.range (LinearMap.lsmul R M a)
  rcases hFL with ⟨hw, hanti, hfil0, hfiltop, hcompat, hdiv⟩
  refine ⟨hw, fun i j hij ↦ Submodule.map_mono (hanti hij), ?_, ?_, ?_, ?_⟩
  · change (F.fil 0).map N.mkQ = ⊤
    rw [hfil0, Submodule.map_top, LinearMap.range_eq_top]; exact Submodule.mkQ_surjective N
  · change (F.fil (F.weightBound + 1 : ℤ)).map N.mkQ = ⊥; rw [hfiltop, Submodule.map_bot]
  · rintro i _ ⟨x, hx, rfl⟩ hx'
    have hxf : x ∈ F.fil i := hanti (by omega : i ≤ i + 1) hx
    rw [flModQuotDatum_phiDiv_apply F a hsat i x hxf,
      flModQuotDatum_phiDiv_apply F a hsat (i + 1) x hx, hcompat i x hx hxf, map_smul]
  · refine le_antisymm le_top fun z _ ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective N z
    have hx_mem : x ∈ ⨆ i ∈ Finset.Icc (0 : ℤ) (F.weightBound : ℤ),
        Submodule.span R (Set.range (F.phiDiv i)) := by rw [hdiv]; trivial
    have hle : (⨆ i ∈ Finset.Icc (0 : ℤ) (F.weightBound : ℤ),
          Submodule.span R (Set.range (F.phiDiv i))).map N.mkQ ≤
        ⨆ i ∈ Finset.Icc (0 : ℤ) (F.weightBound : ℤ),
          Submodule.span R (Set.range ((flModQuotDatum F a hsat).phiDiv i)) := by
      rw [Submodule.map_iSup]; refine iSup_le fun i ↦ ?_
      rw [Submodule.map_iSup]; refine iSup_le fun hi ↦ ?_
      refine le_trans ?_ (le_biSup (fun j ↦
        Submodule.span R (Set.range ((flModQuotDatum F a hsat).phiDiv j))) hi)
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨⟨u, hu⟩, rfl⟩, rfl⟩
      exact Submodule.subset_span
        ⟨⟨N.mkQ u, ⟨u, hu, rfl⟩⟩, flModQuotDatum_phiDiv_apply F a hsat i u hu⟩
    exact hle ⟨x, hx_mem, rfl⟩

/-- The **Nygaard filtration** on a Wach submodule `N ≤ M` (`Fil^i N = N` for `i ≤ 0`,
`Fil^n N = {x ∈ N | φ_M(x) ∈ q^n • N}` for `n > 0`), bridging Mod 1 to Fontaine--Laffaille. -/
@[expose] def wachNygaardFiltration {A Γ M : Type*} [CommRing A] [Group Γ] [AddCommGroup M]
    [Module A M] {W : WachRing A Γ} (D : WachModuleDatum W M) (N : Submodule A M)
    (i : ℤ) : Submodule A M :=
  if i ≤ 0 then N else
    { carrier := {x : M | x ∈ N ∧ ∃ y ∈ N, D.frobenius x = W.q ^ i.toNat • y}
      zero_mem' := ⟨N.zero_mem, 0, N.zero_mem, by simp⟩
      add_mem' := fun ⟨hx₁, y₁, hy₁, h₁⟩ ⟨hx₂, y₂, hy₂, h₂⟩ ↦
        ⟨N.add_mem hx₁ hx₂, y₁ + y₂, N.add_mem hy₁ hy₂, by rw [map_add, h₁, h₂, smul_add]⟩
      smul_mem' := fun a _ ⟨hx, y, hy, hxy⟩ ↦
        ⟨N.smul_mem a hx, W.frobenius a • y, N.smul_mem _ hy, by rw [map_smulₛₗ, hxy, smul_comm]⟩ }

/-- The Nygaard filtration `i ↦ Fil^i_Nyg N` is antitone. -/
theorem wachNygaardFiltration_antitone {A Γ M : Type*} [CommRing A] [Group Γ] [AddCommGroup M]
    [Module A M] {W : WachRing A Γ} (D : WachModuleDatum W M) (N : Submodule A M) :
    Antitone (wachNygaardFiltration D N) := by
  intro i j hij x hx; unfold wachNygaardFiltration at hx ⊢
  by_cases hi : i ≤ 0
  · simp only [hi, ↓reduceIte]; by_cases hj : j ≤ 0
    · simpa [hj] using hx
    · simp only [hj, ↓reduceIte] at hx; exact hx.1
  · have hj : ¬ j ≤ 0 := by omega
    simp only [hi, hj, ↓reduceIte] at hx ⊢; rcases hx with ⟨hxN, y, hyN, hxy⟩
    refine ⟨hxN, W.q ^ (j.toNat - i.toNat) • y, N.smul_mem _ hyN, ?_⟩
    rw [hxy, smul_smul, ← pow_add, Nat.add_sub_of_le (Int.toNat_le_toNat hij)]

/-- `Fil^0_Nyg N = N`. -/
@[simp] theorem wachNygaardFiltration_zero_eq_self {A Γ M : Type*} [CommRing A] [Group Γ]
    [AddCommGroup M] [Module A M] {W : WachRing A Γ} (D : WachModuleDatum W M) (N : Submodule A M) :
    wachNygaardFiltration D N 0 = N := by simp [wachNygaardFiltration]

/-- Divided-Frobenius compatibility on the Nygaard filtration: in a `q`-torsion-free module,
`φ_M(x) = q^n • y₁ = q^{n+1} • y₂` implies `y₁ = q • y₂`. -/
theorem wachNygaard_frobenius_compat {A Γ M : Type*} [CommRing A] [Group Γ] [AddCommGroup M]
    [Module A M] {W : WachRing A Γ} {D : WachModuleDatum W M}
    (hqtf : ∀ z : M, W.q • z = 0 → z = 0) {n : ℕ} {x y₁ y₂ : M}
    (h1 : D.frobenius x = W.q ^ n • y₁) (h2 : D.frobenius x = W.q ^ (n + 1) • y₂) :
    y₁ = W.q • y₂ := by
  have hqpow : ∀ k : ℕ, ∀ z : M, W.q ^ k • z = 0 → z = 0 := fun k ↦ by
    induction k with
    | zero => intro z hz; simpa using hz
    | succ r ih => intro z hz; rw [pow_succ', mul_smul] at hz; exact ih z (hqtf _ hz)
  exact sub_eq_zero.mp (hqpow n _ (by rw [smul_sub, ← h1, ← mul_smul, ← pow_succ, ← h2, sub_self]))

end FontaineLaffailleDefs

/-! ### 2. Fontaine--Laffaille $H^1_f$ complex, DVR determinant formula, and length bounds -/

section H1fBounds

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The Fontaine--Laffaille `H^1_f` differential `d_F : Fil^0 M →ₗ[R] M`, `x ↦ φ_0(x) - x`. -/
@[expose] def flH1fMap (F : FontaineLaffailleModule R M (RingHom.id R)) : F.fil 0 →ₗ[R] M :=
  F.phiDiv 0 - (F.fil 0).subtype

/-- Endomorphism form `d_F^{end} : M →ₗ[R] M` when `F.fil 0 = ⊤`. -/
@[expose] def flH1fEnd (F : FontaineLaffailleModule R M (RingHom.id R)) (hfil0 : F.fil 0 = ⊤) :
    M →ₗ[R] M :=
  (flH1fMap F).comp ((LinearEquiv.ofTop (F.fil 0) hfil0).symm.toLinearMap)

/-- Fontaine--Laffaille `H^0(F) = ker(φ_0 - id)`. -/
@[expose] def flH0 (F : FontaineLaffailleModule R M (RingHom.id R)) : Submodule R (F.fil 0) :=
  LinearMap.ker (flH1fMap F)

/-- Fontaine--Laffaille `H^1_f(F) = M / range(φ_0 - id)`. -/
abbrev flH1f (F : FontaineLaffailleModule R M (RingHom.id R)) : Type _ :=
  M ⧸ LinearMap.range (flH1fMap F)

/-- Exact `ℕ∞` Euler--Poincare length identity for `H^1_f`. -/
theorem flH1f_length_add_eq (F : FontaineLaffailleModule R M (RingHom.id R)) :
    Module.length R (flH0 F) + Module.length R M =
      Module.length R (F.fil 0) + Module.length R (flH1f F) := by
  have h1 := Module.length_eq_add_of_exact (flH0 F).subtype (flH1fMap F).rangeRestrict
    (Submodule.subtype_injective _) (flH1fMap F).surjective_rangeRestrict
    (by rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]; rfl)
  have h2 := Module.length_eq_add_of_exact (LinearMap.range (flH1fMap F)).subtype
    (LinearMap.range (flH1fMap F)).mkQ (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
    (by rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype])
  rw [h1, h2]; ac_rfl

/-- Finite-length Euler--Poincare formula:
`length(H^1_f(F)) = length(H^0(F)) + length(M / Fil^0 M)`. -/
theorem flH1f_length_eq_of_finiteLength (F : FontaineLaffailleModule R M (RingHom.id R))
    (hfin : Module.length R M ≠ ⊤) :
    Module.length R (flH1f F) = Module.length R (flH0 F) + Module.length R (M ⧸ F.fil 0) := by
  have hM : Module.length R M = Module.length R (F.fil 0) + Module.length R (M ⧸ F.fil 0) :=
    Module.length_eq_add_of_exact (F.fil 0).subtype (F.fil 0).mkQ (Submodule.subtype_injective _)
      (Submodule.mkQ_surjective _)
      (by rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype])
  have hfil_fin : Module.length R (F.fil 0) ≠ ⊤ := fun htop ↦ hfin (by rw [hM, htop, top_add])
  have hadd := flH1f_length_add_eq F
  rw [hM, add_left_comm] at hadd
  exact (WithTop.add_left_cancel hfil_fin hadd).symm

private lemma length_quot_span_eq_addVal [IsDomain R] [IsDiscreteValuationRing R] (a : R) :
    Module.length R (R ⧸ Ideal.span {a}) = IsDiscreteValuationRing.addVal R a :=
  Ring.ord_eq_addVal a

private lemma addVal_finset_prod [IsDomain R] [IsDiscreteValuationRing R] {ι : Type*}
    (s : Finset ι) (a : ι → R) :
    IsDiscreteValuationRing.addVal R (∏ i ∈ s, a i) =
      ∑ i ∈ s, IsDiscreteValuationRing.addVal R (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, AddValuation.map_mul, ih]

private lemma length_mod_scalar_free [IsDomain R] [IsDiscreteValuationRing R]
    [Module.Free R M] [Module.Finite R M] (a : R) :
    Module.length R (M ⧸ LinearMap.range (LinearMap.lsmul R M a)) =
      (Module.finrank R M : ℕ∞) * IsDiscreteValuationRing.addVal R a := by
  let b := Module.finBasis R M
  let N := LinearMap.range (LinearMap.lsmul R M a)
  let Ψ : M →ₗ[R] Fin (Module.finrank R M) → (R ⧸ Ideal.span {a}) :=
    LinearMap.pi fun i ↦ (Ideal.span {a}).mkQ.comp ((Finsupp.lapply i).comp b.repr.toLinearMap)
  have hsurj : Function.Surjective Ψ := fun y ↦ by
    choose r hr using fun i ↦ Ideal.Quotient.mk_surjective (y i)
    refine ⟨∑ i, r i • b i, funext fun i ↦ ?_⟩
    simp only [Ψ, LinearMap.pi_apply, LinearMap.comp_apply, Finsupp.lapply_apply, map_sum, map_smul,
      LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, ← map_smul, smul_eq_mul, mul_one]; exact hr i
    · intro j _ hji; simp [hji]
    · simp
  have hker : LinearMap.ker Ψ = N := by
    ext x
    simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, Ψ, LinearMap.pi_apply,
      LinearMap.comp_apply, Finsupp.lapply_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton, N, LinearMap.mem_range,
      LinearMap.lsmul_apply]
    exact ⟨fun hdiv ↦ let ⟨c, hc⟩ := Classical.axiomOfChoice hdiv
        ⟨∑ i, c i • b i, by
          conv_rhs => rw [← b.sum_repr x]
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, show b.repr x i = a * c i from hc i]⟩,
      fun ⟨y, hy⟩ i ↦ ⟨b.repr y i, by rw [← hy]; simp⟩⟩
  have heq := (Ψ.quotKerEquivOfSurjective hsurj).length_eq
  rw [hker, Module.length_pi_of_fintype] at heq
  rw [heq, Finset.sum_congr rfl fun _ _ ↦ length_quot_span_eq_addVal a, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **DVR determinant length formula**: for an injective endomorphism `f : M →ₗ[R] M` of a finite
free module `M` over a discrete valuation ring `R`,
`Module.length R (M ⧸ range f) = addVal R f.det`. -/
theorem length_quot_range_eq_addVal_det [IsDomain R] [IsDiscreteValuationRing R]
    [Module.Free R M] [Module.Finite R M] {f : M →ₗ[R] M} (hf : Function.Injective f) :
    Module.length R (M ⧸ LinearMap.range f) = IsDiscreteValuationRing.addVal R f.det := by
  let b := Module.finBasis R M
  have hrank : Module.finrank R (LinearMap.range f) = Module.finrank R M :=
    (LinearEquiv.ofInjective f hf).symm.finrank_eq
  obtain ⟨b', a, ab', hab'⟩ := Submodule.exists_smith_normal_form_of_rank_eq b hrank
  let Ψ : M →ₗ[R] ∀ i : Fin (Module.finrank R M), R ⧸ Ideal.span {a i} :=
    LinearMap.pi fun i ↦ (Ideal.span {a i}).mkQ.comp ((Finsupp.lapply i).comp b'.repr.toLinearMap)
  have hΨ_surj : Function.Surjective Ψ := fun y ↦ by
    choose r hr using fun i ↦ Ideal.Quotient.mk_surjective (y i)
    refine ⟨∑ i, r i • b' i, funext fun i ↦ ?_⟩
    simp only [Ψ, LinearMap.pi_apply, LinearMap.comp_apply, Finsupp.lapply_apply, map_sum, map_smul,
      LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, ← map_smul, smul_eq_mul, mul_one]; exact hr i
    · intro j _ hji; simp [hji]
    · simp
  have hΨ_ker : LinearMap.ker Ψ = LinearMap.range f := by
    ext x
    simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, Ψ, LinearMap.pi_apply,
      LinearMap.comp_apply, Finsupp.lapply_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    constructor
    · intro hdiv; choose c hc using hdiv
      have hsum : x = ∑ i, c i • (ab' i : M) := by
        conv_lhs => rw [← b'.sum_repr x]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hab' i, smul_smul, show b'.repr x i = a i * c i from hc i, mul_comm]
      rw [hsum]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (c i) (ab' i).2
    · intro hx i
      have hval : x = ∑ j, (ab'.repr ⟨x, hx⟩ j * a j) • b' j := by
        have hv := congrArg (LinearMap.range f).subtype (ab'.sum_repr ⟨x, hx⟩).symm
        rw [map_sum] at hv
        simpa only [Submodule.subtype_apply, map_smul, hab', smul_smul] using hv
      refine ⟨ab'.repr ⟨x, hx⟩ i, ?_⟩
      change (Finsupp.lapply (R := R) i) (b'.repr x) = a i * ab'.repr ⟨x, hx⟩ i
      conv_lhs => rw [hval]
      rw [map_sum, map_sum, Finset.sum_eq_single i]
      · simp [Finsupp.lapply_apply, map_smul, Module.Basis.repr_self, mul_comm]
      · intro j _ hji; simp [Finsupp.lapply_apply, map_smul, Module.Basis.repr_self, hji]
      · simp
  have hlen_quot : Module.length R (M ⧸ LinearMap.range f) =
      ∑ i : Fin (Module.finrank R M), IsDiscreteValuationRing.addVal R (a i) := by
    have heq := (Ψ.quotKerEquivOfSurjective hΨ_surj).length_eq
    rw [hΨ_ker, Module.length_pi_of_fintype] at heq
    rw [heq]; exact Finset.sum_congr rfl fun i _ ↦ length_quot_span_eq_addVal (a i)
  let e : M ≃ₗ[R] M := b'.equiv (ab'.map (LinearEquiv.ofInjective f hf).symm) (Equiv.refl _)
  have hcomp_mat : LinearMap.toMatrix b' b' (f.comp e.toLinearMap) = Matrix.diagonal a := by
    ext i j
    have hfej : f (e.toLinearMap (b' j)) = a j • b' j := by
      have hej : e.toLinearMap (b' j) = (LinearEquiv.ofInjective f hf).symm (ab' j) := by simp [e]
      rw [hej]
      exact (congrArg Subtype.val ((LinearEquiv.ofInjective f hf).apply_symm_apply (ab' j))).trans
        (hab' j)
    rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, hfej, map_smul, Finsupp.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hdet_mul : f.det * e.toLinearMap.det = ∏ i, a i := by
    rw [← LinearMap.det_comp, ← LinearMap.det_toMatrix b', hcomp_mat, Matrix.det_diagonal]
  obtain ⟨u, hu⟩ : IsUnit e.toLinearMap.det :=
    LinearMap.isUnit_det e.toLinearMap ⟨⟨e.toLinearMap, e.symm.toLinearMap,
      by ext x; simp, by ext x; simp⟩, rfl⟩
  rw [hlen_quot, ← addVal_finset_prod, ← hdet_mul, AddValuation.map_mul, ← hu,
    IsDiscreteValuationRing.addVal_eq_zero_of_unit u, add_zero]

/-- **Mod-`a` kernel length bound** via the Snake Lemma connecting injection. -/
theorem length_ker_mod_le_length_coker {a : R} (ha : ∀ y : M, a • y = 0 → y = 0)
    {f : M →ₗ[R] M} (hf : Function.Injective f) :
    let N := LinearMap.range (LinearMap.lsmul R M a)
    let fbar : (M ⧸ N) →ₗ[R] (M ⧸ N) :=
      Submodule.mapQ N N f (fun _ ⟨y, hy⟩ ↦ ⟨f y, by simp [← hy]⟩)
    Module.length R (LinearMap.ker fbar) ≤ Module.length R (M ⧸ LinearMap.range f) := by
  intro N fbar
  have hlift : ∀ z : LinearMap.ker fbar, ∃ x y : M, N.mkQ x = z.1 ∧ a • y = f x := fun z ↦ by
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective N z.1
    have hfx : N.mkQ (f x) = 0 := by change fbar (N.mkQ x) = 0; rw [hx]; exact z.2
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hfx
    rcases hfx with ⟨y, hy⟩; exact ⟨x, y, hx, hy⟩
  have hwd : ∀ {x₁ x₂ y₁ y₂ : M}, N.mkQ x₁ = N.mkQ x₂ → a • y₁ = f x₁ → a • y₂ = f x₂ →
      (LinearMap.range f).mkQ y₁ = (LinearMap.range f).mkQ y₂ := by
    intro x₁ x₂ y₁ y₂ hq h1 h2
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hq
    rcases hq with ⟨w, hw⟩
    have hsub : a • (y₁ - y₂ - f w) = 0 := by
      rw [smul_sub, smul_sub, h1, h2, ← map_smul, ← map_sub, ← map_sub,
        show a • w = x₁ - x₂ from hw, sub_self, map_zero]
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact ⟨w, (sub_eq_zero.mp (ha _ hsub)).symm⟩
  let δfun : LinearMap.ker fbar → M ⧸ LinearMap.range f :=
    fun z ↦ (LinearMap.range f).mkQ (hlift z).choose_spec.choose
  have hδ_eq : ∀ (z : LinearMap.ker fbar) (x y : M),
      N.mkQ x = z.1 → a • y = f x → δfun z = (LinearMap.range f).mkQ y := fun z x y hq hy ↦
    hwd ((hlift z).choose_spec.choose_spec.1.trans hq.symm)
      (hlift z).choose_spec.choose_spec.2 hy
  let δ : LinearMap.ker fbar →ₗ[R] M ⧸ LinearMap.range f :=
    { toFun := δfun
      map_add' := fun z₁ z₂ ↦ by
        obtain ⟨x₁, y₁, hq₁, hy₁⟩ := hlift z₁; obtain ⟨x₂, y₂, hq₂, hy₂⟩ := hlift z₂
        rw [hδ_eq z₁ x₁ y₁ hq₁ hy₁, hδ_eq z₂ x₂ y₂ hq₂ hy₂, ← map_add]
        exact hδ_eq (z₁ + z₂) (x₁ + x₂) (y₁ + y₂) (by rw [map_add, hq₁, hq₂]; rfl)
          (by rw [smul_add, map_add, hy₁, hy₂])
      map_smul' := fun r z ↦ by
        obtain ⟨x, y, hq, hy⟩ := hlift z
        rw [RingHom.id_apply, hδ_eq z x y hq hy, ← map_smul]
        exact hδ_eq (r • z) (r • x) (r • y) (by rw [map_smul, hq]; rfl)
          (by rw [smul_comm, hy, map_smul]) }
  refine Module.length_le_of_injective δ fun z₁ z₂ heq ↦ Subtype.ext ?_
  obtain ⟨x₁, y₁, hq₁, hy₁⟩ := hlift z₁; obtain ⟨x₂, y₂, hq₂, hy₂⟩ := hlift z₂
  have hmk : (LinearMap.range f).mkQ y₁ = (LinearMap.range f).mkQ y₂ := by
    rw [← hδ_eq z₁ x₁ y₁ hq₁ hy₁, ← hδ_eq z₂ x₂ y₂ hq₂ hy₂]; exact heq
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hmk
  rcases hmk with ⟨w, hw⟩
  have hfx : f (x₁ - x₂) = f (a • w) := by
    rw [map_sub, map_smul, ← hy₁, ← hy₂, ← smul_sub, ← hw]
  rw [← hq₁, ← hq₂, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact ⟨w, (hf hfx).symm⟩

/-- **Fontaine--Laffaille integral `H^1_f` length bound**: for a strongly divisible
Fontaine--Laffaille module `F` of Hodge--Tate weights in `[0, p - 2]` on a finite free DVR module
`M` with `(p : R) ≠ 0`, `p`-saturated filtration, and `H^0(F) = ⊥`,
`length(flH1f F) = addVal R (flH1fEnd F hfil0).det < ⊤` and every mod-`p^n` reduction `F_n`
satisfies `length(flH1f F_n) = length(flH0 F_n) ≤ addVal R (flH1fEnd F hfil0).det`. -/
theorem fontaineLaffaille_H1f_length_bound [IsDomain R] [IsDiscreteValuationRing R]
    [Module.Free R M] [Module.Finite R M] {p : ℕ} (hp : (p : R) ≠ 0)
    {F : FontaineLaffailleModule R M (RingHom.id R)}
    (hFL : IsFontaineLaffaille p F) (hsat : IsSaturatedFiltration (p : R) F)
    (hH0 : flH0 F = ⊥) :
    let dEnd := flH1fEnd F hFL.2.2.1
    Module.length R (flH1f F) = IsDiscreteValuationRing.addVal R dEnd.det ∧
    Module.length R (flH1f F) ≠ ⊤ ∧
    ∀ n : ℕ,
      let Fn := flModQuotDatum F ((p : R) ^ n) (isSaturatedFiltration_pow hsat n)
      Module.length R (flH1f Fn) = Module.length R (flH0 Fn) ∧
      Module.length R (flH1f Fn) ≤ IsDiscreteValuationRing.addVal R dEnd.det := by
  intro dEnd
  have hfil0 : F.fil 0 = ⊤ := hFL.2.2.1
  let eTop : F.fil 0 ≃ₗ[R] M := LinearEquiv.ofTop (F.fil 0) hfil0
  have hrange : LinearMap.range dEnd = LinearMap.range (flH1fMap F) := by
    change LinearMap.range ((flH1fMap F).comp eTop.symm.toLinearMap) = _
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  have hdEnd_inj : Function.Injective dEnd := by
    rw [← LinearMap.ker_eq_bot]
    change LinearMap.ker ((flH1fMap F).comp eTop.symm.toLinearMap) = ⊥
    rw [LinearMap.ker_comp, show LinearMap.ker (flH1fMap F) = ⊥ from hH0, Submodule.comap_bot,
      LinearMap.ker_eq_bot.mpr eTop.symm.injective]
  have hlenF : Module.length R (flH1f F) = IsDiscreteValuationRing.addVal R dEnd.det := by
    rw [(Submodule.quotEquivOfEq _ _ hrange.symm).length_eq]
    exact length_quot_range_eq_addVal_det hdEnd_inj
  have hdet_ne : dEnd.det ≠ 0 := fun h0 ↦ by
    have hlt := LinearMap.bot_lt_ker_of_det_eq_zero h0
    rw [LinearMap.ker_eq_bot.mpr hdEnd_inj] at hlt; exact lt_irrefl ⊥ hlt
  refine ⟨hlenF, hlenF ▸ IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hdet_ne, fun n ↦ ?_⟩
  intro Fn
  have hFn := isFontaineLaffaille_flModQuotDatum hFL (isSaturatedFiltration_pow hsat n)
  let Nn := LinearMap.range (LinearMap.lsmul R M ((p : R) ^ n))
  have hMn_fin : Module.length R (M ⧸ Nn) ≠ ⊤ := by
    rw [length_mod_scalar_free ((p : R) ^ n)]
    exact WithTop.mul_ne_top WithTop.coe_ne_top
      (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr (pow_ne_zero n hp))
  have hq0 : Module.length R ((M ⧸ Nn) ⧸ Fn.fil 0) = 0 := by
    rw [hFn.2.2.1]; exact Module.length_eq_zero
  have hEq : Module.length R (flH1f Fn) = Module.length R (flH0 Fn) := by
    rw [flH1f_length_eq_of_finiteLength Fn hMn_fin, hq0, add_zero]
  refine ⟨hEq, ?_⟩; rw [hEq]
  let fbar : (M ⧸ Nn) →ₗ[R] (M ⧸ Nn) :=
    Submodule.mapQ Nn Nn dEnd (fun _ ⟨y, hy⟩ ↦ ⟨dEnd y, by simp [← hy]⟩)
  have heval : ∀ (x : M) (hx0 : x ∈ F.fil 0),
      fbar (Nn.mkQ x) = flH1fMap Fn ⟨Nn.mkQ x, ⟨x, hx0, rfl⟩⟩ := fun x hx0 ↦ by
    change Nn.mkQ (dEnd x) = Fn.phiDiv 0 ⟨Nn.mkQ x, ⟨x, hx0, rfl⟩⟩ - Nn.mkQ x
    rw [flModQuotDatum_phiDiv_apply F ((p : R) ^ n) (isSaturatedFiltration_pow hsat n) 0 x hx0,
      ← map_sub]; rfl
  let eTopn : Fn.fil 0 ≃ₗ[R] (M ⧸ Nn) := LinearEquiv.ofTop (Fn.fil 0) hFn.2.2.1
  have hequiv_ker : flH0 Fn ≃ₗ[R] LinearMap.ker fbar :=
    LinearEquiv.ofBijective
      ((eTopn.toLinearMap.comp (flH0 Fn).subtype).codRestrict (LinearMap.ker fbar) (by
        rintro ⟨⟨z, hz⟩, hker⟩; obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Nn z
        have hx0 : x ∈ F.fil 0 := by rw [hfil0]; trivial
        rw [LinearMap.mem_ker]; change fbar (Nn.mkQ x) = 0; rw [heval x hx0]; exact hker))
      ⟨fun a b hab ↦ Subtype.ext (eTopn.injective
          (congrArg (fun x : LinearMap.ker fbar ↦ x.1) hab)), by
        rintro ⟨z, hz⟩; obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Nn z
        have hx0 : x ∈ F.fil 0 := by rw [hfil0]; trivial
        have hfl : flH1fMap Fn ⟨Nn.mkQ x, ⟨x, hx0, rfl⟩⟩ = 0 := by rw [← heval x hx0]; exact hz
        exact ⟨⟨⟨Nn.mkQ x, ⟨x, hx0, rfl⟩⟩, hfl⟩, Subtype.ext rfl⟩⟩
  have ha_inj : ∀ y : M, (p : R) ^ n • y = 0 → y = 0 := fun y hy ↦
    (smul_eq_zero.mp hy).resolve_left (pow_ne_zero n hp)
  rw [hequiv_ker.length_eq, ← hlenF, (Submodule.quotEquivOfEq _ _ hrange.symm).length_eq]
  exact length_ker_mod_le_length_coker ha_inj hdEnd_inj

/-- **Shifted Fontaine--Laffaille mod-`p^n` length formula**: when `M / Fil^0 M ≃ R^{d⁻}` and `F`
is `p`-saturated, `length(flH1f F_n) = length(flH0 F_n) + d⁻ * (n * addVal R p)`. -/
theorem fontaineLaffailleShift_H1f_length_eq [IsDomain R] [IsDiscreteValuationRing R]
    [Module.Free R M] [Module.Finite R M] {p : ℕ} (hp : (p : R) ≠ 0)
    {F : FontaineLaffailleModule R M (RingHom.id R)} (hsat : IsSaturatedFiltration (p : R) F)
    {dMinus : ℕ} (eNeg : (M ⧸ F.fil 0) ≃ₗ[R] (Fin dMinus → R)) (n : ℕ) :
    let Fn := flModQuotDatum F ((p : R) ^ n) (isSaturatedFiltration_pow hsat n)
    Module.length R (flH1f Fn) =
      Module.length R (flH0 Fn) +
        (dMinus : ℕ∞) * ((n : ℕ∞) * IsDiscreteValuationRing.addVal R (p : R)) := by
  intro Fn
  let Nn := LinearMap.range (LinearMap.lsmul R M ((p : R) ^ n))
  have hMn_fin : Module.length R (M ⧸ Nn) ≠ ⊤ := by
    rw [length_mod_scalar_free ((p : R) ^ n)]
    exact WithTop.mul_ne_top WithTop.coe_ne_top
      (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr (pow_ne_zero n hp))
  rw [flH1f_length_eq_of_finiteLength Fn hMn_fin]; congr 1
  let Ψ : (M ⧸ Nn) →ₗ[R] Fin dMinus → (R ⧸ Ideal.span {(p : R) ^ n}) :=
    Nn.liftQ (LinearMap.pi fun i ↦ (Ideal.span {(p : R) ^ n}).mkQ.comp
        ((LinearMap.proj i).comp (eNeg.toLinearMap.comp (F.fil 0).mkQ)))
      (by
        rintro _ ⟨y, rfl⟩; ext i
        simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
          LinearMap.lsmul_apply, map_smul, Submodule.mkQ_apply, Pi.zero_apply]
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
        exact ⟨eNeg ((F.fil 0).mkQ y) i, rfl⟩)
  have hΨ_surj : Function.Surjective Ψ := fun z ↦ by
    choose r hr using fun i ↦ Ideal.Quotient.mk_surjective (z i)
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (F.fil 0) (eNeg.symm r)
    exact ⟨Nn.mkQ x, funext fun i ↦ by simp [Ψ, hx, hr i]⟩
  have hΨ_ker : LinearMap.ker Ψ = Fn.fil 0 := by
    ext q; obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Nn q
    simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, Ψ, Submodule.liftQ_apply,
      LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    change (∀ i, (p : R) ^ n ∣ eNeg ((F.fil 0).mkQ x) i) ↔ Nn.mkQ x ∈ (F.fil 0).map Nn.mkQ
    constructor
    · intro hdiv; choose c hc using hdiv
      obtain ⟨y, hy⟩ := Submodule.mkQ_surjective (F.fil 0) (eNeg.symm c)
      have hdiff : x - (p : R) ^ n • y ∈ F.fil 0 := by
        rw [← Submodule.Quotient.mk_eq_zero]; apply eNeg.injective; ext i
        rw [map_zero, Pi.zero_apply, ← Submodule.mkQ_apply, map_sub, map_smul, map_sub, map_smul,
          Pi.sub_apply, Pi.smul_apply, hy, LinearEquiv.apply_symm_apply, hc i, smul_eq_mul,
          sub_self]
      refine ⟨x - (p : R) ^ n • y, hdiff, ?_⟩
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      exact ⟨-y, by simp [sub_eq_add_neg]⟩
    · rintro ⟨u, hu, huq⟩ i
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at huq
      rcases huq with ⟨y, hy⟩
      have hxy : x = u - (p : R) ^ n • y := eq_sub_of_add_eq (by
        have h : (p : R) ^ n • y = u - x := hy; rw [h]; abel)
      have hu0 : (F.fil 0).mkQ u = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hu
      refine ⟨-eNeg ((F.fil 0).mkQ y) i, ?_⟩
      rw [hxy, map_sub, hu0, zero_sub, map_neg, map_smul, map_smul, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul]; ring
  have heq := (Ψ.quotKerEquivOfSurjective hΨ_surj).length_eq
  rw [hΨ_ker, Module.length_pi_of_fintype] at heq
  rw [heq, Finset.sum_congr rfl fun _ _ ↦ length_quot_span_eq_addVal ((p : R) ^ n),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    AddValuation.map_pow, nsmul_eq_mul]

end H1fBounds

/-! ### 3. Congruence modules, Ribet gluing, and Frobenius-$\mathrm{Ext}^1$ length bounds -/

section CongruenceModules

/-- Pure data of an integral lattice `M ≤ V₁ × V₂` equipped with endomorphisms `φ₁, φ₂`. -/
structure CongruenceLattice (R V₁ V₂ : Type*) [CommRing R]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂] where
  /-- Endomorphism on the first factor `V₁`. -/
  phi1 : V₁ →ₗ[R] V₁
  /-- Endomorphism on the second factor `V₂`. -/
  phi2 : V₂ →ₗ[R] V₂
  /-- Ambient integral lattice `M ≤ V₁ × V₂`. -/
  lattice : Submodule R (V₁ × V₂)

variable {R V₁ V₂ N₁ N₂ : Type*} [CommRing R]
  [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
  [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]

/-- Left sublattice `L₁ = {x ∈ V₁ | (x, 0) ∈ M}`. -/
@[expose] def leftSublattice (C : CongruenceLattice R V₁ V₂) : Submodule R V₁ :=
  C.lattice.comap (LinearMap.inl R V₁ V₂)

/-- Right sublattice `L₂ = {y ∈ V₂ | (0, y) ∈ M}`. -/
@[expose] def rightSublattice (C : CongruenceLattice R V₁ V₂) : Submodule R V₂ :=
  C.lattice.comap (LinearMap.inr R V₁ V₂)

/-- Left projection `P₁ = pr₁(M) ≤ V₁`. -/
@[expose] def leftProj (C : CongruenceLattice R V₁ V₂) : Submodule R V₁ :=
  C.lattice.map (LinearMap.fst R V₁ V₂)

/-- Right projection `P₂ = pr₂(M) ≤ V₂`. -/
@[expose] def rightProj (C : CongruenceLattice R V₁ V₂) : Submodule R V₂ :=
  C.lattice.map (LinearMap.snd R V₁ V₂)

/-- Split sublattice `(L₁ × 0) ⊔ (0 × L₂) ≤ M`. -/
@[expose] def splitSublattice (C : CongruenceLattice R V₁ V₂) : Submodule R C.lattice :=
  ((leftSublattice C).map (LinearMap.inl R V₁ V₂) ⊔
    (rightSublattice C).map (LinearMap.inr R V₁ V₂)).comap C.lattice.subtype

/-- The **congruence module** `M / (L₁ ⊕ L₂)`. -/
abbrev congruenceModule (C : CongruenceLattice R V₁ V₂) : Type _ :=
  C.lattice ⧸ splitSublattice C

/-- Standalone predicate asserting that `C.lattice` is stable under `(φ₁, φ₂)`. -/
@[expose] def IsFrobStableCongruence (C : CongruenceLattice R V₁ V₂) : Prop :=
  ∀ v ∈ C.lattice, (C.phi1 v.1, C.phi2 v.2) ∈ C.lattice

/-- Restricted endomorphism `φ₁|_{L₁}` for a `φ`-stable congruence lattice. -/
@[expose] def leftSublatticePhi {C : CongruenceLattice R V₁ V₂} (hC : IsFrobStableCongruence C) :
    leftSublattice C →ₗ[R] leftSublattice C :=
  C.phi1.restrict (fun x hx ↦ by simpa [leftSublattice] using hC (x, 0) hx)

/-- Restricted endomorphism `φ₂|_{L₂}` for a `φ`-stable congruence lattice. -/
@[expose] def rightSublatticePhi {C : CongruenceLattice R V₁ V₂} (hC : IsFrobStableCongruence C) :
    rightSublattice C →ₗ[R] rightSublattice C :=
  C.phi2.restrict (fun y hy ↦ by simpa [rightSublattice] using hC (0, y) hy)

/-- Restricted endomorphism `φ₁|_{P₁}` for a `φ`-stable congruence lattice. -/
@[expose] def leftProjPhi {C : CongruenceLattice R V₁ V₂} (hC : IsFrobStableCongruence C) :
    leftProj C →ₗ[R] leftProj C :=
  C.phi1.restrict (fun _ ⟨v, hv, h⟩ ↦ ⟨(C.phi1 v.1, C.phi2 v.2), hC v hv, congrArg C.phi1 h⟩)

/-- Restricted endomorphism `φ₂|_{P₂}` for a `φ`-stable congruence lattice. -/
@[expose] def rightProjPhi {C : CongruenceLattice R V₁ V₂} (hC : IsFrobStableCongruence C) :
    rightProj C →ₗ[R] rightProj C :=
  C.phi2.restrict (fun _ ⟨v, hv, h⟩ ↦ ⟨(C.phi1 v.1, C.phi2 v.2), hC v hv, congrArg C.phi2 h⟩)

/-- Restriction map `Hom_R(P₂, L₁) →ₗ[R] Hom_R(L₂, L₁)` along `L₂ ⊆ P₂`. -/
@[expose] def congruenceHomRes (C : CongruenceLattice R V₁ V₂) :
    (rightProj C →ₗ[R] leftSublattice C) →ₗ[R] (rightSublattice C →ₗ[R] leftSublattice C) :=
  LinearMap.lcomp R (leftSublattice C) (Submodule.inclusion (fun y hy ↦ ⟨(0, y), hy, rfl⟩))

/-- Wiles's ring-theoretic congruence module `R ⧸ π(Ann_T(ker π))`. -/
abbrev ringCongruenceModule {T : Type*} [CommRing T] [Algebra R T] (π : T →ₐ[R] R) : Type _ :=
  R ⧸ Ideal.map π.toRingHom (Submodule.annihilator (RingHom.ker π.toRingHom))

/-- **Ribet gluing isomorphism (left)**: `congruenceModule C ≃ₗ[R] P₁ / L₁`. -/
@[expose] noncomputable def congruenceModuleEquivLeft (C : CongruenceLattice R V₁ V₂) :
    congruenceModule C ≃ₗ[R] leftProj C ⧸ (leftSublattice C).submoduleOf (leftProj C) :=
  let ψ : C.lattice →ₗ[R] leftProj C ⧸ (leftSublattice C).submoduleOf (leftProj C) :=
    ((leftSublattice C).submoduleOf (leftProj C)).mkQ.comp
      ((LinearMap.fst R V₁ V₂).submoduleMap C.lattice)
  have hsurj : Function.Surjective ψ := fun z ↦ by
    obtain ⟨⟨x, ⟨v, hv, rfl⟩⟩, rfl⟩ := Submodule.mkQ_surjective _ z; exact ⟨⟨v, hv⟩, rfl⟩
  have hker : LinearMap.ker ψ = splitSublattice C := by
    ext ⟨⟨x, y⟩, hxy⟩
    have hmemL : ⟨(x, y), hxy⟩ ∈ LinearMap.ker ψ ↔ (x, (0 : V₂)) ∈ C.lattice := by
      rw [LinearMap.mem_ker]; change ((leftSublattice C).submoduleOf (leftProj C)).mkQ
        ⟨x, ⟨(x, y), hxy, rfl⟩⟩ = 0 ↔ _
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; rfl
    rw [hmemL]
    simp only [splitSublattice, Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_sup,
      Submodule.mem_map, leftSublattice, rightSublattice]
    exact ⟨fun hx0 ↦ ⟨(x, 0), ⟨x, hx0, rfl⟩, (0, y),
        ⟨y, by simpa using C.lattice.sub_mem hxy hx0, rfl⟩, by simp⟩,
      fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, _, rfl⟩, heq⟩ ↦
        (by simpa using congrArg Prod.fst heq : a = x) ▸ ha⟩
  (Submodule.quotEquivOfEq _ _ hker.symm).trans (ψ.quotKerEquivOfSurjective hsurj)

/-- **Ribet gluing isomorphism (right)**: `congruenceModule C ≃ₗ[R] P₂ / L₂`. -/
@[expose] noncomputable def congruenceModuleEquivRight (C : CongruenceLattice R V₁ V₂) :
    congruenceModule C ≃ₗ[R] rightProj C ⧸ (rightSublattice C).submoduleOf (rightProj C) :=
  let ψ : C.lattice →ₗ[R] rightProj C ⧸ (rightSublattice C).submoduleOf (rightProj C) :=
    ((rightSublattice C).submoduleOf (rightProj C)).mkQ.comp
      ((LinearMap.snd R V₁ V₂).submoduleMap C.lattice)
  have hsurj : Function.Surjective ψ := fun z ↦ by
    obtain ⟨⟨y, ⟨v, hv, rfl⟩⟩, rfl⟩ := Submodule.mkQ_surjective _ z; exact ⟨⟨v, hv⟩, rfl⟩
  have hker : LinearMap.ker ψ = splitSublattice C := by
    ext ⟨⟨x, y⟩, hxy⟩
    have hmemR : ⟨(x, y), hxy⟩ ∈ LinearMap.ker ψ ↔ ((0 : V₁), y) ∈ C.lattice := by
      rw [LinearMap.mem_ker]; change ((rightSublattice C).submoduleOf (rightProj C)).mkQ
        ⟨y, ⟨(x, y), hxy, rfl⟩⟩ = 0 ↔ _
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; rfl
    rw [hmemR]
    simp only [splitSublattice, Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_sup,
      Submodule.mem_map, leftSublattice, rightSublattice]
    exact ⟨fun hy0 ↦ ⟨(x, 0), ⟨x, by simpa using C.lattice.sub_mem hxy hy0, rfl⟩,
        (0, y), ⟨y, hy0, rfl⟩, by simp⟩,
      fun ⟨_, ⟨a, _, rfl⟩, _, ⟨b, hb, rfl⟩, heq⟩ ↦
        (by simpa using congrArg Prod.snd heq : b = y) ▸ hb⟩
  (Submodule.quotEquivOfEq _ _ hker.symm).trans (ψ.quotKerEquivOfSurjective hsurj)

/-- The **Ribet gluing isomorphism** `θ_C : P₂ / L₂ ≃ₗ[R] P₁ / L₁`. -/
@[expose] noncomputable def gluingEquiv (C : CongruenceLattice R V₁ V₂) :
    (rightProj C ⧸ (rightSublattice C).submoduleOf (rightProj C)) ≃ₗ[R]
      (leftProj C ⧸ (leftSublattice C).submoduleOf (leftProj C)) :=
  (congruenceModuleEquivRight C).symm.trans (congruenceModuleEquivLeft C)

private lemma gluingEquiv_apply_of_mem (C : CongruenceLattice R V₁ V₂)
    {x : V₁} {y : V₂} (hxy : (x, y) ∈ C.lattice) :
    gluingEquiv C (((rightSublattice C).submoduleOf (rightProj C)).mkQ ⟨y, ⟨(x, y), hxy, rfl⟩⟩) =
      ((leftSublattice C).submoduleOf (leftProj C)).mkQ ⟨x, ⟨(x, y), hxy, rfl⟩⟩ := by
  have hR : congruenceModuleEquivRight C ((splitSublattice C).mkQ ⟨(x, y), hxy⟩) =
      ((rightSublattice C).submoduleOf (rightProj C)).mkQ ⟨y, ⟨(x, y), hxy, rfl⟩⟩ := rfl
  have hL : congruenceModuleEquivLeft C ((splitSublattice C).mkQ ⟨(x, y), hxy⟩) =
      ((leftSublattice C).submoduleOf (leftProj C)).mkQ ⟨x, ⟨(x, y), hxy, rfl⟩⟩ := rfl
  rw [gluingEquiv, LinearEquiv.trans_apply, ← hR, LinearEquiv.symm_apply_apply, hL]

/-- Under `IsFrobStableCongruence C`, `gluingEquiv C` intertwines `φ̄₂` and `φ̄₁`. -/
theorem gluingEquiv_frob_comm {C : CongruenceLattice R V₁ V₂}
    (hC : IsFrobStableCongruence C) :
    let φbar₁ := Submodule.mapQ ((leftSublattice C).submoduleOf (leftProj C))
      ((leftSublattice C).submoduleOf (leftProj C)) (leftProjPhi hC) (fun x hx ↦ by
        change (C.phi1 x.1, (0 : V₂)) ∈ C.lattice; simpa only [map_zero] using hC (x.1, 0) hx)
    let φbar₂ := Submodule.mapQ ((rightSublattice C).submoduleOf (rightProj C))
      ((rightSublattice C).submoduleOf (rightProj C)) (rightProjPhi hC) (fun y hy ↦ by
        change ((0 : V₁), C.phi2 y.1) ∈ C.lattice; simpa only [map_zero] using hC (0, y.1) hy)
    ∀ z, gluingEquiv C (φbar₂ z) = φbar₁ (gluingEquiv C z) := by
  intro φbar₁ φbar₂ z
  obtain ⟨⟨y, ⟨⟨x, y'⟩, hxy, hy⟩⟩, rfl⟩ := Submodule.mkQ_surjective _ z
  dsimp only [LinearMap.snd_apply] at hy; subst hy
  rw [show φbar₂ (((rightSublattice C).submoduleOf (rightProj C)).mkQ ⟨y', ⟨(x, y'), hxy, rfl⟩⟩) =
      ((rightSublattice C).submoduleOf (rightProj C)).mkQ
        ⟨C.phi2 y', ⟨(C.phi1 x, C.phi2 y'), hC (x, y') hxy, rfl⟩⟩ from rfl,
    gluingEquiv_apply_of_mem C (hC (x, y') hxy), gluingEquiv_apply_of_mem C hxy]; rfl

/-- The Frobenius commutator `Δ : Hom_R(N₂, N₁) → Hom_R(N₂, N₁)`, `h ↦ φ₁ ∘ h - h ∘ φ₂`. -/
@[expose] def homFrobComm (φ₁ : N₁ →ₗ[R] N₁) (φ₂ : N₂ →ₗ[R] N₂) :
    (N₂ →ₗ[R] N₁) →ₗ[R] (N₂ →ₗ[R] N₁) where
  toFun h := φ₁.comp h - h.comp φ₂
  map_add' _ _ := by ext x; simp [map_add]; abel
  map_smul' _ _ := by ext x; simp [smul_sub]

/-- Kernel `H^0_Hom(φ₁, φ₂) = ker(Δ)`. -/
@[expose] def homFLH0 (φ₁ : N₁ →ₗ[R] N₁) (φ₂ : N₂ →ₗ[R] N₂) : Submodule R (N₂ →ₗ[R] N₁) :=
  LinearMap.ker (homFrobComm φ₁ φ₂)

/-- Cokernel `H^1_{f,Hom}(φ₁, φ₂) = Hom_R(N₂, N₁) / range(Δ)`. -/
abbrev homFLH1f (φ₁ : N₁ →ₗ[R] N₁) (φ₂ : N₂ →ₗ[R] N₂) : Type _ :=
  (N₂ →ₗ[R] N₁) ⧸ LinearMap.range (homFrobComm φ₁ φ₂)

/-- **Annihilator bound via the Snake Lemma**:
`length(R / Ann_R(congruenceModule C)) ≤ length(homFLH1f φL₁ φP₂)`. -/
theorem homFLH1f_annihilator_length_le {C : CongruenceLattice R V₁ V₂}
    (hC : IsFrobStableCongruence C) [Module.Projective R (rightProj C)]
    (hdisj : homFLH0 (leftProjPhi hC) (rightProjPhi hC) = ⊥) :
    Module.length R (R ⧸ Module.annihilator R (congruenceModule C)) ≤
      Module.length R (homFLH1f (leftSublatticePhi hC) (rightProjPhi hC)) := by
  let φL₁ := leftSublatticePhi hC
  let φP₁ := leftProjPhi hC
  let φP₂ := rightProjPhi hC
  let S₁ := (leftSublattice C).submoduleOf (leftProj C)
  let q₁ : leftProj C →ₗ[R] (leftProj C ⧸ S₁) := S₁.mkQ
  let ι₁ : leftSublattice C →ₗ[R] leftProj C :=
    Submodule.inclusion (fun x hx ↦ ⟨(x, 0), hx, rfl⟩)
  let φbar₁ := Submodule.mapQ S₁ S₁ φP₁ (fun x hx ↦ by
    change (C.phi1 x.1, (0 : V₂)) ∈ C.lattice; simpa only [map_zero] using hC (x.1, 0) hx)
  have hι₁_frob : ∀ x : leftSublattice C, φP₁ (ι₁ x) = ι₁ (φL₁ x) := fun _ ↦ rfl
  have hlift : ∀ g : homFLH0 φbar₁ φP₂,
      ∃ (gt : rightProj C →ₗ[R] leftProj C) (h : rightProj C →ₗ[R] leftSublattice C),
        q₁.comp gt = g.1 ∧ ι₁.comp h = φP₁.comp gt - gt.comp φP₂ := fun g ↦ by
    obtain ⟨gt, hgt⟩ := Module.projective_lifting_property q₁ g.1 (Submodule.mkQ_surjective S₁)
    have hmem : ∀ y : rightProj C, (φP₁ (gt y) - gt (φP₂ y)).1 ∈ leftSublattice C := fun y ↦ by
      have hq : q₁ (φP₁ (gt y) - gt (φP₂ y)) = 0 := by
        rw [map_sub, show q₁ (φP₁ (gt y)) = φbar₁ (q₁ (gt y)) from rfl,
          show q₁ (gt y) = g.1 y from LinearMap.congr_fun hgt y,
          show q₁ (gt (φP₂ y)) = g.1 (φP₂ y) from LinearMap.congr_fun hgt (φP₂ y)]
        exact LinearMap.congr_fun g.2 y
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq; exact hq
    exact ⟨gt, { toFun := fun y ↦ ⟨(φP₁ (gt y) - gt (φP₂ y)).1, hmem y⟩
                 map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add]; abel)
                 map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_sub]) }, hgt, by ext y; rfl⟩
  have hwd : ∀ {g₁ g₂ : homFLH0 φbar₁ φP₂} {gt₁ gt₂ : rightProj C →ₗ[R] leftProj C}
      {h₁ h₂ : rightProj C →ₗ[R] leftSublattice C},
      g₁ = g₂ → q₁.comp gt₁ = g₁.1 → q₁.comp gt₂ = g₂.1 →
      ι₁.comp h₁ = φP₁.comp gt₁ - gt₁.comp φP₂ → ι₁.comp h₂ = φP₁.comp gt₂ - gt₂.comp φP₂ →
      (LinearMap.range (homFrobComm φL₁ φP₂)).mkQ h₁ =
        (LinearMap.range (homFrobComm φL₁ φP₂)).mkQ h₂ := by
    intro g₁ g₂ gt₁ gt₂ h₁ h₂ hg hgt₁ hgt₂ hh₁ hh₂
    have hdiff_mem : ∀ y : rightProj C, (gt₁ y - gt₂ y).1 ∈ leftSublattice C := fun y ↦ by
      have hq : q₁ (gt₁ y - gt₂ y) = 0 := by
        rw [map_sub, show q₁ (gt₁ y) = g₁.1 y from LinearMap.congr_fun hgt₁ y,
          show q₁ (gt₂ y) = g₂.1 y from LinearMap.congr_fun hgt₂ y, hg, sub_self]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq; exact hq
    let d : rightProj C →ₗ[R] leftSublattice C :=
      { toFun := fun y ↦ ⟨(gt₁ y - gt₂ y).1, hdiff_mem y⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add]; abel)
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_sub]) }
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine ⟨d, ?_⟩; ext y
    exact (congrArg (fun f : rightProj C →ₗ[R] leftProj C ↦ (f y).1)
      (show ι₁.comp (h₁ - h₂) = ι₁.comp (homFrobComm φL₁ φP₂ d) by
        rw [LinearMap.comp_sub, hh₁, hh₂]; ext z
        change C.phi1 (gt₁ z).1 - (gt₁ (φP₂ z)).1 - (C.phi1 (gt₂ z).1 - (gt₂ (φP₂ z)).1) =
          C.phi1 ((gt₁ z).1 - (gt₂ z).1) - ((gt₁ (φP₂ z)).1 - (gt₂ (φP₂ z)).1)
        rw [map_sub]; abel)).symm
  let δfun : homFLH0 φbar₁ φP₂ → homFLH1f φL₁ φP₂ :=
    fun g ↦ (LinearMap.range (homFrobComm φL₁ φP₂)).mkQ (hlift g).choose_spec.choose
  have hδ_eq : ∀ (g : homFLH0 φbar₁ φP₂) (gt : rightProj C →ₗ[R] leftProj C)
      (h : rightProj C →ₗ[R] leftSublattice C),
      q₁.comp gt = g.1 → ι₁.comp h = φP₁.comp gt - gt.comp φP₂ →
      δfun g = (LinearMap.range (homFrobComm φL₁ φP₂)).mkQ h := fun g gt h hgt hh ↦
    hwd rfl (hlift g).choose_spec.choose_spec.1 hgt (hlift g).choose_spec.choose_spec.2 hh
  let δ : homFLH0 φbar₁ φP₂ →ₗ[R] homFLH1f φL₁ φP₂ :=
    { toFun := δfun
      map_add' := fun g₁ g₂ ↦ by
        obtain ⟨gt₁, h₁, hgt₁, hh₁⟩ := hlift g₁; obtain ⟨gt₂, h₂, hgt₂, hh₂⟩ := hlift g₂
        rw [hδ_eq g₁ gt₁ h₁ hgt₁ hh₁, hδ_eq g₂ gt₂ h₂ hgt₂ hh₂, ← map_add]
        exact hδ_eq (g₁ + g₂) (gt₁ + gt₂) (h₁ + h₂) (by rw [LinearMap.comp_add, hgt₁, hgt₂]; rfl)
          (by rw [LinearMap.comp_add, hh₁, hh₂, LinearMap.comp_add, LinearMap.add_comp]; abel)
      map_smul' := fun r g ↦ by
        obtain ⟨gt, h, hgt, hh⟩ := hlift g
        rw [RingHom.id_apply, hδ_eq g gt h hgt hh, ← map_smul]
        exact hδ_eq (r • g) (r • gt) (r • h) (by rw [LinearMap.comp_smul, hgt]; rfl)
          (by rw [LinearMap.comp_smul, hh, LinearMap.comp_smul, LinearMap.smul_comp, smul_sub]) }
  let _ : AddCommGroup (leftProj C ⧸ S₁) := inferInstance
  let _ : AddCommGroup (rightProj C →ₗ[R] (leftProj C ⧸ S₁)) := inferInstance
  let _ : AddCommGroup (homFLH0 φbar₁ φP₂) := inferInstance
  have hδ_inj : Function.Injective δ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro g hg
    obtain ⟨gt, h, hgt, hh⟩ := hlift g
    have h0 : (LinearMap.range (homFrobComm φL₁ φP₂)).mkQ h = 0 := by
      rw [← hδ_eq g gt h hgt hh]; exact hg
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    rcases h0 with ⟨d, hd⟩
    have hhom : gt - ι₁.comp d ∈ homFLH0 φP₁ φP₂ := by
      rw [homFLH0, LinearMap.mem_ker]; apply LinearMap.ext; intro y
      have h1 := congrArg (fun f : rightProj C →ₗ[R] leftProj C ↦ f y) hh
      have h2 := congrArg (fun f : rightProj C →ₗ[R] leftSublattice C ↦ ι₁ (f y)) hd
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply, homFrobComm,
        LinearMap.coe_mk, AddHom.coe_mk] at h1 h2 ⊢
      rw [map_sub, hι₁_frob]
      calc φP₁ (gt y) - ι₁ (φL₁ (d y)) - (gt (φP₂ y) - ι₁ (d (φP₂ y)))
          = (φP₁ (gt y) - gt (φP₂ y)) - (ι₁ (φL₁ (d y)) - ι₁ (d (φP₂ y))) := by abel
        _ = ι₁ (h y) - ι₁ (φL₁ (d y) - d (φP₂ y)) := by rw [← h1, map_sub]
        _ = 0 := by rw [h2, sub_self]
    rw [hdisj, Submodule.mem_bot] at hhom
    apply Subtype.ext; rw [← hgt, sub_eq_zero.mp hhom]
    apply LinearMap.ext; intro y; change q₁ (ι₁ (d y)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact (d y).2
  let θ : rightProj C →ₗ[R] (leftProj C ⧸ S₁) :=
    (gluingEquiv C).toLinearMap.comp ((rightSublattice C).submoduleOf (rightProj C)).mkQ
  have hθ_mem : θ ∈ homFLH0 φbar₁ φP₂ := by
    rw [homFLH0, LinearMap.mem_ker]; ext y
    simp only [homFrobComm, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.zero_apply, θ, LinearEquiv.coe_coe]
    rw [← gluingEquiv_frob_comm hC, sub_eq_zero]; rfl
  have hθ_surj : Function.Surjective θ :=
    (gluingEquiv C).surjective.comp (Submodule.mkQ_surjective _)
  let ev : R →ₗ[R] homFLH0 φbar₁ φP₂ :=
    { toFun := fun r ↦ r • ⟨θ, hθ_mem⟩, map_add' := fun r s ↦ add_smul r s _,
      map_smul' := fun r s ↦ by simp [mul_smul] }
  have hev_ker : LinearMap.ker ev = Module.annihilator R (congruenceModule C) := by
    ext r
    simp only [LinearMap.mem_ker, ev, LinearMap.coe_mk, AddHom.coe_mk, Module.mem_annihilator]
    exact ⟨fun hr c ↦ (congruenceModuleEquivLeft C).injective (by
        rw [map_smul, map_zero]
        obtain ⟨y, hy⟩ := hθ_surj (congruenceModuleEquivLeft C c)
        rw [← hy]; exact LinearMap.congr_fun (congrArg Subtype.val hr) y),
      fun hr ↦ Subtype.ext (LinearMap.ext fun y ↦ by
        change r • θ y = 0
        simpa using congrArg (congruenceModuleEquivLeft C)
          (hr ((congruenceModuleEquivLeft C).symm (θ y))))⟩
  let evQ : (R ⧸ Module.annihilator R (congruenceModule C)) →ₗ[R] homFLH0 φbar₁ φP₂ :=
    Submodule.liftQ (Module.annihilator R (congruenceModule C)) ev (le_of_eq hev_ker.symm)
  exact Module.length_le_of_injective (δ.comp evQ) (hδ_inj.comp (by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hev_ker, Submodule.mkQ_map_self]))

/-- **Snake Lemma lattice invariance**:
`length(homFLH1f φL₁ φP₂) = length(homFLH1f φL₁ φL₂)` when `congruenceHomRes C` is injective with
finite-length cokernel and `homFLH0 φL₁ φL₂ = ⊥`. -/
theorem homFLH1f_length_eq_of_finiteCoker {C : CongruenceLattice R V₁ V₂}
    (hC : IsFrobStableCongruence C)
    (hres_inj : Function.Injective (congruenceHomRes C))
    (hQ_fin : Module.length R ((rightSublattice C →ₗ[R] leftSublattice C) ⧸
      LinearMap.range (congruenceHomRes C)) ≠ ⊤)
    (hdisj : homFLH0 (leftSublatticePhi hC) (rightSublatticePhi hC) = ⊥) :
    Module.length R (homFLH1f (leftSublatticePhi hC) (rightProjPhi hC)) =
      Module.length R (homFLH1f (leftSublatticePhi hC) (rightSublatticePhi hC)) := by
  let φL₁ := leftSublatticePhi hC
  let φL₂ := rightSublatticePhi hC
  let φP₂ := rightProjPhi hC
  let res := congruenceHomRes C
  let A := rightProj C →ₗ[R] leftSublattice C
  let B := rightSublattice C →ₗ[R] leftSublattice C
  let Q := B ⧸ LinearMap.range res
  let ΔA := homFrobComm φL₁ φP₂
  let ΔB := homFrobComm φL₁ φL₂
  have hcomm : ∀ a : A, res (ΔA a) = ΔB (res a) := fun a ↦ by ext y; rfl
  let ΔQ : Q →ₗ[R] Q :=
    Submodule.mapQ (LinearMap.range res) (LinearMap.range res) ΔB
      (fun _ ⟨a, ha⟩ ↦ ⟨ΔA a, by rw [hcomm, ha]⟩)
  have hΔB_inj : Function.Injective ΔB := LinearMap.ker_eq_bot.mp hdisj
  let qQ := (LinearMap.range res).mkQ
  have hlift : ∀ q : LinearMap.ker ΔQ, ∃ (b : B) (a : A), qQ b = q.1 ∧ res a = ΔB b := fun q ↦ by
    obtain ⟨b, hb⟩ := Submodule.mkQ_surjective _ q.1
    have hΔb : qQ (ΔB b) = 0 := by change ΔQ (qQ b) = 0; rw [hb]; exact q.2
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hΔb
    rcases hΔb with ⟨a, ha⟩; exact ⟨b, a, hb, ha⟩
  have hwd : ∀ {b₁ b₂ : B} {a₁ a₂ : A}, qQ b₁ = qQ b₂ → res a₁ = ΔB b₁ → res a₂ = ΔB b₂ →
      (LinearMap.range ΔA).mkQ a₁ = (LinearMap.range ΔA).mkQ a₂ := by
    intro b₁ b₂ a₁ a₂ hq h1 h2
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hq ⊢
    rcases hq with ⟨a₀, ha₀⟩
    exact ⟨a₀, hres_inj (by rw [hcomm, ha₀, map_sub, map_sub, h1, h2])⟩
  let δfun : LinearMap.ker ΔQ → homFLH1f φL₁ φP₂ :=
    fun q ↦ (LinearMap.range ΔA).mkQ (hlift q).choose_spec.choose
  have hδ_eq : ∀ (q : LinearMap.ker ΔQ) (b : B) (a : A),
      qQ b = q.1 → res a = ΔB b → δfun q = (LinearMap.range ΔA).mkQ a := fun q b a hb ha ↦
    hwd ((hlift q).choose_spec.choose_spec.1.trans hb.symm)
      (hlift q).choose_spec.choose_spec.2 ha
  let δ : LinearMap.ker ΔQ →ₗ[R] homFLH1f φL₁ φP₂ :=
    { toFun := δfun
      map_add' := fun q₁ q₂ ↦ by
        obtain ⟨b₁, a₁, hb₁, ha₁⟩ := hlift q₁; obtain ⟨b₂, a₂, hb₂, ha₂⟩ := hlift q₂
        rw [hδ_eq q₁ b₁ a₁ hb₁ ha₁, hδ_eq q₂ b₂ a₂ hb₂ ha₂, ← map_add]
        exact hδ_eq (q₁ + q₂) (b₁ + b₂) (a₁ + a₂) (by rw [map_add, hb₁, hb₂]; rfl)
          (by rw [map_add, map_add, ha₁, ha₂])
      map_smul' := fun r q ↦ by
        obtain ⟨b, a, hb, ha⟩ := hlift q
        rw [RingHom.id_apply, hδ_eq q b a hb ha, ← map_smul]
        exact hδ_eq (r • q) (r • b) (r • a) (by rw [map_smul, hb]; rfl)
          (by rw [map_smul, map_smul, ha]) }
  have hδ_inj : Function.Injective δ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
    obtain ⟨b, a, hb, ha⟩ := hlift q
    have h0 : (LinearMap.range ΔA).mkQ a = 0 := by rw [← hδ_eq q b a hb ha]; exact hq
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    rcases h0 with ⟨a₀, ha₀⟩
    have hb_eq : b = res a₀ := hΔB_inj (by rw [← hcomm, ha₀, ha])
    apply Subtype.ext; change q.1 = 0
    rw [← hb, hb_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨a₀, rfl⟩
  let ibar : homFLH1f φL₁ φP₂ →ₗ[R] homFLH1f φL₁ φL₂ :=
    Submodule.mapQ (LinearMap.range ΔA) (LinearMap.range ΔB) res
      (fun _ ⟨a, ha⟩ ↦ ⟨res a, by rw [← hcomm, ha]⟩)
  let pbar : homFLH1f φL₁ φL₂ →ₗ[R] Q ⧸ LinearMap.range ΔQ :=
    Submodule.mapQ (LinearMap.range ΔB) (LinearMap.range ΔQ) qQ
      (fun _ ⟨b, hb⟩ ↦ ⟨qQ b, by change ΔQ (qQ b) = qQ _; rw [← hb]; rfl⟩)
  have hex1 : Function.Exact δ ibar.rangeRestrict := fun x ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range ΔA) x
    constructor
    · intro h0
      have hi0 : (LinearMap.range ΔB).mkQ (res a) = 0 := congrArg Subtype.val h0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hi0
      rcases hi0 with ⟨b, hb⟩
      have hqmem : qQ b ∈ LinearMap.ker ΔQ := by
        rw [LinearMap.mem_ker]; change qQ (ΔB b) = 0
        rw [hb, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨a, rfl⟩
      exact ⟨⟨qQ b, hqmem⟩, hδ_eq ⟨qQ b, hqmem⟩ b a rfl hb.symm⟩
    · rintro ⟨q, hq⟩; rw [← hq]
      obtain ⟨b, a', hb, ha'⟩ := hlift q; apply Subtype.ext
      change ibar (δfun q) = 0; rw [hδ_eq q b a' hb ha']
      change (LinearMap.range ΔB).mkQ (res a') = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨b, ha'.symm⟩
  have hex2 : Function.Exact (LinearMap.range ibar).subtype pbar := fun y ↦ by
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range ΔB) y
    constructor
    · intro hp0
      change (LinearMap.range ΔQ).mkQ (qQ b) = 0 at hp0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hp0
      rcases hp0 with ⟨q, hq⟩; obtain ⟨b', rfl⟩ := Submodule.mkQ_surjective _ q
      have hq' : qQ (ΔB b') = qQ b := hq
      have hdiff : qQ (b - ΔB b') = 0 := by rw [map_sub, hq', sub_self]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hdiff
      rcases hdiff with ⟨a, ha⟩
      refine ⟨⟨ibar ((LinearMap.range ΔA).mkQ a), ⟨_, rfl⟩⟩, ?_⟩
      change (LinearMap.range ΔB).mkQ (res a) = (LinearMap.range ΔB).mkQ b
      rw [ha, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      exact ⟨-b', by simp [sub_eq_add_neg]⟩
    · rintro ⟨⟨_, ⟨x, rfl⟩⟩, hx⟩; rw [← hx]
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range ΔA) x
      change (LinearMap.range ΔQ).mkQ (qQ (res a)) = 0
      have h0 : qQ (res a) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨a, rfl⟩
      rw [h0, map_zero]
  have hpbar_surj : Function.Surjective pbar := fun z ↦ by
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ z; obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨(LinearMap.range ΔB).mkQ b, rfl⟩
  have hlenA := Module.length_eq_add_of_exact δ ibar.rangeRestrict hδ_inj
    ibar.surjective_rangeRestrict hex1
  have hlenB := Module.length_eq_add_of_exact (LinearMap.range ibar).subtype pbar
    (Submodule.subtype_injective _) hpbar_surj hex2
  have hQ1 := Module.length_eq_add_of_exact (LinearMap.ker ΔQ).subtype ΔQ.rangeRestrict
    (Submodule.subtype_injective _) ΔQ.surjective_rangeRestrict
    (by rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype])
  have hQ2 := Module.length_eq_add_of_exact (LinearMap.range ΔQ).subtype (LinearMap.range ΔQ).mkQ
    (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
    (by rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype])
  have hrangeQ_fin : Module.length R (LinearMap.range ΔQ) ≠ ⊤ := fun htop ↦
    hQ_fin (by rw [hQ2, htop, top_add])
  have hK_eq_C : Module.length R (LinearMap.ker ΔQ) = Module.length R (Q ⧸ LinearMap.range ΔQ) := by
    have h := hQ1.symm.trans hQ2; rw [add_comm] at h; exact WithTop.add_left_cancel hrangeQ_fin h
  rw [hlenA, hlenB, hK_eq_C, add_comm]

/-- **Fontaine--Laffaille congruence-module length bound**:
`Module.length R (congruenceModule C) ≤ r * Module.length R (homFLH1f φL₁ φL₂)`. -/
theorem fontaineLaffaille_congruenceModule_length_le {C : CongruenceLattice R V₁ V₂}
    (hC : IsFrobStableCongruence C) [Module.Projective R (rightProj C)]
    (hres_inj : Function.Injective (congruenceHomRes C))
    (hQ_fin : Module.length R ((rightSublattice C →ₗ[R] leftSublattice C) ⧸
      LinearMap.range (congruenceHomRes C)) ≠ ⊤)
    (hdisjP : homFLH0 (leftProjPhi hC) (rightProjPhi hC) = ⊥)
    (hdisjL : homFLH0 (leftSublatticePhi hC) (rightSublatticePhi hC) = ⊥)
    (r : ℕ) (hgen : ∃ s : (Fin r → R) →ₗ[R] congruenceModule C, Function.Surjective s) :
    Module.length R (congruenceModule C) ≤
      (r : ℕ∞) * Module.length R (homFLH1f (leftSublatticePhi hC) (rightSublatticePhi hC)) := by
  rcases hgen with ⟨s, hs⟩
  let I := Module.annihilator R (congruenceModule C)
  let sbar : (Fin r → (R ⧸ I)) →ₗ[R] congruenceModule C :=
    { toFun := fun w ↦ ∑ i, I.liftQ (s.comp (LinearMap.single R (fun _ : Fin r ↦ R) i))
        (fun a ha ↦ by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, show a = a • (1 : R) by simp, map_smul,
            map_smul]; exact (Module.mem_annihilator.mp ha) _) (w i)
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum] }
  have hsbar_surj : Function.Surjective sbar := fun c ↦ by
    obtain ⟨v, rfl⟩ := hs c; refine ⟨fun i ↦ I.mkQ (v i), ?_⟩
    have hv : v = ∑ i : Fin r, LinearMap.single R (fun _ : Fin r ↦ R) i (v i) := by
      ext j; simp [Finset.sum_apply, LinearMap.single_apply]
    conv_rhs => rw [hv, map_sum]
    rfl
  have h1 : Module.length R (congruenceModule C) ≤ (r : ℕ∞) * Module.length R (R ⧸ I) :=
    (Module.length_le_of_surjective sbar hsbar_surj).trans_eq (by
      rw [Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul])
  calc Module.length R (congruenceModule C)
      ≤ (r : ℕ∞) * Module.length R (R ⧸ I) := h1
    _ ≤ (r : ℕ∞) * Module.length R (homFLH1f (leftSublatticePhi hC) (rightProjPhi hC)) :=
        mul_le_mul_right (homFLH1f_annihilator_length_le hC hdisjP) (r : ℕ∞)
    _ = (r : ℕ∞) * Module.length R (homFLH1f (leftSublatticePhi hC) (rightSublatticePhi hC)) := by
        rw [homFLH1f_length_eq_of_finiteCoker hC hres_inj hQ_fin hdisjL]

/-- **DVR determinant corollary** of `fontaineLaffaille_congruenceModule_length_le`. -/
theorem fontaineLaffaille_congruenceModule_length_le_addVal_det
    [IsDomain R] [IsDiscreteValuationRing R] {C : CongruenceLattice R V₁ V₂}
    (hC : IsFrobStableCongruence C) [Module.Projective R (rightProj C)]
    [Module.Free R (leftSublattice C)] [Module.Finite R (leftSublattice C)]
    [Module.Finite R (rightSublattice C)]
    (hres_inj : Function.Injective (congruenceHomRes C))
    (hQ_fin : Module.length R ((rightSublattice C →ₗ[R] leftSublattice C) ⧸
      LinearMap.range (congruenceHomRes C)) ≠ ⊤)
    (hdisjP : homFLH0 (leftProjPhi hC) (rightProjPhi hC) = ⊥)
    (hdisjL : homFLH0 (leftSublatticePhi hC) (rightSublatticePhi hC) = ⊥)
    (r : ℕ) (hgen : ∃ s : (Fin r → R) →ₗ[R] congruenceModule C, Function.Surjective s) :
    Module.length R (congruenceModule C) ≤
      (r : ℕ∞) * IsDiscreteValuationRing.addVal R
        (homFrobComm (leftSublatticePhi hC) (rightSublatticePhi hC)).det := by
  have hle := fontaineLaffaille_congruenceModule_length_le hC hres_inj hQ_fin hdisjP hdisjL r hgen
  rwa [length_quot_range_eq_addVal_det (LinearMap.ker_eq_bot.mp hdisjL)] at hle

end CongruenceModules

/-! ### 4. Closed ground witnesses and drop-one sharpness counterexamples -/

section WitnessesAndSharpness

/-- Standard mod-`p^k` congruence lattice `{(x, y) ∈ ℤ_p² | x - y ∈ p^k ℤ_p}`. -/
@[expose] def padicCongruenceLattice (p : ℕ) [Fact (Nat.Prime p)] (k : ℕ) :
    Submodule ℤ_[p] (ℤ_[p] × ℤ_[p]) where
  carrier := {v : ℤ_[p] × ℤ_[p] | ∃ r : ℤ_[p], v.1 - v.2 = (p : ℤ_[p]) ^ k * r}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨r₁, h₁⟩ ⟨r₂, h₂⟩
    exact ⟨r₁ + r₂, by change (x₁ + x₂) - (y₁ + y₂) = _; linear_combination h₁ + h₂⟩
  smul_mem' := by
    rintro a ⟨x, y⟩ ⟨r, hr⟩
    exact ⟨a * r, by change a * x - a * y = _; linear_combination a * hr⟩

private lemma length_padicCongruenceModule (p : ℕ) [Fact (Nat.Prime p)] (k : ℕ)
    (φ₁ φ₂ : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) :
    let C : CongruenceLattice ℤ_[p] ℤ_[p] ℤ_[p] :=
      { phi1 := φ₁, phi2 := φ₂, lattice := padicCongruenceLattice p k }
    Module.length ℤ_[p] (congruenceModule C) = (k : ℕ∞) := by
  intro C
  let ψ : C.lattice →ₗ[ℤ_[p]] (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ k}) :=
    (Ideal.span {(p : ℤ_[p]) ^ k}).mkQ.comp
      ((LinearMap.fst ℤ_[p] ℤ_[p] ℤ_[p]).comp C.lattice.subtype)
  have hsurj : Function.Surjective ψ := fun z ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z; exact ⟨⟨(x, x), ⟨0, by simp⟩⟩, rfl⟩
  have hker : LinearMap.ker ψ = splitSublattice C := by
    ext ⟨⟨x, y⟩, ⟨r, hr⟩⟩
    simp only [LinearMap.mem_ker, ψ, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.fst_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Ideal.mem_span_singleton, splitSublattice, Submodule.mem_comap, Submodule.mem_sup,
      Submodule.mem_map, leftSublattice, rightSublattice]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨(x, 0), ⟨x, ⟨a, by simpa using ha⟩, rfl⟩,
        (0, y), ⟨y, ⟨r - a, by change 0 - y = _; linear_combination hr - ha⟩, rfl⟩, by simp⟩,
      fun ⟨_, ⟨a, ⟨u, hu⟩, rfl⟩, _, ⟨b, _, rfl⟩, heq⟩ ↦
        ⟨u, by simpa [(by simpa using congrArg Prod.fst heq : a = x)] using hu⟩⟩
  rw [((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (ψ.quotKerEquivOfSurjective hsurj)).length_eq, length_quot_span_eq_addVal ((p : ℤ_[p]) ^ k),
    AddValuation.map_pow,
    IsDiscreteValuationRing.addVal_uniformizer (PadicInt.irreducible_p (p := p)),
    nsmul_eq_mul, mul_one]

/-- **Closed ground witness 1 (`p = 5` over `ℤ_[5]`)**: the rank-one Fontaine--Laffaille module
with weight bound `0` and `φ_i = 5^{(-i).toNat} * 6 • id` (`i ≤ 0`) attains
`length(flH1f F) = 1 = length(flH1f F₁)` sharply. -/
theorem padicFive_flH1f_rankOne_exact :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let F : FontaineLaffailleModule ℤ_[5] ℤ_[5] (RingHom.id ℤ_[5]) :=
      { fil := fun i ↦ if i ≤ 0 then ⊤ else ⊥
        phiDiv := fun i ↦
          if i ≤ 0 then
            ((5 : ℤ_[5]) ^ (-i).toNat * 6) •
              (if i ≤ 0 then (⊤ : Submodule ℤ_[5] ℤ_[5]) else ⊥).subtype
          else 0
        weightBound := 0 }
    ∃ (_ : IsFontaineLaffaille 5 F) (hsat : IsSaturatedFiltration (5 : ℤ_[5]) F),
      Module.length ℤ_[5] (flH1f F) = 1 ∧
      Module.length ℤ_[5] (flH1f (flModQuotDatum F ((5 : ℤ_[5]) ^ 1)
        (isSaturatedFiltration_pow hsat 1))) = 1 := by
  intro _ F
  have h5val : IsDiscreteValuationRing.addVal ℤ_[5] (5 : ℤ_[5]) = 1 := by
    simpa using IsDiscreteValuationRing.addVal_uniformizer (PadicInt.irreducible_p (p := 5))
  have hu6 : IsUnit (6 : ℤ_[5]) := by
    rw [PadicInt.isUnit_iff]
    have hlt : ‖(6 : ℤ_[5]) + (-1)‖ < ‖(-1 : ℤ_[5])‖ := by
      rw [show (6 : ℤ_[5]) + (-1) = ((5 : ℕ) : ℤ_[5]) by norm_num, norm_neg, norm_one,
        PadicInt.norm_p]; norm_num
    simpa using PadicInt.norm_eq_of_norm_add_lt_right hlt
  have hFL : IsFontaineLaffaille 5 F := by
    refine ⟨by norm_num, fun i j hij x hx ↦ ?_, by simp [F], by simp [F], fun i x hx hx' ↦ ?_, ?_⟩
    · dsimp only [F] at hx ⊢; split_ifs at hx ⊢ <;> first | trivial | omega
    · dsimp only [F] at hx ⊢; by_cases hi1 : i + 1 ≤ 0
      · have hi : i ≤ 0 := by omega
        have hnat : (-i).toNat = (-(i + 1)).toNat + 1 := by omega
        simp only [hi, hi1, ↓reduceIte, LinearMap.smul_apply, Submodule.coe_subtype, smul_eq_mul,
          hnat, pow_succ']; ring
      · simp only [hi1, ↓reduceIte] at hx; rw [Submodule.mem_bot] at hx
        subst hx; split_ifs <;> simp
    · refine le_antisymm le_top fun x _ ↦
        le_biSup (fun j ↦ Submodule.span ℤ_[5] (Set.range (F.phiDiv j)))
          (show (0 : ℤ) ∈ Finset.Icc (0 : ℤ) (F.weightBound : ℤ) by simp [F]) ?_
      obtain ⟨u, hu⟩ := hu6
      rw [show x = ((u⁻¹ : ℤ_[5]ˣ) * x) • (6 : ℤ_[5]) by
        rw [← hu, smul_eq_mul]; calc x = ((u : ℤ_[5]) * (u⁻¹ : ℤ_[5]ˣ)) * x := by simp
          _ = _ := by ring]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨1, by simp [F]⟩, by simp [F]⟩)
  have hsat : IsSaturatedFiltration (5 : ℤ_[5]) F := fun i y hy ↦ by
    dsimp only [F] at hy ⊢; by_cases hi : i ≤ 0
    · simp only [hi, ↓reduceIte]; trivial
    · simp only [hi, ↓reduceIte] at hy ⊢; rw [Submodule.mem_bot] at hy ⊢
      exact (smul_eq_zero.mp hy).resolve_left (by norm_num)
  have hH0 : flH0 F = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro ⟨x, hx⟩ hker
    have h0 : (6 : ℤ_[5]) * x - x = 0 := by simpa [flH0, flH1fMap, F] using hker
    exact Subtype.ext ((mul_eq_zero.mp (show (5 : ℤ_[5]) * x = 0 by
      linear_combination h0)).resolve_left (by norm_num))
  have hbd := fontaineLaffaille_H1f_length_bound (by norm_num : ((5 : ℕ) : ℤ_[5]) ≠ 0) hFL hsat hH0
  have hdEnd : flH1fEnd F hFL.2.2.1 = (5 : ℤ_[5]) • LinearMap.id := by
    apply LinearMap.ext; intro x; simp [flH1fEnd, flH1fMap, F]; ring
  have hdet : IsDiscreteValuationRing.addVal ℤ_[5] (flH1fEnd F hFL.2.2.1).det = 1 := by
    rw [hdEnd, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one, h5val]
  refine ⟨hFL, hsat, hbd.1.trans hdet, ?_⟩
  let F1 := flModQuotDatum F ((5 : ℤ_[5]) ^ 1) (isSaturatedFiltration_pow hsat 1)
  rw [show Module.length ℤ_[5] (flH1f F1) = Module.length ℤ_[5] (flH0 F1) by
    simpa only [Nat.cast_ofNat] using (hbd.2.2 1).1]
  have hker_top : flH0 F1 = ⊤ := by
    refine le_antisymm le_top fun ⟨q, _⟩ _ ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q; have hx0 : x ∈ F.fil 0 := by simp [F]
    rw [flH0, LinearMap.mem_ker, flH1fMap, LinearMap.sub_apply, Submodule.coe_subtype]
    have hphi := flModQuotDatum_phiDiv_apply F ((5 : ℤ_[5]) ^ 1) (isSaturatedFiltration_pow hsat 1)
      0 x hx0
    change F1.phiDiv 0 ⟨_, ⟨x, hx0, rfl⟩⟩ - (LinearMap.range (LinearMap.lsmul ℤ_[5] ℤ_[5]
      ((5 : ℤ_[5]) ^ 1))).mkQ x = 0
    rw [hphi, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨x, by simp [F]; ring⟩
  rw [hker_top, Module.length_top,
    (LinearEquiv.ofTop (F1.fil 0) (isFontaineLaffaille_flModQuotDatum hFL _).2.2.1).length_eq,
    length_mod_scalar_free ((5 : ℤ_[5]) ^ 1), Module.finrank_self, Nat.cast_one, one_mul, pow_one,
    h5val]

private lemma padic_homFLH1f_sublattice_length (p : ℕ) [Fact (Nat.Prime p)] (c : ℤ_[p]) :
    let C : CongruenceLattice ℤ_[p] ℤ_[p] ℤ_[p] :=
      { phi1 := LinearMap.id, phi2 := c • LinearMap.id, lattice := padicCongruenceLattice p 1 }
    let φL₁ : leftSublattice C →ₗ[ℤ_[p]] leftSublattice C := C.phi1.restrict (fun _ hx ↦ hx)
    let φL₂ : rightSublattice C →ₗ[ℤ_[p]] rightSublattice C :=
      C.phi2.restrict (fun y ⟨r, hr⟩ ↦ ⟨c * r, by
        change 0 - y = _ at hr; change 0 - c * y = _; linear_combination c * hr⟩)
    Module.length ℤ_[p] (homFLH1f φL₁ φL₂) = IsDiscreteValuationRing.addVal ℤ_[p] (1 - c) := by
  intro C φL₁ φL₂
  have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  let f₁ : ℤ_[p] →ₗ[ℤ_[p]] leftSublattice C :=
    { toFun := fun r ↦ ⟨(p : ℤ_[p]) * r, ⟨r, by change (p : ℤ_[p]) * r - 0 = _ ^ 1 * r; ring⟩⟩
      map_add' := fun a b ↦ Subtype.ext (by change (p : ℤ_[p]) * (a + b) = _ * a + _ * b; ring)
      map_smul' := fun a b ↦ Subtype.ext (by simp [smul_eq_mul]; ring) }
  let e₁ : ℤ_[p] ≃ₗ[ℤ_[p]] leftSublattice C := LinearEquiv.ofBijective f₁
    ⟨fun a b h ↦ mul_left_cancel₀ hp0 (congrArg Subtype.val h),
     fun ⟨x, ⟨r, hr⟩⟩ ↦ ⟨r, Subtype.ext (by simpa [f₁, pow_one] using hr.symm)⟩⟩
  let f₂ : ℤ_[p] →ₗ[ℤ_[p]] rightSublattice C :=
    { toFun := fun r ↦ ⟨-(p : ℤ_[p]) * r, ⟨r, by change 0 - (-(p : ℤ_[p]) * r) = _ ^ 1 * r; ring⟩⟩
      map_add' := fun a b ↦ Subtype.ext (by change -(p : ℤ_[p]) * (a + b) = -_ * a + -_ * b; ring)
      map_smul' := fun a b ↦ Subtype.ext (by simp [smul_eq_mul]; ring) }
  let e₂ : ℤ_[p] ≃ₗ[ℤ_[p]] rightSublattice C := LinearEquiv.ofBijective f₂
    ⟨fun a b h ↦ mul_left_cancel₀ (neg_ne_zero.mpr hp0) (congrArg Subtype.val h),
     fun ⟨y, ⟨r, hr⟩⟩ ↦ ⟨r, Subtype.ext (by
       change 0 - y = (p : ℤ_[p]) ^ 1 * r at hr; change -(p : ℤ_[p]) * r = y
       linear_combination hr)⟩⟩
  let eHom : (rightSublattice C →ₗ[ℤ_[p]] leftSublattice C) ≃ₗ[ℤ_[p]] ℤ_[p] :=
    (LinearEquiv.arrowCongr e₂.symm e₁.symm).trans (LinearMap.ringLmapEquivSelf ℤ_[p] ℤ_[p] ℤ_[p])
  have hcomm : homFrobComm φL₁ φL₂ = (1 - c) • LinearMap.id := by
    apply LinearMap.ext; intro h; apply LinearMap.ext; intro y; apply Subtype.ext
    change (h y).1 - (h (c • y)).1 = ((1 - c) • h y).1
    rw [map_smul]; simp [sub_smul, one_smul]
  let Ψ : (rightSublattice C →ₗ[ℤ_[p]] leftSublattice C) →ₗ[ℤ_[p]] (ℤ_[p] ⧸ Ideal.span {1 - c}) :=
    (Ideal.span {1 - c}).mkQ.comp eHom.toLinearMap
  have hΨ_ker : LinearMap.ker Ψ = LinearMap.range (homFrobComm φL₁ φL₂) := by
    ext h
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton, hcomm, LinearMap.mem_range]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨eHom.symm a, eHom.injective (by simp [map_smul, smul_eq_mul, ha])⟩,
      fun ⟨g, hg⟩ ↦ ⟨eHom g, by rw [← hg, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
        smul_eq_mul]⟩⟩
  rw [((Submodule.quotEquivOfEq _ _ hΨ_ker.symm).trans
    (Ψ.quotKerEquivOfSurjective ((Submodule.mkQ_surjective _).comp eHom.surjective))).length_eq,
    length_quot_span_eq_addVal (1 - c)]

/-- **Closed ground witness 2 (`p = 5` over `ℤ_[5]`)**: the `φ`-stable congruence lattice
`{(x, y) ∈ ℤ_[5]² | x - y ∈ 5 ℤ_[5]}` with `φ₁ = id, φ₂ = 6 • id` attains
`length(congruenceModule C) = 1 = length(homFLH1f φL₁ φL₂)` sharply. -/
theorem padicFive_congruence_sharp_attainment :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let C : CongruenceLattice ℤ_[5] ℤ_[5] ℤ_[5] :=
      { phi1 := LinearMap.id, phi2 := (6 : ℤ_[5]) • LinearMap.id
        lattice := padicCongruenceLattice 5 1 }
    ∃ hC : IsFrobStableCongruence C,
      Module.length ℤ_[5] (congruenceModule C) = 1 ∧
      Module.length ℤ_[5] (homFLH1f
        (C.phi1.restrict (p := leftSublattice C)
          fun x hx ↦ by simpa [leftSublattice] using hC (x, 0) hx)
        (C.phi2.restrict (p := rightSublattice C)
          fun y hy ↦ by simpa [rightSublattice] using hC (0, y) hy)) = 1 := by
  intro _ C
  have hC : IsFrobStableCongruence C := by
    rintro ⟨x, y⟩ ⟨r, hr⟩
    exact ⟨r - y, by change x - 6 * y = (5 : ℤ_[5]) ^ 1 * (r - y); linear_combination hr⟩
  refine ⟨hC, length_padicCongruenceModule 5 1 _ _, ?_⟩
  rw [padic_homFLH1f_sublattice_length 5 6,
    show (1 : ℤ_[5]) - 6 = ((-1 : ℤ_[5]ˣ) : ℤ_[5]) * 5 by norm_num, AddValuation.map_mul,
    IsDiscreteValuationRing.addVal_eq_zero_of_unit (-1 : ℤ_[5]ˣ), zero_add]
  simpa using IsDiscreteValuationRing.addVal_uniformizer (PadicInt.irreducible_p (p := 5))

/-- **Drop-one sharpness counterexample 1**: dropping `IsFrobStableCongruence` gives
`length(congruenceModule C) = 1 > 0 = length(homFLH1f φL₁ φL₂)`. -/
theorem congruence_bound_fails_without_frobStable :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let C : CongruenceLattice ℤ_[5] ℤ_[5] ℤ_[5] :=
      { phi1 := LinearMap.id, phi2 := (2 : ℤ_[5]) • LinearMap.id
        lattice := padicCongruenceLattice 5 1 }
    ¬ IsFrobStableCongruence C ∧
      Module.length ℤ_[5] (congruenceModule C) = 1 ∧
      Module.length ℤ_[5] (homFLH1f
        (C.phi1.restrict (p := leftSublattice C) fun _ hx ↦ hx)
        (C.phi2.restrict (p := rightSublattice C) fun y ⟨r, hr⟩ ↦ ⟨2 * r, by
          change 0 - y = _ at hr; change 0 - 2 * y = _; linear_combination 2 * hr⟩)) = 0 := by
  intro _ C
  refine ⟨fun hC ↦ ?_, length_padicCongruenceModule 5 1 _ _, ?_⟩
  · obtain ⟨r, hr⟩ := hC (1, 1) ⟨0, by simp⟩
    have h5 : (5 : ℤ_[5]) * (-r) = 1 := by
      have : (1 : ℤ_[5]) - 2 * 1 = (5 : ℤ_[5]) ^ 1 * r := hr; linear_combination this
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mpr ⟨-r, h5⟩
    have h0 := IsDiscreteValuationRing.addVal_eq_zero_of_unit u
    have h1 : IsDiscreteValuationRing.addVal ℤ_[5] (5 : ℤ_[5]) = 1 := by
      simpa using IsDiscreteValuationRing.addVal_uniformizer (PadicInt.irreducible_p (p := 5))
    rw [hu, h1] at h0; exact one_ne_zero h0
  · rw [padic_homFLH1f_sublattice_length 5 2,
      show (1 : ℤ_[5]) - 2 = ((-1 : ℤ_[5]ˣ) : ℤ_[5]) by norm_num]
    exact IsDiscreteValuationRing.addVal_eq_zero_of_unit (-1 : ℤ_[5]ˣ)

/-- **Drop-one sharpness counterexample 2**: dropping Frobenius disjointness (`φ₁ = φ₂ = id`)
allows `φ`-stable lattices `M_k` over `ℤ_[5]` with unbounded congruence length `k`. -/
theorem congruence_unbounded_without_disjointFrob :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∀ k : ℕ,
      let C : CongruenceLattice ℤ_[5] ℤ_[5] ℤ_[5] :=
        { phi1 := LinearMap.id, phi2 := LinearMap.id, lattice := padicCongruenceLattice 5 k }
      IsFrobStableCongruence C ∧ Module.length ℤ_[5] (congruenceModule C) = (k : ℕ∞) := by
  intro _ k C; exact ⟨fun _ hv ↦ hv, length_padicCongruenceModule 5 k _ _⟩

/-- **Drop-one sharpness counterexample 3 (`p = 5` over `ℤ_[5]`)**: dropping `flH0 F = ⊥` in
`fontaineLaffaille_H1f_length_bound` (taking `F` with `Fil^0 = ⊤`, `Fil^1 = ⊥`, `φ_0 = id`,
satisfying `IsFontaineLaffaille 5 F` and `IsSaturatedFiltration 5 F`) gives `flH0 F ≠ ⊥`,
infinite integral length `length(flH1f F) = ⊤`, and unbounded mod-`5^n` lengths
`length(flH1f F_n) = n`. -/
theorem fontaineLaffaille_H1f_unbounded_without_H0_bot :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let F : FontaineLaffailleModule ℤ_[5] ℤ_[5] (RingHom.id ℤ_[5]) :=
      { fil := fun i ↦ if i ≤ 0 then ⊤ else ⊥
        phiDiv := fun i ↦ if i ≤ 0 then
          ((5 : ℤ_[5]) ^ (-i).toNat) • (if i ≤ 0 then (⊤ : Submodule ℤ_[5] ℤ_[5]) else ⊥).subtype
          else 0
        weightBound := 0 }
    ∃ (_ : IsFontaineLaffaille 5 F) (hsat : IsSaturatedFiltration (5 : ℤ_[5]) F),
      flH0 F ≠ ⊥ ∧ Module.length ℤ_[5] (flH1f F) = ⊤ ∧
      ∀ n : ℕ, Module.length ℤ_[5] (flH1f (flModQuotDatum F ((5 : ℤ_[5]) ^ n)
        (isSaturatedFiltration_pow hsat n))) = (n : ℕ∞) := by
  intro _ F
  have h5val : IsDiscreteValuationRing.addVal ℤ_[5] (5 : ℤ_[5]) = 1 := by
    simpa using IsDiscreteValuationRing.addVal_uniformizer (PadicInt.irreducible_p (p := 5))
  have hFL : IsFontaineLaffaille 5 F := by
    refine ⟨by norm_num, fun i j hij x hx ↦ ?_, by simp [F], by simp [F], fun i x hx hx' ↦ ?_, ?_⟩
    · dsimp only [F] at hx ⊢; split_ifs at hx ⊢ <;> first | trivial | omega
    · dsimp only [F] at hx ⊢; by_cases hi1 : i + 1 ≤ 0
      · have hi : i ≤ 0 := by omega
        have hnat : (-i).toNat = (-(i + 1)).toNat + 1 := by omega
        simp only [hi, hi1, ↓reduceIte, LinearMap.smul_apply, Submodule.coe_subtype, smul_eq_mul,
          hnat, pow_succ']; ring
      · simp only [hi1, ↓reduceIte] at hx; rw [Submodule.mem_bot] at hx
        subst hx; split_ifs <;> simp
    · exact le_antisymm le_top fun x _ ↦
        le_biSup (fun j ↦ Submodule.span ℤ_[5] (Set.range (F.phiDiv j)))
          (show (0 : ℤ) ∈ Finset.Icc (0 : ℤ) (F.weightBound : ℤ) by simp [F])
          (Submodule.subset_span ⟨⟨x, by simp [F]⟩, by simp [F]⟩)
  have hsat : IsSaturatedFiltration (5 : ℤ_[5]) F := fun i y hy ↦ by
    dsimp only [F] at hy ⊢; by_cases hi : i ≤ 0
    · simp only [hi, ↓reduceIte]; trivial
    · simp only [hi, ↓reduceIte] at hy ⊢; rw [Submodule.mem_bot] at hy ⊢
      exact (smul_eq_zero.mp hy).resolve_left (by norm_num)
  have hne : flH0 F ≠ ⊥ := fun hbot ↦ by
    have hmem : (⟨(1 : ℤ_[5]), by simp [F]⟩ : F.fil 0) ∈ flH0 F := by simp [flH0, flH1fMap, F]
    rw [hbot, Submodule.mem_bot] at hmem; exact one_ne_zero (congrArg Subtype.val hmem)
  have hbotF : LinearMap.range (flH1fMap F) = ⊥ :=
    le_antisymm (by rintro _ ⟨⟨x, hx⟩, rfl⟩; simp [flH1fMap, F]) bot_le
  have hlen_mod : ∀ n : ℕ, Module.length ℤ_[5] (ℤ_[5] ⧸
      LinearMap.range (LinearMap.lsmul ℤ_[5] ℤ_[5] ((5 : ℤ_[5]) ^ n))) = (n : ℕ∞) := fun n ↦ by
    rw [length_mod_scalar_free ((5 : ℤ_[5]) ^ n), Module.finrank_self, Nat.cast_one, one_mul,
      AddValuation.map_pow, h5val, nsmul_eq_mul, mul_one]
  have htop : Module.length ℤ_[5] (flH1f F) = ⊤ := by
    rw [(Submodule.quotEquivOfEq _ _ hbotF).length_eq, (Submodule.quotEquivOfEqBot ⊥ rfl).length_eq]
    by_contra hne_top; obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne_top
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := by
      rw [show (m : ℕ∞) = Module.length ℤ_[5] ℤ_[5] from hm, ← hlen_mod (m + 1)]
      exact Module.length_le_of_surjective _ (Submodule.mkQ_surjective _)
    exact Nat.not_succ_le_self m (Nat.cast_le.mp hle)
  refine ⟨hFL, hsat, hne, htop, fun n ↦ ?_⟩
  let Fn := flModQuotDatum F ((5 : ℤ_[5]) ^ n) (isSaturatedFiltration_pow hsat n)
  have hbotFn : LinearMap.range (flH1fMap Fn) = ⊥ := le_antisymm (by
    rintro _ ⟨⟨q, hq⟩, rfl⟩; obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    have hx0 : x ∈ F.fil 0 := by simp [F]
    rw [Submodule.mem_bot, flH1fMap, LinearMap.sub_apply, Submodule.coe_subtype]
    have hphi := flModQuotDatum_phiDiv_apply F ((5 : ℤ_[5]) ^ n)
      (isSaturatedFiltration_pow hsat n) 0 x hx0
    change Fn.phiDiv 0 ⟨_, ⟨x, hx0, rfl⟩⟩ - (LinearMap.range (LinearMap.lsmul ℤ_[5] ℤ_[5]
      ((5 : ℤ_[5]) ^ n))).mkQ x = 0
    rw [hphi, show F.phiDiv 0 ⟨x, hx0⟩ = x by simp [F], sub_self]) bot_le
  rw [(Submodule.quotEquivOfEq _ _ hbotFn).length_eq,
    (Submodule.quotEquivOfEqBot ⊥ rfl).length_eq, hlen_mod n]

end WitnessesAndSharpness

end PaperLib.PrismaticDieudonne

end
