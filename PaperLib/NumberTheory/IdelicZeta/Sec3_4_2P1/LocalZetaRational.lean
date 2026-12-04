/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P1.RelativeOneLine
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P1.UnramifiedLocalZeta
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P1.VerticalStripRegularization

import PaperLib.NumberTheory.LocalField.FourierPlancherel
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Dirichlet
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Rationality and Vertical Periodicity of Nonarchimedean Local Zeta Integrals

For a number field `K`, a finite place `v` of `K`, a local Schwartz--Bruhat test function
`f : LocalSchwartzBruhat K v`, and a Hecke character `χ : HeckeCharacter K`, this module studies
the local Tate zeta integral `localZetaIntegral f (componentParam χ s)` for arbitrary `f` and
arbitrary (possibly ramified) `χ`.

Specifically, we establish:
1. Compact valuation-ball support (`supportLevel f`) and constancy around `0` (`constLevel f`) for
   every `f : LocalSchwartzBruhat K v`.
2. Valuation-shell decomposition and ramified orthogonality: when `χ.conductorExponent v ≠ 0`,
   integrating `χ.finiteComponent v` over `unitFiltration (v.adicCompletion K) 0` or any valuation
   shell vanishes; for all `f` and `χ` with `0 < χ.shift`, the Tate integrand is integrable on
   `K_vˣ` with respect to `localMulHaar`.
3. Cleared Laurent-polynomial structure `localZetaCleared f χ s`: when `χ.shift = 0` and
   `0 < s.re`, multiplying `localZetaIntegral f (componentParam χ s)` by `1 - χ(v) N(v)^{-s}`
   (when unramified at `v`) yields the finite Laurent polynomial `localZetaCleared f χ s` in
   `N(v)^{-s}` (and no Euler denominator appears when `χ` is ramified at `v`). Consequently
   `localZetaCleared f χ` is entire, vertically periodic, and satisfies
   `IsVerticalStripDerivBoundedOn` on every closed vertical strip `a ≤ Re s ≤ b`.

## Main declarations

* `IdelicZeta.LocalSchwartzBruhat.supportLevel`,
  `IdelicZeta.LocalSchwartzBruhat.constLevel`: compact valuation-ball support and zero-neighborhood
  constancy levels of a local Schwartz--Bruhat function.
* `IdelicZeta.valShell`, `IdelicZeta.setIntegral_unitFiltration_zero_finiteComponent_eq_zero`,
  `IdelicZeta.setIntegral_valShell_finiteComponent_eq_zero`: valuation shells in `K_vˣ` and
  ramified character orthogonality.
* `IdelicZeta.integrable_localSchwartzBruhat_mul_finiteComponent`,
  `IdelicZeta.integrable_localSchwartzBruhat_mul_finiteComponent_of_apply_zero`: unconditional
  local zeta integrability for `χ.shift > 0` (and for all `χ` when `f 0 = 0`).
* `IdelicZeta.localZetaShellCoeff`, `IdelicZeta.localZetaWindow`, `IdelicZeta.localZetaCleared`,
  `IdelicZeta.differentiable_localZetaCleared`,
  `IdelicZeta.isVerticalStripDerivBoundedOn_localZetaCleared`,
  `IdelicZeta.localZetaIntegral_componentParam_eq`,
  `IdelicZeta.localZetaIntegral_spherical_of_conductorExponent_ne_zero`,
  `IdelicZeta.continuousOn_localZetaIntegral_componentParam`: entire cleared local zeta functions
  and vertical-strip derivative bounds.
* `IdelicZeta.localZetaIntegral_rat_nonSpherical_witness`,
  `IdelicZeta.exists_ramified_localZetaIntegral_rat_witness`: non-spherical and ramified concrete
  witnesses on `ℚ`.
-/

public noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory NumberField
  Set TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter Topology
  ValuativeRel
open scoped ENNReal NNReal NNRat NumberField Pointwise WithZero

namespace IdelicZeta

private lemma adicCompletionIntegers_eq_integer {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletionIntegers K : Set (v.adicCompletion K)) =
      (𝒪[v.adicCompletion K] : Set (v.adicCompletion K)) := by
  ext x
  rw [SetLike.mem_coe, SetLike.mem_coe,
    HeightOneSpectrum.integer_eq_adicCompletionIntegers v, ValuationSubring.mem_toSubring]

section SupportAndConstancy

variable {K : Type*} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}

private lemma isOpen_valuationBall (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) :
    IsOpen (TauCeti.valuationBall (v.adicCompletion K) n) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := v.adicCompletion K) (.ofAdd 1)
  rw [TauCeti.valuationBall_eq_smul_integer hϖ n]
  exact Valuation.isOpen_integer.smul₀ ((ϖ ^ n : (v.adicCompletion K)ˣ).ne_zero)

private lemma valuationBall_antitone (v : HeightOneSpectrum (𝓞 K)) :
    Antitone (TauCeti.valuationBall (v.adicCompletion K)) := by
  intro m n hmn x hx
  rcases hx with rfl | hx
  · exact Or.inl rfl
  · exact Or.inr ((WithZero.exp_le_exp.mpr hmn).trans hx)

private lemma exists_mem_valuationBall (x : v.adicCompletion K) :
    ∃ n : ℤ, x ∈ TauCeti.valuationBall (v.adicCompletion K) n := by
  obtain ⟨n, hn⟩ := TauCeti.exists_mem_localLatticeBox (F := v.adicCompletion K) (fun _ : Fin 1 ↦ x)
  exact ⟨n, (TauCeti.mem_localLatticeBox_iff.mp hn) 0⟩

private lemma exists_valuationBall_subset_of_mem_nhds_zero {U : Set (v.adicCompletion K)}
    (hU : U ∈ 𝓝 (0 : v.adicCompletion K)) :
    ∃ n : ℤ, TauCeti.valuationBall (v.adicCompletion K) n ⊆ U := by
  let e : (Fin 1 → v.adicCompletion K) ≃ₜ v.adicCompletion K :=
    Homeomorph.funUnique (Fin 1) (v.adicCompletion K)
  have he0 : e 0 = 0 := rfl
  have hpre : e ⁻¹' U ∈ 𝓝 (0 : Fin 1 → v.adicCompletion K) := by
    refine e.continuous.continuousAt.preimage_mem_nhds ?_
    simpa [he0] using hU
  obtain ⟨n, hn⟩ := TauCeti.exists_localLatticeBox_subset_of_mem_nhds_zero hpre
  refine ⟨n, fun x hx ↦ ?_⟩
  have hx' : (fun _ : Fin 1 ↦ x) ∈
      (TauCeti.localLatticeBox (v.adicCompletion K) 1 n : Set (Fin 1 → v.adicCompletion K)) :=
    TauCeti.mem_localLatticeBox_iff.mpr fun _ ↦ hx
  have hx'' := hn hx'
  simpa [Set.mem_preimage, e] using hx''

private lemma exists_support_subset_valuationBall (f : LocalSchwartzBruhat K v) :
    ∃ m : ℕ, tsupport (f : v.adicCompletion K → ℂ) ⊆
      TauCeti.valuationBall (v.adicCompletion K) (-(m : ℤ)) := by
  classical
  have hcov : tsupport (f : v.adicCompletion K → ℂ) ⊆
      ⋃ m : ℕ, TauCeti.valuationBall (v.adicCompletion K) (-(m : ℤ)) := by
    intro x _
    obtain ⟨n, hn⟩ := exists_mem_valuationBall x
    refine Set.mem_iUnion.mpr ⟨(-n).toNat, ?_⟩
    exact valuationBall_antitone v (by omega : -((-n).toNat : ℤ) ≤ n) hn
  obtain ⟨s, hs⟩ := f.hasCompactSupport.isCompact.elim_finite_subcover
    (fun m : ℕ ↦ TauCeti.valuationBall (v.adicCompletion K) (-(m : ℤ)))
    (fun m ↦ isOpen_valuationBall v (-(m : ℤ))) hcov
  refine ⟨s.sup id, fun x hx ↦ ?_⟩
  rcases Set.mem_iUnion.mp (hs hx) with ⟨m, hm⟩
  rcases Set.mem_iUnion.mp hm with ⟨hm_s, hxm⟩
  exact valuationBall_antitone v
    (Int.neg_le_neg (by exact_mod_cast Finset.le_sup (f := id) hm_s)) hxm

private lemma exists_const_on_valuationBall (f : LocalSchwartzBruhat K v) :
    ∃ l : ℕ, ∀ x ∈ TauCeti.valuationBall (v.adicCompletion K) (l : ℤ), f x = f 0 := by
  obtain ⟨n, hn⟩ := exists_valuationBall_subset_of_mem_nhds_zero
    (f.isLocallyConstant.eventually_eq 0)
  refine ⟨n.toNat, fun x hx ↦ hn ?_⟩
  exact valuationBall_antitone v (by omega : n ≤ (n.toNat : ℤ)) hx

namespace LocalSchwartzBruhat

/-- The least nonnegative integer `m` such that the support of `f` lies in `B_v(-m)`. -/
def supportLevel (f : LocalSchwartzBruhat K v) : ℕ :=
  @Nat.find (fun m : ℕ ↦ tsupport (f : v.adicCompletion K → ℂ) ⊆
      TauCeti.valuationBall (v.adicCompletion K) (-(m : ℤ)))
    (Classical.decPred _) (exists_support_subset_valuationBall f)

/-- The support of `f` is contained in `B_v(-supportLevel f)`. -/
theorem tsupport_subset_valuationBall_supportLevel (f : LocalSchwartzBruhat K v) :
    tsupport (f : v.adicCompletion K → ℂ) ⊆
      TauCeti.valuationBall (v.adicCompletion K) (-(supportLevel f : ℤ)) := by
  classical
  exact @Nat.find_spec (fun m : ℕ ↦ tsupport (f : v.adicCompletion K → ℂ) ⊆
      TauCeti.valuationBall (v.adicCompletion K) (-(m : ℤ)))
    (Classical.decPred _) (exists_support_subset_valuationBall f)

/-- For any unit `u ∈ K_vˣ` with normalized valuation strictly less than `-supportLevel f`,
`f u = 0`. -/
theorem apply_eq_zero_of_toAdd_lt_neg_supportLevel (f : LocalSchwartzBruhat K v)
    {u : (v.adicCompletion K)ˣ}
    (hu : (TauCeti.normalizedValuation (v.adicCompletion K) u).toAdd < -(supportLevel f : ℤ)) :
    f (u : v.adicCompletion K) = 0 := by
  by_contra hne
  have hmem : (u : v.adicCompletion K) ∈ tsupport (f : v.adicCompletion K → ℂ) :=
    subset_tsupport _ hne
  have hball := f.tsupport_subset_valuationBall_supportLevel hmem
  rw [TauCeti.mem_valuationBall_iff, or_iff_right u.ne_zero] at hball
  have hc := TauCeti.normalizedValuationWithZero_coe u
  rw [hc, WithZero.exp_eq_coe_ofAdd, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, toAdd_ofAdd] at hball
  omega

/-- The support level of the zero local Schwartz--Bruhat function is `0`. -/
@[simp]
theorem supportLevel_zero : supportLevel (0 : LocalSchwartzBruhat K v) = 0 := by
  classical
  rw [supportLevel, Nat.find_eq_zero]
  intro x hx
  have h0 : tsupport ((0 : LocalSchwartzBruhat K v) : v.adicCompletion K → ℂ) = ∅ := by
    simp [show ((0 : LocalSchwartzBruhat K v) : v.adicCompletion K → ℂ) = 0 from rfl]
  rw [h0] at hx
  exact hx.elim

/-- The support level of the spherical function `1_{𝒪_{K_v}}` is `0`. -/
@[simp]
theorem supportLevel_spherical (v : HeightOneSpectrum (𝓞 K)) :
    supportLevel (spherical (K := K) v) = 0 := by
  classical
  rw [supportLevel, Nat.find_eq_zero]
  rw [Nat.cast_zero, neg_zero, TauCeti.valuationBall_zero]
  have hsub : Function.support (spherical (K := K) v : v.adicCompletion K → ℂ) ⊆
      (𝒪[v.adicCompletion K] : Set (v.adicCompletion K)) := by
    intro x hx
    rw [Function.mem_support, spherical_apply] at hx
    have hmem : x ∈ (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
      by_contra hnot
      exact hx (Set.indicator_of_notMem hnot _)
    rwa [adicCompletionIntegers_eq_integer v] at hmem
  have hcomp : IsCompact (𝒪[v.adicCompletion K] : Set (v.adicCompletion K)) :=
    IsNonarchimedeanLocalField.isCompact_closedBall (v.adicCompletion K) 1
  exact closure_minimal hsub hcomp.isClosed

/-- The least nonnegative integer `l` such that `f x = f 0` on `B_v(l)`. -/
def constLevel (f : LocalSchwartzBruhat K v) : ℕ :=
  @Nat.find (fun l : ℕ ↦ ∀ x ∈ TauCeti.valuationBall (v.adicCompletion K) (l : ℤ), f x = f 0)
    (Classical.decPred _) (exists_const_on_valuationBall f)

/-- `f x = f 0` for every `x ∈ B_v(constLevel f)`. -/
theorem apply_eq_apply_zero_of_mem_valuationBall_constLevel (f : LocalSchwartzBruhat K v)
    {x : v.adicCompletion K}
    (hx : x ∈ TauCeti.valuationBall (v.adicCompletion K) (constLevel f : ℤ)) :
    f x = f 0 := by
  classical
  exact @Nat.find_spec
    (fun l : ℕ ↦ ∀ y ∈ TauCeti.valuationBall (v.adicCompletion K) (l : ℤ), f y = f 0)
    (Classical.decPred _) (exists_const_on_valuationBall f) x hx

/-- For any unit `u ∈ K_vˣ` with normalized valuation at least `constLevel f`, `f u = f 0`. -/
theorem apply_eq_apply_zero_of_constLevel_le_toAdd (f : LocalSchwartzBruhat K v)
    {u : (v.adicCompletion K)ˣ}
    (hu : (constLevel f : ℤ) ≤ (TauCeti.normalizedValuation (v.adicCompletion K) u).toAdd) :
    f (u : v.adicCompletion K) = f 0 := by
  refine f.apply_eq_apply_zero_of_mem_valuationBall_constLevel ?_
  rw [TauCeti.mem_valuationBall_iff]
  right
  rw [TauCeti.normalizedValuationWithZero_coe u, WithZero.exp_eq_coe_ofAdd,
    WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_ofAdd]
  exact hu

/-- The constancy level of the zero local Schwartz--Bruhat function is `0`. -/
@[simp]
theorem constLevel_zero : constLevel (0 : LocalSchwartzBruhat K v) = 0 := by
  classical
  rw [constLevel, Nat.find_eq_zero]
  intro x _
  rfl

/-- The constancy level of the spherical function `1_{𝒪_{K_v}}` is `0`. -/
@[simp]
theorem constLevel_spherical (v : HeightOneSpectrum (𝓞 K)) :
    constLevel (spherical (K := K) v) = 0 := by
  classical
  rw [constLevel, Nat.find_eq_zero]
  intro x hx
  rw [Nat.cast_zero, TauCeti.valuationBall_zero, ← adicCompletionIntegers_eq_integer v] at hx
  have h0mem : (0 : v.adicCompletion K) ∈ (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    zero_mem _
  simp [spherical_apply, hx, h0mem]

end LocalSchwartzBruhat

end SupportAndConstancy

/-! ### Valuation Shells, Ramified Orthogonality, and Local Zeta Integrability -/

section ShellDecomposition

variable {K : Type*} [Field K] [NumberField K]

/-- The `n`-th multiplicative valuation shell in `K_vˣ`, consisting of units of normalized
valuation `n`. -/
def valShell (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) : Set (v.adicCompletion K)ˣ :=
  {u : (v.adicCompletion K)ˣ | (TauCeti.normalizedValuation (v.adicCompletion K) u).toAdd = n}

/-- Defining formula for `valShell`. -/
theorem valShell_def (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) :
    valShell v n =
      {u : (v.adicCompletion K)ˣ |
        (TauCeti.normalizedValuation (v.adicCompletion K) u).toAdd = n} := by
  rfl

/-- Membership characterization for `valShell`. -/
@[simp]
theorem mem_valShell_iff {v : HeightOneSpectrum (𝓞 K)} {n : ℤ} {u : (v.adicCompletion K)ˣ} :
    u ∈ valShell v n ↔ (TauCeti.normalizedValuation (v.adicCompletion K) u).toAdd = n :=
  Iff.rfl

/-- Every valuation shell `valShell v n` is open in `K_vˣ`. -/
theorem isOpen_valShell (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) : IsOpen (valShell v n) := by
  have hpre : valShell v n =
      TauCeti.normalizedValuation (v.adicCompletion K) ⁻¹' {Multiplicative.ofAdd n} := by
    ext u
    simp only [mem_valShell_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ Multiplicative.toAdd.injective (h.trans (toAdd_ofAdd _).symm),
      fun h ↦ by rw [h, toAdd_ofAdd]⟩
  exact hpre ▸ (isOpen_discrete _).preimage
    (TauCeti.continuous_normalizedValuation (v.adicCompletion K))

/-- A valuation shell `valShell v n` is the coset `ϖ^n • U(K_v, 0)` for any uniformizer `ϖ`. -/
theorem valShell_eq_smul_unitFiltration {v : HeightOneSpectrum (𝓞 K)} {ϖ : (v.adicCompletion K)ˣ}
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion K) ϖ) (n : ℤ) :
    valShell v n = (ϖ ^ n) • (TauCeti.unitFiltration (v.adicCompletion K) 0 :
      Set (v.adicCompletion K)ˣ) := by
  have hϖ' : TauCeti.normalizedValuation (v.adicCompletion K) ϖ = .ofAdd 1 :=
    (TauCeti.isUniformizer_def ϖ).mp hϖ
  ext u
  simp only [mem_valShell_iff, Set.mem_smul_set, SetLike.mem_coe, ← TauCeti.ker_normalizedValuation,
    MonoidHom.mem_ker]
  refine ⟨fun hu ↦ ⟨(ϖ ^ n)⁻¹ * u, ?_, by simp [smul_eq_mul]⟩, fun ⟨w, hw, hwu⟩ ↦ ?_⟩
  · rw [map_mul, map_inv, TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ', ← ofAdd_neg,
      ← ofAdd_toAdd (TauCeti.normalizedValuation (v.adicCompletion K) u), hu, ← ofAdd_add,
      neg_add_cancel, ofAdd_zero]
  · subst hwu
    rw [smul_eq_mul, map_mul, TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ', hw, mul_one,
      toAdd_ofAdd]

/-- Every valuation shell `valShell v n` is compact in `K_vˣ`. -/
theorem isCompact_valShell (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) : IsCompact (valShell v n) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
  rw [valShell_eq_smul_unitFiltration hϖ n]
  exact (TauCeti.isCompact_unitFiltration 0).image (by fun_prop)

/-- Every valuation shell `valShell v n` has normalized multiplicative Haar measure `1`. -/
@[simp]
theorem localMulHaar_valShell (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ] (n : ℤ) :
    TauCeti.localMulHaar (v.adicCompletion K) (valShell v n) = 1 :=
  TauCeti.localMulHaar_setOf_toAdd_eq n

private lemma pairwiseDisjoint_valShell (v : HeightOneSpectrum (𝓞 K)) :
    Pairwise (Function.onFun Disjoint (valShell v)) :=
  fun _ _ hmn ↦ Set.disjoint_left.mpr fun _ hm hn ↦ hmn (hm.symm.trans hn)

private lemma iUnion_valShell_eq_univ (v : HeightOneSpectrum (𝓞 K)) :
    (⋃ n : ℤ, valShell v n) = Set.univ := by
  ext u
  simp only [Set.mem_iUnion, mem_valShell_iff, Set.mem_univ, iff_true]
  exact ⟨_, rfl⟩

private lemma normalizedAbsoluteValue_eq_absNorm_zpow_on_valShell
    {v : HeightOneSpectrum (𝓞 K)} {n : ℤ} {u : (v.adicCompletion K)ˣ} (hu : u ∈ valShell v n) :
    (TauCeti.normalizedAbsoluteValue (v.adicCompletion K) u : ℝ) =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-n : ℤ) := by
  rw [TauCeti.normalizedAbsoluteValue_coe, mem_valShell_iff.mp hu, NNRat.cast_zpow,
    NNRat.cast_natCast, HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm]

private lemma cpow_normalizedAbsoluteValue_on_valShell {v : HeightOneSpectrum (𝓞 K)}
    {n : ℤ} {u : (v.adicCompletion K)ˣ} (hu : u ∈ valShell v n) (s : ℂ) :
    ((TauCeti.normalizedAbsoluteValue (v.adicCompletion K) u : ℝ) : ℂ) ^ s =
      ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ n := by
  have hq_pos : (0 : ℝ) < Ideal.absNorm v.asIdeal :=
    lt_trans zero_lt_one (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have hq_ne : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
  rw [normalizedAbsoluteValue_eq_absNorm_zpow_on_valShell hu]
  have hpow_pos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ (-n : ℤ) := zpow_pos hq_pos _
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpow_pos.ne'),
    Complex.cpow_def_of_ne_zero hq_ne, ← Complex.exp_int_mul,
    ← Complex.ofReal_log hpow_pos.le, Real.log_zpow,
    ← Complex.ofReal_natCast, ← Complex.ofReal_log hq_pos.le]
  push_cast
  congr 1
  ring

/-- **Ramified character orthogonality on `U(K_v, 0)`:** if `χ` is ramified at `v`
(`χ.conductorExponent v ≠ 0`), then the integral of `χ.finiteComponent v` over
`unitFiltration (v.adicCompletion K) 0` vanishes. -/
theorem setIntegral_unitFiltration_zero_finiteComponent_eq_zero
    {v : HeightOneSpectrum (𝓞 K)} [MeasurableSpace (v.adicCompletion K)ˣ]
    [BorelSpace (v.adicCompletion K)ˣ]
    {χ : HeckeCharacter K} (hram : χ.conductorExponent v ≠ 0) :
    ∫ u in (TauCeti.unitFiltration (v.adicCompletion K) 0 : Set (v.adicCompletion K)ˣ),
      (χ.finiteComponent v u : ℂ) ∂(TauCeti.localMulHaar (v.adicCompletion K)) = 0 := by
  have hnt : ∃ u₀ ∈ TauCeti.unitFiltration (v.adicCompletion K) 0, χ.finiteComponent v u₀ ≠ 1 := by
    by_contra htriv
    push Not at htriv
    exact hram ((χ.conductorExponent_eq_zero_iff v).mpr htriv)
  obtain ⟨u₀, hu₀, hχu₀⟩ := hnt
  let U₀ : Set (v.adicCompletion K)ˣ := (TauCeti.unitFiltration (v.adicCompletion K) 0 : Set _)
  let h : (v.adicCompletion K)ˣ → ℂ := U₀.indicator (fun u ↦ (χ.finiteComponent v u : ℂ))
  have hU₀_meas : MeasurableSet U₀ := (TauCeti.isOpen_unitFiltration 0).measurableSet
  have hU₀_int : Integrable h (TauCeti.localMulHaar (v.adicCompletion K)) := by
    rw [integrable_indicator_iff hU₀_meas]
    exact (Units.continuous_val.comp
      (χ.finiteComponent v).continuous).continuousOn.integrableOn_compact
      (TauCeti.isCompact_unitFiltration 0)
  have hleft : (fun u ↦ h (u₀ * u)) = fun u ↦ (χ.finiteComponent v u₀ : ℂ) * h u := by
    ext u
    have hmem : u₀ * u ∈ U₀ ↔ u ∈ U₀ := by
      constructor
      · intro hmul
        simpa [U₀] using (TauCeti.unitFiltration (v.adicCompletion K) 0).mul_mem
          ((TauCeti.unitFiltration (v.adicCompletion K) 0).inv_mem hu₀) hmul
      · intro hu
        exact (TauCeti.unitFiltration (v.adicCompletion K) 0).mul_mem hu₀ hu
    by_cases hu : u ∈ U₀
    · simp only [h, Set.indicator_of_mem hu, Set.indicator_of_mem (hmem.mpr hu), map_mul,
        Units.val_mul]
    · simp only [h, Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hmem.mp hu), mul_zero]
  have hint_eq := MeasureTheory.integral_mul_left_eq_self
    (μ := TauCeti.localMulHaar (v.adicCompletion K)) h u₀
  rw [hleft, integral_const_mul] at hint_eq
  have hne : (χ.finiteComponent v u₀ : ℂ) - 1 ≠ 0 := by
    intro h
    apply hχu₀
    ext
    exact sub_eq_zero.mp h
  have hzero : ((χ.finiteComponent v u₀ : ℂ) - 1) *
      (∫ u, h u ∂TauCeti.localMulHaar (v.adicCompletion K)) = 0 := by
    linear_combination hint_eq
  have hI0 : ∫ u, h u ∂TauCeti.localMulHaar (v.adicCompletion K) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hne
  rwa [integral_indicator hU₀_meas] at hI0

/-- **Ramified character orthogonality on valuation shells:** if `χ` is ramified at `v`
(`χ.conductorExponent v ≠ 0`), then the integral of `χ.finiteComponent v` over every valuation
shell `valShell v n` vanishes. -/
theorem setIntegral_valShell_finiteComponent_eq_zero
    {v : HeightOneSpectrum (𝓞 K)} [MeasurableSpace (v.adicCompletion K)ˣ]
    [BorelSpace (v.adicCompletion K)ˣ]
    {χ : HeckeCharacter K} (hram : χ.conductorExponent v ≠ 0) (n : ℤ) :
    ∫ u in valShell v n,
      (χ.finiteComponent v u : ℂ) ∂(TauCeti.localMulHaar (v.adicCompletion K)) = 0 := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
  let U₀ : Set (v.adicCompletion K)ˣ := (TauCeti.unitFiltration (v.adicCompletion K) 0 : Set _)
  let h : (v.adicCompletion K)ˣ → ℂ := U₀.indicator (fun u ↦ (χ.finiteComponent v u : ℂ))
  have h_eq : Set.indicator (valShell v n) (fun u ↦ (χ.finiteComponent v u : ℂ)) =
      fun u ↦ (χ.finiteComponent v (ϖ ^ n) : ℂ) * h ((ϖ ^ n)⁻¹ * u) := by
    ext u
    have hmem : (ϖ ^ n)⁻¹ * u ∈ U₀ ↔ u ∈ valShell v n := by
      rw [valShell_eq_smul_unitFiltration hϖ n, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
    by_cases hu : u ∈ valShell v n
    · simp only [h, Set.indicator_of_mem hu, Set.indicator_of_mem (hmem.mpr hu)]
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left]
    · simp only [h, Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hmem.mp hu), mul_zero]
  rw [← integral_indicator (isOpen_valShell v n).measurableSet, h_eq, integral_const_mul,
    integral_mul_left_eq_self (μ := TauCeti.localMulHaar (v.adicCompletion K)) h (ϖ ^ n)⁻¹,
    integral_indicator (TauCeti.isOpen_unitFiltration 0).measurableSet,
    setIntegral_unitFiltration_zero_finiteComponent_eq_zero hram, mul_zero]

/-- On every single valuation shell `valShell v n`, the Tate integrand
`u ↦ f u * χ.finiteComponent v u` is integrable for arbitrary `f` and `χ`. -/
theorem integrableOn_valShell_localSchwartzBruhat_mul_finiteComponent
    {v : HeightOneSpectrum (𝓞 K)} [MeasurableSpace (v.adicCompletion K)ˣ]
    [BorelSpace (v.adicCompletion K)ˣ]
    (f : LocalSchwartzBruhat K v) (χ : HeckeCharacter K) (n : ℤ) :
    IntegrableOn
      (fun u : (v.adicCompletion K)ˣ ↦ f (u : v.adicCompletion K) * (χ.finiteComponent v u : ℂ))
      (valShell v n) (TauCeti.localMulHaar (v.adicCompletion K)) := by
  have hcont : Continuous
      (fun u : (v.adicCompletion K)ˣ ↦ f (u : v.adicCompletion K) * (χ.finiteComponent v u : ℂ)) :=
    (f.isLocallyConstant.continuous.comp Units.continuous_val).mul
      (Units.continuous_val.comp (χ.finiteComponent v).continuous)
  exact hcont.continuousOn.integrableOn_compact (isCompact_valShell v n)

private lemma integrableOn_tail_localSchwartzBruhat_mul_finiteComponent
    {v : HeightOneSpectrum (𝓞 K)} [MeasurableSpace (v.adicCompletion K)ˣ]
    [BorelSpace (v.adicCompletion K)ˣ]
    (f : LocalSchwartzBruhat K v) {χ : HeckeCharacter K} (hσ : 0 < χ.shift) :
    IntegrableOn
      (fun u : (v.adicCompletion K)ˣ ↦ f (u : v.adicCompletion K) * (χ.finiteComponent v u : ℂ))
      (⋃ k : ℕ, valShell v ((f.constLevel + k : ℕ) : ℤ))
      (TauCeti.localMulHaar (v.adicCompletion K)) := by
  let S : ℕ → Set (v.adicCompletion K)ˣ := fun k ↦ valShell v ((f.constLevel + k : ℕ) : ℤ)
  have hS_meas (k : ℕ) : MeasurableSet (S k) := (isOpen_valShell v _).measurableSet
  have hnorm_k (k : ℕ) {u : (v.adicCompletion K)ˣ} (hu : u ∈ S k) :
      ‖f (u : v.adicCompletion K) * (χ.finiteComponent v u : ℂ)‖ =
        ‖f 0‖ * ((Ideal.absNorm v.asIdeal : ℝ) ^ (-χ.shift)) ^ (f.constLevel + k) := by
    have hconst := f.apply_eq_apply_zero_of_constLevel_le_toAdd (u := u)
      (by simp only [S, mem_valShell_iff] at hu; omega)
    rw [hconst, norm_mul, norm_finiteComponent_apply_eq_rpow_shift,
      normalizedAbsoluteValue_eq_absNorm_zpow_on_valShell hu]
    have hq_pos : (0 : ℝ) < Ideal.absNorm v.asIdeal :=
      lt_trans zero_lt_one (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
    rw [← Real.rpow_intCast _ (-((f.constLevel + k : ℕ) : ℤ)), ← Real.rpow_mul hq_pos.le,
      Int.cast_neg, Int.cast_natCast, neg_mul, mul_comm _ χ.shift, ← neg_mul,
      Real.rpow_mul hq_pos.le, Real.rpow_natCast]
  have hq1 : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  refine integrableOn_iUnion_of_summable_integral_norm
    (fun k ↦ integrableOn_valShell_localSchwartzBruhat_mul_finiteComponent f χ _) ?_
  have hint_eq :
      (fun k : ℕ ↦ ∫ u in S k,
          ‖f (u : v.adicCompletion K) * (χ.finiteComponent v u : ℂ)‖
            ∂TauCeti.localMulHaar (v.adicCompletion K)) =
        fun k : ℕ ↦ ‖f 0‖ * ((Ideal.absNorm v.asIdeal : ℝ) ^ (-χ.shift)) ^ (f.constLevel + k) := by
    ext k
    rw [setIntegral_congr_fun (hS_meas k) (fun u hu ↦ hnorm_k k hu), setIntegral_const,
      Measure.real, localMulHaar_valShell, ENNReal.toReal_one, one_smul]
  rw [hint_eq]
  have hgeom : Summable (fun k : ℕ ↦ ((Ideal.absNorm v.asIdeal : ℝ) ^ (-χ.shift)) ^ k) :=
    summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr hσ))
  refine (hgeom.mul_left
    (‖f 0‖ * ((Ideal.absNorm v.asIdeal : ℝ) ^ (-χ.shift)) ^ f.constLevel)).congr
    fun k ↦ by rw [pow_add]; ring

/-- **Unconditional local zeta integrability for positive shift:** for every finite place `v`,
every local Schwartz--Bruhat function `f : LocalSchwartzBruhat K v`, and every Hecke character `χ`
with `0 < χ.shift`, `u ↦ f u * χ.finiteComponent v u` is integrable on `K_vˣ`. -/
theorem integrable_localSchwartzBruhat_mul_finiteComponent
    {v : HeightOneSpectrum (𝓞 K)} [MeasurableSpace (v.adicCompletion K)ˣ]
    [BorelSpace (v.adicCompletion K)ˣ]
    (f : LocalSchwartzBruhat K v) {χ : HeckeCharacter K} (hσ : 0 < χ.shift) :
    Integrable
      (fun u : (v.adicCompletion K)ˣ ↦ f (u : v.adicCompletion K) * (χ.finiteComponent v u : ℂ))
      (TauCeti.localMulHaar (v.adicCompletion K)) := by
  let B := {u : (v.adicCompletion K)ˣ |
    (TauCeti.normalizedValuation (v.adicCompletion K) u).toAdd < -(f.supportLevel : ℤ)}
  let W := ⋃ n ∈ Finset.Ico (-(f.supportLevel : ℤ)) (f.constLevel : ℤ), valShell v n
  let T := ⋃ k : ℕ, valShell v ((f.constLevel + k : ℕ) : ℤ)
  have hB : IntegrableOn
      (fun u : (v.adicCompletion K)ˣ ↦ f (u : v.adicCompletion K) * (χ.finiteComponent v u : ℂ))
      B (TauCeti.localMulHaar (v.adicCompletion K)) := by
    refine (integrableOn_zero (μ := TauCeti.localMulHaar (v.adicCompletion K)) (s := B)).congr_fun
      (fun u hu ↦ by simp [f.apply_eq_zero_of_toAdd_lt_neg_supportLevel hu]) ?_
    have hpre : B = TauCeti.normalizedValuation (v.adicCompletion K) ⁻¹'
        {α : Multiplicative ℤ | α.toAdd < -(f.supportLevel : ℤ)} := by
      ext u; rfl
    exact (hpre ▸ (isOpen_discrete _).preimage
      (TauCeti.continuous_normalizedValuation (v.adicCompletion K))).measurableSet
  have hW : IntegrableOn
      (fun u : (v.adicCompletion K)ˣ ↦ f (u : v.adicCompletion K) * (χ.finiteComponent v u : ℂ))
      W (TauCeti.localMulHaar (v.adicCompletion K)) := by
    rw [integrableOn_finset_iUnion]
    intro n _
    exact integrableOn_valShell_localSchwartzBruhat_mul_finiteComponent f χ n
  have hT := integrableOn_tail_localSchwartzBruhat_mul_finiteComponent f hσ
  have huniv : Set.univ = (B ∪ W) ∪ T := by
    ext u
    simp only [Set.mem_univ, Set.mem_union, B, W, T, Set.mem_iUnion, Finset.mem_Ico,
      mem_valShell_iff, true_iff]
    set n := (TauCeti.normalizedValuation (v.adicCompletion K) u).toAdd
    by_cases h1 : n < -(f.supportLevel : ℤ)
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : n < (f.constLevel : ℤ)
      · exact Or.inl (Or.inr ⟨n, ⟨not_lt.mp h1, h2⟩, rfl⟩)
      · exact Or.inr ⟨(n - (f.constLevel : ℤ)).toNat, by omega⟩
  rw [← integrableOn_univ, huniv]
  exact (hB.union hW).union hT

/-- If `f 0 = 0`, then `u ↦ f u * χ.finiteComponent v u` has compact support in `K_vˣ` and is
integrable for every Hecke character `χ`, without any condition on `χ.shift`. -/
theorem integrable_localSchwartzBruhat_mul_finiteComponent_of_apply_zero
    {v : HeightOneSpectrum (𝓞 K)} [MeasurableSpace (v.adicCompletion K)ˣ]
    [BorelSpace (v.adicCompletion K)ˣ]
    {f : LocalSchwartzBruhat K v} (hf0 : f 0 = 0) (χ : HeckeCharacter K) :
    Integrable
      (fun u : (v.adicCompletion K)ˣ ↦ f (u : v.adicCompletion K) * (χ.finiteComponent v u : ℂ))
      (TauCeti.localMulHaar (v.adicCompletion K)) := by
  let W := ⋃ n ∈ Finset.Ico (-(f.supportLevel : ℤ)) (f.constLevel : ℤ), valShell v n
  let C := Wᶜ
  have hW : IntegrableOn
      (fun u : (v.adicCompletion K)ˣ ↦ f (u : v.adicCompletion K) * (χ.finiteComponent v u : ℂ))
      W (TauCeti.localMulHaar (v.adicCompletion K)) :=
    integrableOn_finset_iUnion.mpr fun n _ ↦
      integrableOn_valShell_localSchwartzBruhat_mul_finiteComponent f χ n
  have hW_meas : MeasurableSet W :=
    Finset.measurableSet_biUnion _ fun n _ ↦ (isOpen_valShell v n).measurableSet
  have hC : IntegrableOn
      (fun u : (v.adicCompletion K)ˣ ↦ f (u : v.adicCompletion K) * (χ.finiteComponent v u : ℂ))
      C (TauCeti.localMulHaar (v.adicCompletion K)) := by
    refine (integrableOn_zero (μ := TauCeti.localMulHaar (v.adicCompletion K)) (s := C)).congr_fun
      (fun u hu ↦ ?_) hW_meas.compl
    simp only [C, W, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_Ico, mem_valShell_iff,
      not_exists] at hu
    set n := (TauCeti.normalizedValuation (v.adicCompletion K) u).toAdd
    by_cases h1 : n < -(f.supportLevel : ℤ)
    · simp [f.apply_eq_zero_of_toAdd_lt_neg_supportLevel h1]
    · have h2 : (f.constLevel : ℤ) ≤ n := by
        by_contra hlt
        exact hu n ⟨not_lt.mp h1, not_le.mp hlt⟩ rfl
      simp [f.apply_eq_apply_zero_of_constLevel_le_toAdd h2, hf0]
  rw [← integrableOn_univ, ← Set.union_compl_self W]
  exact hW.union hC

/-- When `χ` is ramified at `v` and `0 < χ.shift`, the local zeta integral of the spherical
function vanishes identically. -/
theorem localZetaIntegral_spherical_of_conductorExponent_ne_zero
    {v : HeightOneSpectrum (𝓞 K)} [MeasurableSpace (v.adicCompletion K)ˣ]
    [BorelSpace (v.adicCompletion K)ˣ]
    {χ : HeckeCharacter K} (hram : χ.conductorExponent v ≠ 0) (hσ : 0 < χ.shift) :
    localZetaIntegral (LocalSchwartzBruhat.spherical v) χ = 0 := by
  have hint := integrable_localSchwartzBruhat_mul_finiteComponent
    (LocalSchwartzBruhat.spherical v) hσ
  have hu : (fun u : (v.adicCompletion K)ˣ ↦
      LocalSchwartzBruhat.spherical v (u : v.adicCompletion K) * (χ.finiteComponent v u : ℂ)) =
      (⋃ n : ℕ, valShell v (n : ℤ)).indicator (fun u ↦ (χ.finiteComponent v u : ℂ)) := by
    ext u
    have hmem : (u : v.adicCompletion K) ∈ (v.adicCompletionIntegers K : Set (v.adicCompletion K)) ↔
        u ∈ ⋃ n : ℕ, valShell v (n : ℤ) := by
      rw [adicCompletionIntegers_eq_integer v, SetLike.mem_coe,
        ← TauCeti.mem_integralUnitsLocus_iff_coe_mem_integer, TauCeti.mem_integralUnitsLocus_iff]
      simp only [Set.mem_iUnion, mem_valShell_iff]
      exact ⟨fun h ↦ ⟨(TauCeti.normalizedValuation (v.adicCompletion K) u).toAdd.toNat,
        (Int.toNat_of_nonneg h).symm⟩, fun ⟨n, hn⟩ ↦ hn ▸ Int.natCast_nonneg n⟩
    by_cases hu' : u ∈ ⋃ n : ℕ, valShell v (n : ℤ)
    · rw [Set.indicator_of_mem hu', LocalSchwartzBruhat.spherical_apply,
        Set.indicator_of_mem (hmem.mpr hu'), one_mul]
    · rw [Set.indicator_of_notMem hu', LocalSchwartzBruhat.spherical_apply,
        Set.indicator_of_notMem (mt hmem.mp hu'), zero_mul]
  rw [localZetaIntegral_def, hu]
  have hS_meas (n : ℕ) : MeasurableSet (valShell v (n : ℤ)) := (isOpen_valShell v _).measurableSet
  have hint_ind : IntegrableOn (fun u : (v.adicCompletion K)ˣ ↦ (χ.finiteComponent v u : ℂ))
      (⋃ n : ℕ, valShell v (n : ℤ)) (TauCeti.localMulHaar (v.adicCompletion K)) := by
    rw [← integrable_indicator_iff (MeasurableSet.iUnion hS_meas), ← hu]
    exact hint
  rw [integral_indicator (MeasurableSet.iUnion hS_meas),
    integral_iUnion hS_meas (fun _ _ hmn ↦ pairwiseDisjoint_valShell v (Nat.cast_injective.ne hmn))
      hint_ind]
  simp_rw [setIntegral_valShell_finiteComponent_eq_zero hram]
  simp

end ShellDecomposition

/-! ### Cleared Rational Structure, Vertical Periodicity, and Strip Derivative Bounds -/

section RationalityAndClearing

variable {K : Type*} [Field K] [NumberField K]

/-- The `n`-th valuation-shell Fourier/Tate coefficient of `f : LocalSchwartzBruhat K v` against
`χ.finiteComponent v`. -/
def localZetaShellCoeff {v : HeightOneSpectrum (𝓞 K)}
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    (f : LocalSchwartzBruhat K v) (χ : HeckeCharacter K) (n : ℤ) : ℂ :=
  ∫ u in valShell v n,
    f (u : v.adicCompletion K) * (χ.finiteComponent v u : ℂ)
      ∂(TauCeti.localMulHaar (v.adicCompletion K))

/-- Definitional formula for `localZetaShellCoeff`. -/
theorem localZetaShellCoeff_def {v : HeightOneSpectrum (𝓞 K)}
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    (f : LocalSchwartzBruhat K v) (χ : HeckeCharacter K) (n : ℤ) :
    localZetaShellCoeff f χ n =
      ∫ u in valShell v n,
        f (u : v.adicCompletion K) * (χ.finiteComponent v u : ℂ)
          ∂(TauCeti.localMulHaar (v.adicCompletion K)) := by
  rfl

/-- Finite Laurent window sum of shell integrals from `-supportLevel f` to `constLevel f - 1`. -/
def localZetaWindow {v : HeightOneSpectrum (𝓞 K)}
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    (f : LocalSchwartzBruhat K v) (χ : HeckeCharacter K) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Ico (-(f.supportLevel : ℤ)) (f.constLevel : ℤ),
    localZetaShellCoeff f χ n * ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ n

/-- Definitional formula for `localZetaWindow`. -/
theorem localZetaWindow_def {v : HeightOneSpectrum (𝓞 K)}
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    (f : LocalSchwartzBruhat K v) (χ : HeckeCharacter K) (s : ℂ) :
    localZetaWindow f χ s =
      ∑ n ∈ Finset.Ico (-(f.supportLevel : ℤ)) (f.constLevel : ℤ),
        localZetaShellCoeff f χ n * ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ n := by
  rfl

/-- The Euler-cleared local zeta Laurent polynomial in `N(v)^{-s}`: for unramified `χ` at `v`, it
equals `(1 - χ_unit(v) N(v)^{-s}) Z_v(f, χ |·|^s)`; for ramified `χ` at `v`, it equals
`Z_v(f, χ |·|^s)` directly. -/
def localZetaCleared {v : HeightOneSpectrum (𝓞 K)}
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    (f : LocalSchwartzBruhat K v) (χ : HeckeCharacter K) (s : ℂ) : ℂ :=
  if χ.conductorExponent v = 0 then
    (1 - TauCeti.LFunctions.heckeMultiplicativeWeight χ.unitaryPart v.asIdeal /
        (Ideal.absNorm v.asIdeal : ℂ) ^ s) *
      localZetaWindow f χ s +
    f 0 * (TauCeti.LFunctions.heckeMultiplicativeWeight χ.unitaryPart v.asIdeal /
      (Ideal.absNorm v.asIdeal : ℂ) ^ s) ^ f.constLevel
  else
    localZetaWindow f χ s

/-- Definitional formula for `localZetaCleared`. -/
theorem localZetaCleared_def {v : HeightOneSpectrum (𝓞 K)}
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    (f : LocalSchwartzBruhat K v) (χ : HeckeCharacter K) (s : ℂ) :
    localZetaCleared f χ s =
      if χ.conductorExponent v = 0 then
        (1 - TauCeti.LFunctions.heckeMultiplicativeWeight χ.unitaryPart v.asIdeal /
            (Ideal.absNorm v.asIdeal : ℂ) ^ s) *
          localZetaWindow f χ s +
        f 0 * (TauCeti.LFunctions.heckeMultiplicativeWeight χ.unitaryPart v.asIdeal /
          (Ideal.absNorm v.asIdeal : ℂ) ^ s) ^ f.constLevel
      else
        localZetaWindow f χ s := by
  rfl

/-- For the spherical function at an unramified place, `localZetaCleared` is identically `1`. -/
@[simp]
theorem localZetaCleared_spherical_of_unramified {v : HeightOneSpectrum (𝓞 K)}
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    {χ : HeckeCharacter K} (hχv : χ.conductorExponent v = 0) (s : ℂ) :
    localZetaCleared (LocalSchwartzBruhat.spherical v) χ s = 1 := by
  have hmem : (0 : v.adicCompletion K) ∈ (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    zero_mem _
  simp [localZetaCleared_def, localZetaWindow_def, hχv, LocalSchwartzBruhat.spherical_apply, hmem]

/-- For the spherical function at a ramified place, `localZetaCleared` vanishes identically. -/
@[simp]
theorem localZetaCleared_spherical_of_ramified {v : HeightOneSpectrum (𝓞 K)}
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    {χ : HeckeCharacter K} (hram : χ.conductorExponent v ≠ 0) (s : ℂ) :
    localZetaCleared (LocalSchwartzBruhat.spherical v) χ s = 0 := by
  simp [localZetaCleared_def, localZetaWindow_def, hram]

private lemma absNorm_cpow_neg_ne_zero (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl v.natCast_absNorm_ne_zero)

private lemma differentiable_absNorm_cpow_neg_zpow (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) :
    Differentiable ℂ (fun s : ℂ ↦ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ n) :=
  (differentiable_id.neg.const_cpow (Or.inl v.natCast_absNorm_ne_zero)).zpow
    (Or.inl (absNorm_cpow_neg_ne_zero v))

/-- The cleared local zeta function `localZetaCleared f χ` is entire on `ℂ`. -/
theorem differentiable_localZetaCleared {v : HeightOneSpectrum (𝓞 K)}
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    (f : LocalSchwartzBruhat K v) (χ : HeckeCharacter K) :
    Differentiable ℂ (localZetaCleared f χ) := by
  have hwin : Differentiable ℂ (localZetaWindow f χ) := by
    change Differentiable ℂ (fun s : ℂ ↦ localZetaWindow f χ s)
    simp_rw [localZetaWindow_def]
    refine Differentiable.fun_sum fun n _ ↦ ?_
    exact (differentiable_absNorm_cpow_neg_zpow v n).const_mul _
  have hpow : Differentiable ℂ (fun s : ℂ ↦
      TauCeti.LFunctions.heckeMultiplicativeWeight χ.unitaryPart v.asIdeal /
        (Ideal.absNorm v.asIdeal : ℂ) ^ s) :=
    Differentiable.div (differentiable_const _)
      (differentiable_id.const_cpow (Or.inl v.natCast_absNorm_ne_zero))
      fun s ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl v.natCast_absNorm_ne_zero)
  change Differentiable ℂ (fun s : ℂ ↦ localZetaCleared f χ s)
  simp_rw [localZetaCleared_def]
  by_cases hχv : χ.conductorExponent v = 0
  · simp only [hχv, ↓reduceIte]
    exact (((differentiable_const 1).sub hpow).mul hwin).add
      ((hpow.pow f.constLevel).const_mul (f 0))
  · simp only [hχv, ↓reduceIte]
    exact hwin

private lemma absNorm_cpow_neg_periodic (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    (Ideal.absNorm v.asIdeal : ℂ) ^
        (-(s + Complex.I * ((2 * Real.pi / Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ))) =
      (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) := by
  have hq : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hq0 : (0 : ℝ) < Ideal.absNorm v.asIdeal := zero_lt_one.trans hq
  have hlog : 0 < Real.log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_pos hq
  let T : ℝ := 2 * Real.pi / Real.log (Ideal.absNorm v.asIdeal : ℝ)
  have hre : Real.log (Ideal.absNorm v.asIdeal : ℝ) * (-T) = -(2 * Real.pi) := by
    simp only [T]
    field_simp [hlog.ne']
  have hper : (Ideal.absNorm v.asIdeal : ℂ) ^ (-(Complex.I * (T : ℂ))) = 1 := by
    rw [Complex.cpow_def_of_ne_zero v.natCast_absNorm_ne_zero,
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hq0.le,
      show (Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ) * -(Complex.I * (T : ℂ)) =
        ((Real.log (Ideal.absNorm v.asIdeal : ℝ) * (-T) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      hre, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, neg_mul,
      Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [show -(s + Complex.I * (T : ℂ)) = -s + -(Complex.I * (T : ℂ)) by ring,
    Complex.cpow_add _ _ v.natCast_absNorm_ne_zero, hper, mul_one]

/-- The cleared local zeta function `localZetaCleared f χ` is entire and vertically periodic, so
its complex derivatives are uniformly bounded on every closed vertical strip `a ≤ Re s ≤ b`. -/
theorem isVerticalStripDerivBoundedOn_localZetaCleared {v : HeightOneSpectrum (𝓞 K)}
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    (f : LocalSchwartzBruhat K v) (χ : HeckeCharacter K) (a b : ℝ) :
    IsVerticalStripDerivBoundedOn (localZetaCleared f χ) a b := by
  have hq : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hT : 0 < 2 * Real.pi / Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    div_pos (mul_pos two_pos Real.pi_pos) (Real.log_pos hq)
  refine isVerticalStripDerivBoundedOn_of_periodic hT (differentiable_localZetaCleared f χ)
    (fun s ↦ ?_) a b
  have hpow : (Ideal.absNorm v.asIdeal : ℂ) ^
      (s + Complex.I * ((2 * Real.pi / Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ)) =
      (Ideal.absNorm v.asIdeal : ℂ) ^ s := by
    have hinv := congrArg Inv.inv (absNorm_cpow_neg_periodic v s)
    rwa [← Complex.cpow_neg, ← Complex.cpow_neg, neg_neg, neg_neg] at hinv
  have hwin : localZetaWindow f χ
      (s + Complex.I * ((2 * Real.pi / Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ)) =
      localZetaWindow f χ s := by
    simp only [localZetaWindow_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [absNorm_cpow_neg_periodic v s]
  by_cases hχv : χ.conductorExponent v = 0
  · simp only [localZetaCleared_def, hχv, ↓reduceIte, hpow, hwin]
  · simp only [localZetaCleared_def, hχv, ↓reduceIte, hwin]

private lemma localZetaIntegral_eq_window_add_tail {v : HeightOneSpectrum (𝓞 K)}
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    (f : LocalSchwartzBruhat K v) {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {s : ℂ} (hs : 0 < s.re) :
    localZetaIntegral f (componentParam χ s) =
      localZetaWindow f χ s +
        ∑' k : ℕ, ∫ u in valShell v ((f.constLevel + k : ℕ) : ℤ),
          f (u : v.adicCompletion K) * ((componentParam χ s).finiteComponent v u : ℂ)
            ∂(TauCeti.localMulHaar (v.adicCompletion K)) := by
  have hσ : 0 < (componentParam χ s).shift := by simp [hχ, hs]
  have hint := integrable_localSchwartzBruhat_mul_finiteComponent f hσ
  let B := {u : (v.adicCompletion K)ˣ |
    (TauCeti.normalizedValuation (v.adicCompletion K) u).toAdd < -(f.supportLevel : ℤ)}
  let W := ⋃ n ∈ Finset.Ico (-(f.supportLevel : ℤ)) (f.constLevel : ℤ), valShell v n
  let T := ⋃ k : ℕ, valShell v ((f.constLevel + k : ℕ) : ℤ)
  have hB_meas : MeasurableSet B := by
    have hpre : B = TauCeti.normalizedValuation (v.adicCompletion K) ⁻¹'
        {α : Multiplicative ℤ | α.toAdd < -(f.supportLevel : ℤ)} := by ext u; rfl
    exact (hpre ▸ (isOpen_discrete _).preimage
      (TauCeti.continuous_normalizedValuation (v.adicCompletion K))).measurableSet
  have hW_meas : MeasurableSet W :=
    Finset.measurableSet_biUnion _ fun n _ ↦ (isOpen_valShell v n).measurableSet
  have hT_meas : MeasurableSet T := MeasurableSet.iUnion fun k ↦ (isOpen_valShell v _).measurableSet
  have hBW_disj : Disjoint B W := Set.disjoint_left.mpr fun u huB huW ↦ by
    simp only [W, Set.mem_iUnion, Finset.mem_Ico, mem_valShell_iff] at huW
    rcases huW with ⟨n, hn, hun⟩
    change (TauCeti.normalizedValuation (v.adicCompletion K) u).toAdd < -(f.supportLevel : ℤ) at huB
    omega
  have hBWT_disj : Disjoint (B ∪ W) T := Set.disjoint_left.mpr fun u huBW huT ↦ by
    simp only [T, Set.mem_iUnion, mem_valShell_iff] at huT
    rcases huT with ⟨k, huk⟩
    rcases huBW with huB | huW
    · change (TauCeti.normalizedValuation (v.adicCompletion K) u).toAdd <
        -(f.supportLevel : ℤ) at huB
      omega
    · simp only [W, Set.mem_iUnion, Finset.mem_Ico, mem_valShell_iff] at huW
      rcases huW with ⟨n, hn, hun⟩
      omega
  have huniv : Set.univ = (B ∪ W) ∪ T := by
    ext u
    simp only [Set.mem_univ, Set.mem_union, B, W, T, Set.mem_iUnion, Finset.mem_Ico,
      mem_valShell_iff, true_iff]
    set n := (TauCeti.normalizedValuation (v.adicCompletion K) u).toAdd
    by_cases h1 : n < -(f.supportLevel : ℤ)
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : n < (f.constLevel : ℤ)
      · exact Or.inl (Or.inr ⟨n, ⟨not_lt.mp h1, h2⟩, rfl⟩)
      · exact Or.inr ⟨(n - (f.constLevel : ℤ)).toNat, by omega⟩
  have hB_int :
      ∫ u in B, f (u : v.adicCompletion K) * ((componentParam χ s).finiteComponent v u : ℂ)
        ∂(TauCeti.localMulHaar (v.adicCompletion K)) = 0 := by
    rw [setIntegral_eq_zero_of_forall_eq_zero]
    intro u hu
    simp [f.apply_eq_zero_of_toAdd_lt_neg_supportLevel hu]
  have hW_int :
      ∫ u in W, f (u : v.adicCompletion K) * ((componentParam χ s).finiteComponent v u : ℂ)
        ∂(TauCeti.localMulHaar (v.adicCompletion K)) = localZetaWindow f χ s := by
    rw [integral_biUnion_finset _ (fun n _ ↦ (isOpen_valShell v n).measurableSet)
      (fun m _ n _ hmn ↦ pairwiseDisjoint_valShell v hmn)
      (fun n _ ↦ integrableOn_valShell_localSchwartzBruhat_mul_finiteComponent f _ n)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hcongr : EqOn
        (fun u : (v.adicCompletion K)ˣ ↦
          f (u : v.adicCompletion K) * ((componentParam χ s).finiteComponent v u : ℂ))
        (fun u : (v.adicCompletion K)ˣ ↦
          (f (u : v.adicCompletion K) * (χ.finiteComponent v u : ℂ)) *
            ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ n)
        (valShell v n) := fun u hu ↦ by
      dsimp only
      rw [componentParam_def, HeckeCharacter.finiteComponent_mul, ContinuousMonoidHom.mul_apply,
        Units.val_mul, finiteComponent_normPow_apply, cpow_normalizedAbsoluteValue_on_valShell hu s,
        mul_assoc]
    rw [setIntegral_congr_fun (isOpen_valShell v n).measurableSet hcongr,
      integral_mul_const, localZetaShellCoeff_def]
  have hT_int :
      ∫ u in T, f (u : v.adicCompletion K) * ((componentParam χ s).finiteComponent v u : ℂ)
        ∂(TauCeti.localMulHaar (v.adicCompletion K)) =
        ∑' k : ℕ, ∫ u in valShell v ((f.constLevel + k : ℕ) : ℤ),
          f (u : v.adicCompletion K) * ((componentParam χ s).finiteComponent v u : ℂ)
            ∂(TauCeti.localMulHaar (v.adicCompletion K)) := by
    refine integral_iUnion (fun k ↦ (isOpen_valShell v _).measurableSet)
      (fun _ _ hmn ↦ pairwiseDisjoint_valShell v (by omega))
      (hint.integrableOn)
  rw [localZetaIntegral_def, ← setIntegral_univ, huniv,
    setIntegral_union hBWT_disj hT_meas (hint.integrableOn) (hint.integrableOn),
    setIntegral_union hBW_disj hW_meas (hint.integrableOn) (hint.integrableOn),
    hB_int, zero_add, hW_int, hT_int]

private lemma conductorExponent_componentParam_eq (χ : HeckeCharacter K)
    (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    (componentParam χ s).conductorExponent v = χ.conductorExponent v := by
  have hnp_plus : (HeckeCharacter.normPow K s).conductorExponent v = 0 :=
    (HeckeCharacter.finiteConductor_eq_top_iff _).mp
      (TauCeti.LFunctions.finiteConductor_normPow s) v
  have hnp_minus : (HeckeCharacter.normPow K (-s)).conductorExponent v = 0 :=
    (HeckeCharacter.finiteConductor_eq_top_iff _).mp
      (TauCeti.LFunctions.finiteConductor_normPow (-s)) v
  have hle1 : (componentParam χ s).conductorExponent v ≤ χ.conductorExponent v := by
    have h := HeckeCharacter.conductorExponent_mul_le χ (HeckeCharacter.normPow K s) v
    rw [← componentParam_def, hnp_plus, Nat.max_zero] at h
    exact h
  have hle2 : χ.conductorExponent v ≤ (componentParam χ s).conductorExponent v := by
    have hχ_eq : χ = componentParam χ s * HeckeCharacter.normPow K (-s) := by
      rw [componentParam_def, mul_assoc, ← HeckeCharacter.normPow_add, add_neg_cancel,
        HeckeCharacter.normPow_zero, mul_one]
    calc
      χ.conductorExponent v =
          (componentParam χ s * HeckeCharacter.normPow K (-s)).conductorExponent v := by
        rw [← hχ_eq]
      _ ≤ max ((componentParam χ s).conductorExponent v)
          ((HeckeCharacter.normPow K (-s)).conductorExponent v) :=
        HeckeCharacter.conductorExponent_mul_le _ _ v
      _ = (componentParam χ s).conductorExponent v := by rw [hnp_minus, Nat.max_zero]
  exact le_antisymm hle1 hle2

/-- **Exact rational/Euler-cleared evaluation on `Re s > 0`:** for a unitary base character `χ`
(`χ.shift = 0`) and `0 < s.re`:
* if `χ` is unramified at `v`, then `localZetaIntegral f (componentParam χ s)` equals
  `localZetaCleared f χ s * heckeLocalEulerFactor (componentParam χ s) v`;
* if `χ` is ramified at `v`, then `localZetaIntegral f (componentParam χ s)` equals
  `localZetaCleared f χ s`. -/
theorem localZetaIntegral_componentParam_eq {v : HeightOneSpectrum (𝓞 K)}
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    (f : LocalSchwartzBruhat K v) {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {s : ℂ} (hs : 0 < s.re) :
    (χ.conductorExponent v = 0 →
      localZetaIntegral f (componentParam χ s) =
        localZetaCleared f χ s * heckeLocalEulerFactor (componentParam χ s) v) ∧
    (χ.conductorExponent v ≠ 0 →
      localZetaIntegral f (componentParam χ s) = localZetaCleared f χ s) := by
  have hsplit := localZetaIntegral_eq_window_add_tail f hχ hs
  have hσ : 0 < (componentParam χ s).shift := by simp [hχ, hs]
  have hunit : χ.unitaryPart = χ := (HeckeCharacter.unitaryPart_eq_self_iff χ).mpr hχ
  constructor
  · intro hχv
    obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
    have hcond_c : (componentParam χ s).conductorExponent v = 0 := by
      rw [conductorExponent_componentParam_eq, hχv]
    have hϖ_unif : ((componentParam χ s).finiteComponent v ϖ : ℂ) =
        TauCeti.LFunctions.heckeMultiplicativeWeight χ v.asIdeal /
          (Ideal.absNorm v.asIdeal : ℂ) ^ s := by
      rw [componentParam_def, HeckeCharacter.finiteComponent_mul, ContinuousMonoidHom.mul_apply,
        Units.val_mul, finiteComponent_uniformizer_eq_heckeWeight_div χ hχv hϖ, hunit, hχ,
        Complex.ofReal_zero, Complex.cpow_zero, div_one, finiteComponent_normPow_apply,
        TauCeti.normalizedAbsoluteValue_coe, (TauCeti.isUniformizer_def ϖ).mp hϖ, toAdd_ofAdd,
        zpow_neg_one, NNRat.cast_inv, NNRat.cast_natCast,
        HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm, Complex.ofReal_inv,
        Complex.inv_cpow_ofReal_nonneg (Nat.cast_nonneg _), Complex.ofReal_natCast,
        div_eq_mul_inv]
    have htail_k (k : ℕ) :
        ∫ u in valShell v ((f.constLevel + k : ℕ) : ℤ),
          f (u : v.adicCompletion K) * ((componentParam χ s).finiteComponent v u : ℂ)
            ∂(TauCeti.localMulHaar (v.adicCompletion K)) =
          f 0 * (((componentParam χ s).finiteComponent v ϖ : ℂ) ^ (f.constLevel + k)) := by
      have hcongr : EqOn
          (fun u : (v.adicCompletion K)ˣ ↦
            f (u : v.adicCompletion K) * ((componentParam χ s).finiteComponent v u : ℂ))
          (fun _ ↦ f 0 * ((componentParam χ s).finiteComponent v ϖ : ℂ) ^ (f.constLevel + k))
          (valShell v ((f.constLevel + k : ℕ) : ℤ)) := fun u hu ↦ by
        dsimp only
        have hconst := f.apply_eq_apply_zero_of_constLevel_le_toAdd (u := u)
          (by simp only [mem_valShell_iff] at hu; omega)
        rw [hconst, finiteComponent_eq_zpow_toAdd_of_conductorExponent_eq_zero hcond_c hϖ u,
          mem_valShell_iff.mp hu, zpow_natCast]
      rw [setIntegral_congr_fun (isOpen_valShell v _).measurableSet hcongr, setIntegral_const,
        Measure.real, localMulHaar_valShell, ENNReal.toReal_one, one_smul]
    simp_rw [htail_k, pow_add, ← mul_assoc (f 0), tsum_mul_left] at hsplit
    have hnorm_lt : ‖((componentParam χ s).finiteComponent v ϖ : ℂ)‖ < 1 := by
      rw [norm_finiteComponent_uniformizer (componentParam χ s) v hϖ, shift_componentParam, hχ,
        zero_add]
      exact Real.rpow_lt_one_of_one_lt_of_neg
        (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v) (neg_lt_zero.mpr hs)
    rw [tsum_geometric_of_norm_lt_one hnorm_lt,
      ← heckeLocalEulerFactor_eq_inv_one_sub_uniformizer hcond_c hϖ] at hsplit
    rw [hsplit]
    let w : ℂ := TauCeti.LFunctions.heckeMultiplicativeWeight χ v.asIdeal /
      (Ideal.absNorm v.asIdeal : ℂ) ^ s
    have hE_eq : heckeLocalEulerFactor (componentParam χ s) v = (1 - w)⁻¹ := by
      rw [componentParam_def, heckeLocalEulerFactor_mul_normPow hχ v s]
    have h1w : 1 - w ≠ 0 := by
      dsimp only [w]
      rw [← hϖ_unif]
      intro h0
      have := congrArg norm (sub_eq_zero.mp h0)
      rw [norm_one] at this
      exact hnorm_lt.ne this.symm
    simp only [localZetaCleared_def, hχv, ↓reduceIte, hunit, hϖ_unif, hE_eq]
    change localZetaWindow f χ s + f 0 * w ^ f.constLevel * (1 - w)⁻¹ =
      ((1 - w) * localZetaWindow f χ s + f 0 * w ^ f.constLevel) * (1 - w)⁻¹
    field_simp [h1w]
  · intro hram
    have hcond_c : (componentParam χ s).conductorExponent v ≠ 0 := by
      rw [conductorExponent_componentParam_eq]
      exact hram
    have htail_k (k : ℕ) :
        ∫ u in valShell v ((f.constLevel + k : ℕ) : ℤ),
          f (u : v.adicCompletion K) * ((componentParam χ s).finiteComponent v u : ℂ)
            ∂(TauCeti.localMulHaar (v.adicCompletion K)) = 0 := by
      have hcongr : EqOn
          (fun u : (v.adicCompletion K)ˣ ↦
            f (u : v.adicCompletion K) * ((componentParam χ s).finiteComponent v u : ℂ))
          (fun u : (v.adicCompletion K)ˣ ↦
            f 0 * ((componentParam χ s).finiteComponent v u : ℂ))
          (valShell v ((f.constLevel + k : ℕ) : ℤ)) := fun u hu ↦ by
        dsimp only
        rw [f.apply_eq_apply_zero_of_constLevel_le_toAdd (u := u)
          (by simp only [mem_valShell_iff] at hu; omega)]
      rw [setIntegral_congr_fun (isOpen_valShell v _).measurableSet hcongr,
        integral_const_mul, setIntegral_valShell_finiteComponent_eq_zero hcond_c, mul_zero]
    simp_rw [htail_k, tsum_zero, add_zero] at hsplit
    rw [hsplit, localZetaCleared_def]
    simp [hram]

/-- On `{s : ℂ | 0 < s.re}`, `s ↦ localZetaIntegral f (componentParam χ s)` is continuous when
`χ.shift = 0`. -/
theorem continuousOn_localZetaIntegral_componentParam {v : HeightOneSpectrum (𝓞 K)}
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    (f : LocalSchwartzBruhat K v) {χ : HeckeCharacter K} (hχ : χ.shift = 0) :
    ContinuousOn (fun s : ℂ ↦ localZetaIntegral f (componentParam χ s)) {s : ℂ | 0 < s.re} := by
  have hcl : Continuous (localZetaCleared f χ) := (differentiable_localZetaCleared f χ).continuous
  by_cases hχv : χ.conductorExponent v = 0
  · have hE : ContinuousOn (fun s : ℂ ↦ heckeLocalEulerFactor (componentParam χ s) v)
        {s : ℂ | 0 < s.re} := by
      have hden_cont : Continuous (fun s : ℂ ↦
          1 - TauCeti.LFunctions.heckeMultiplicativeWeight χ v.asIdeal /
            (Ideal.absNorm v.asIdeal : ℂ) ^ s) := by
        refine continuous_const.sub (continuous_const.div ?_ fun s ↦
          Complex.cpow_ne_zero_iff.mpr (Or.inl v.natCast_absNorm_ne_zero))
        have hre_pos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℂ).re := by
          simpa using zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)
        exact continuous_const.cpow continuous_id (fun _ ↦ Or.inl hre_pos)
      have hden_ne : ∀ s ∈ ({s : ℂ | 0 < s.re} : Set ℂ),
          1 - TauCeti.LFunctions.heckeMultiplicativeWeight χ v.asIdeal /
            (Ideal.absNorm v.asIdeal : ℂ) ^ s ≠ 0 := fun s hs h0 ↦ by
        have hne := heckeLocalEulerFactor_ne_zero_of_shift_pos
          (by simpa [hχ] using hs : 0 < (componentParam χ s).shift) v
        rw [componentParam_def, heckeLocalEulerFactor_mul_normPow hχ v s, h0, inv_zero] at hne
        exact hne rfl
      exact (hden_cont.continuousOn.inv₀ hden_ne).congr fun s _ ↦ by
        rw [componentParam_def, heckeLocalEulerFactor_mul_normPow hχ v s]
        rfl
    exact (hcl.continuousOn.mul hE).congr fun s hs ↦
      (localZetaIntegral_componentParam_eq f hχ hs).1 hχv
  · exact hcl.continuousOn.congr fun s hs ↦ (localZetaIntegral_componentParam_eq f hχ hs).2 hχv

end RationalityAndClearing

/-! ### Non-Spherical and Ramified Concrete Witnesses on `ℚ` -/

section ConcreteWitnesses

/-- Concrete non-spherical local Schwartz--Bruhat witness on `ℚ`: subtracting the characteristic
function of `B_v(1)` from `spherical v` yields a compactly supported locally constant function
vanishing at `0` whose local zeta integral for `‖·‖^s` (`Re s > 0`) equals `1` identically. -/
theorem localZetaIntegral_rat_nonSpherical_witness (v : HeightOneSpectrum (𝓞 ℚ))
    [MeasurableSpace (v.adicCompletion ℚ)ˣ] [BorelSpace (v.adicCompletion ℚ)ˣ] :
    ∃ f : LocalSchwartzBruhat ℚ v,
      f 0 = 0 ∧ f ≠ LocalSchwartzBruhat.spherical v ∧
      ∀ s : ℂ, 0 < s.re → localZetaIntegral f (HeckeCharacter.normPow ℚ s) = 1 := by
  let B1 : Set (v.adicCompletion ℚ) := TauCeti.valuationBall (v.adicCompletion ℚ) 1
  have hB1_open : IsOpen B1 := isOpen_valuationBall v 1
  have hB1_comp : IsCompact B1 := by
    obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := v.adicCompletion ℚ) (.ofAdd 1)
    rw [show B1 = ((ϖ ^ (1 : ℤ) : (v.adicCompletion ℚ)ˣ) : v.adicCompletion ℚ) •
        (𝒪[v.adicCompletion ℚ] : Set (v.adicCompletion ℚ)) from
      TauCeti.valuationBall_eq_smul_integer hϖ 1]
    exact (IsNonarchimedeanLocalField.isCompact_closedBall (v.adicCompletion ℚ) 1).image
      (continuous_const_smul _)
  let g1 : LocalSchwartzBruhat ℚ v :=
    { toFun := B1.indicator (fun _ ↦ (1 : ℂ))
      isLocallyConstant := (LocallyConstant.indicator
        (LocallyConstant.const (v.adicCompletion ℚ) (1 : ℂ))
        ⟨hB1_comp.isClosed, hB1_open⟩).isLocallyConstant
      hasCompactSupport := HasCompactSupport.intro hB1_comp fun x hx ↦
        Set.indicator_of_notMem hx _ }
  let f : LocalSchwartzBruhat ℚ v := LocalSchwartzBruhat.spherical v - g1
  have hg1_0 : g1 0 = 1 := by
    dsimp only [g1]
    exact Set.indicator_of_mem (TauCeti.zero_mem_valuationBall 1) _
  have hsph_0 : LocalSchwartzBruhat.spherical v 0 = 1 := by
    rw [LocalSchwartzBruhat.spherical_apply]
    exact Set.indicator_of_mem (zero_mem (v.adicCompletionIntegers ℚ)) _
  have hf0 : f 0 = 0 := by simp [f, hg1_0]
  have hf_ne : f ≠ LocalSchwartzBruhat.spherical v := fun h ↦ by
    have h0 := congrArg (fun φ : LocalSchwartzBruhat ℚ v ↦ φ 0) h
    rw [hf0, hsph_0] at h0
    exact zero_ne_one h0
  refine ⟨f, hf0, hf_ne, fun s hs ↦ ?_⟩
  have hnorm_eq : (fun u : (v.adicCompletion ℚ)ˣ ↦
      f (u : v.adicCompletion ℚ) * ((HeckeCharacter.normPow ℚ s).finiteComponent v u : ℂ)) =
      (valShell v 0).indicator (fun _ ↦ (1 : ℂ)) := by
    ext u
    by_cases hu0 : u ∈ valShell v 0
    · have hu_O : (u : v.adicCompletion ℚ) ∈
          (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)) := by
        rw [adicCompletionIntegers_eq_integer v, ← TauCeti.valuationBall_zero,
          TauCeti.mem_valuationBall_iff, or_iff_right u.ne_zero,
          TauCeti.normalizedValuationWithZero_coe u, WithZero.exp_eq_coe_ofAdd,
          WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_ofAdd, mem_valShell_iff.mp hu0]
      have hu_nB1 : (u : v.adicCompletion ℚ) ∉ B1 := by
        intro hmem
        rw [TauCeti.mem_valuationBall_iff, or_iff_right u.ne_zero,
          TauCeti.normalizedValuationWithZero_coe u, WithZero.exp_eq_coe_ofAdd,
          WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_ofAdd,
          mem_valShell_iff.mp hu0] at hmem
        omega
      have hf_u : f (u : v.adicCompletion ℚ) = 1 := by
        simp [f, g1, hu_O, hu_nB1]
      have hc : ((HeckeCharacter.normPow ℚ s).finiteComponent v u : ℂ) = 1 := by
        rw [finiteComponent_normPow_apply,
          cpow_normalizedAbsoluteValue_on_valShell hu0 s, zpow_zero]
      rw [Set.indicator_of_mem hu0, hf_u, one_mul, hc]
    · have hc_val : (u : v.adicCompletion ℚ) ∈
          (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)) ↔
          (u : v.adicCompletion ℚ) ∈ B1 := by
        rw [adicCompletionIntegers_eq_integer v, ← TauCeti.valuationBall_zero,
          TauCeti.mem_valuationBall_iff, TauCeti.mem_valuationBall_iff,
          or_iff_right u.ne_zero, or_iff_right u.ne_zero,
          TauCeti.normalizedValuationWithZero_coe u, WithZero.exp_eq_coe_ofAdd,
          WithZero.exp_eq_coe_ofAdd, WithZero.coe_le_coe, WithZero.coe_le_coe,
          ← Multiplicative.toAdd_le, ← Multiplicative.toAdd_le, toAdd_ofAdd, toAdd_ofAdd]
        have hne : (TauCeti.normalizedValuation (v.adicCompletion ℚ) u).toAdd ≠ 0 := hu0
        omega
      rw [Set.indicator_of_notMem hu0]
      by_cases hu_O : (u : v.adicCompletion ℚ) ∈
          (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ))
      · simp [f, g1, hu_O, hc_val.mp hu_O]
      · simp [f, g1, hu_O, mt hc_val.mpr hu_O]
  rw [localZetaIntegral_def, hnorm_eq, integral_indicator_const (1 : ℂ)
    (isOpen_valShell v 0).measurableSet, Measure.real, localMulHaar_valShell, ENNReal.toReal_one,
    one_smul]

/-- Concrete ramified witness on `ℚ`: for the prime `v` of `𝓞 ℚ` above `2` and the odd quadratic
Dirichlet character `ZMod.χ₄` modulo `4`, `χ.conductorExponent v ≠ 0` and the spherical local zeta
integral vanishes on `Re s > 0`. -/
theorem exists_ramified_localZetaIntegral_rat_witness :
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)) (χ : HeckeCharacter ℚ),
      Ideal.absNorm v.asIdeal = 2 ∧ χ.shift = 0 ∧ χ.conductorExponent v ≠ 0 ∧
      ∀ [MeasurableSpace (v.adicCompletion ℚ)ˣ] [BorelSpace (v.adicCompletion ℚ)ˣ] (s : ℂ),
        0 < s.re →
        localZetaIntegral (LocalSchwartzBruhat.spherical v) (componentParam χ s) = 0 := by
  obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two
  let ψ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  let χ : HeckeCharacter ℚ := HeckeCharacter.ofDirichletCharacter 4 (by norm_num) ψ
  have hfin : χ.IsFiniteOrder := HeckeCharacter.isFiniteOrder_ofDirichletCharacter ψ
  have hshift : χ.shift = 0 := HeckeCharacter.shift_eq_zero_of_isOfFinOrder hfin
  have hψ_cond : ψ.conductor = 4 := by
    have hdvd : ψ.conductor ∣ 4 := DirichletCharacter.conductor_dvd_level ψ
    have hψ_ne : ψ ≠ 1 := by
      intro h1
      have hval := congrArg (fun φ : DirichletCharacter ℂ 4 ↦ φ (-1 : ZMod 4)) h1
      have hχ4 : ZMod.χ₄ ((-1 : ℤ) : ZMod 4) = -1 := ZMod.χ₄_int_three_mod_four (by decide)
      rw [Int.cast_neg, Int.cast_one] at hχ4
      simp [ψ, hχ4, MulChar.one_apply isUnit_one.neg] at hval
      norm_num at hval
    have hnot_fac (d : ℕ) [Subsingleton (ZMod d)ˣ] : ¬ ψ.FactorsThrough d := by
      rintro ⟨hd, χ₀, hfac⟩
      apply hψ_ne
      have hχ0 : χ₀ = 1 := MulChar.ext fun x ↦ by
        rw [Subsingleton.elim x 1, Units.val_one, map_one, MulChar.one_apply isUnit_one]
      rw [hfac, hχ0, DirichletCharacter.changeLevel_one]
    have hne0 : ψ.conductor ≠ 0 := fun h0 ↦ by
      rw [h0, zero_dvd_iff] at hdvd
      norm_num at hdvd
    have hne1 : ψ.conductor ≠ 1 := fun h1 ↦ by
      have instSub1 : Subsingleton (ZMod 1)ˣ := inferInstance
      have hfac := h1 ▸ DirichletCharacter.factorsThrough_conductor ψ
      exact hnot_fac 1 hfac
    have hne2 : ψ.conductor ≠ 2 := fun h2 ↦ by
      have instSub2 : Subsingleton (ZMod 2)ˣ := ⟨fun a b ↦ by revert a b; decide⟩
      have hfac := h2 ▸ DirichletCharacter.factorsThrough_conductor ψ
      exact hnot_fac 2 hfac
    have hne3 : ψ.conductor ≠ 3 := fun h3 ↦ by
      rw [h3] at hdvd
      norm_num at hdvd
    have hle : ψ.conductor ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hv_dvd : v.asIdeal ∣ χ.finiteConductor := by
    rw [← HeckeCharacter.finitePart_conductor hfin,
      HeckeCharacter.conductor_ofDirichletCharacter_finitePart_eq_span, hψ_cond]
    rw [Ideal.dvd_span_singleton]
    exact (Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd v).mpr (by rw [hv]; norm_num)
  have hram : χ.conductorExponent v ≠ 0 := (χ.dvd_finiteConductor_iff v).mp hv_dvd
  refine ⟨v, χ, hv, hshift, hram, fun [MeasurableSpace _] [BorelSpace _] s hs ↦ ?_⟩
  have hram_c : (componentParam χ s).conductorExponent v ≠ 0 := by
    rw [conductorExponent_componentParam_eq]
    exact hram
  exact localZetaIntegral_spherical_of_conductorExponent_ne_zero hram_c (by simp [hshift, hs])

end ConcreteWitnesses

end IdelicZeta
