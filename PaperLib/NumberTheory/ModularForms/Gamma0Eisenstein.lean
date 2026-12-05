module

public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs
public import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Dimension
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
public import TauCeti.NumberTheory.ModularForms.TrivialNebentypus

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Even
import TauCeti.NumberTheory.GCDMatrix
import TauCeti.NumberTheory.ModularForms.Cusps.LevelRaise
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Bernoulli
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Independence
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.ConstantTerm
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Eisenstein Subspaces of `M_k(Γ₀(N))`, Quasimodular Cusp-Constancy, and Twisted Eisenstein Series

This module develops the Eisenstein subspace `ModularForm.gamma0EisensteinSubspace` of
`M_k(Γ₀(N))` for weight `k ≥ 3`, establishes its cusp-form complementarity and exact dimension
`∑_{d ∣ N} φ(gcd(d, N / d))` in even weight, and characterizes the trivial-character levels
`N = 2^ν m` with `ν ≤ 3` and `m` odd squarefree. It constructs the raised level-one Eisenstein
series `E₄(t z)` and `E₆(t z)`, shows linear independence and spanning of `E₆(t z)` at
trivial-character levels, packages the weight-six quasimodular products
`(α E₂(α z) - E₂(z)) E₄(β z)` and `E₄(α z) (E₂(z) - β E₂(β z))`, proves their cusp-constancy
decomposition modulo `span {E₆(t z) | t ∣ α β}` for arbitrary `α, β ≥ 1`, and provides the
`Γ₀(N)` Sturm equality criterion and quadratic-character twisted Eisenstein series
`E_{k,χ,χ}(t z)`.

## Main declarations

- `ModularForm.gamma0EisensteinSubspace`,
  `ModularForm.isCompl_gamma0EisensteinSubspace_cuspFormSubmodule`,
  `ModularForm.finrank_gamma0EisensteinSubspace`: the Eisenstein subspace of `M_k(Γ₀(N))`, its
  complementarity to cusp forms, and its dimension formula in even weight `k ≥ 4`.
- `ModularForm.IsTrivialCharLevel`,
  `ModularForm.isTrivialCharLevel_iff_exists_pow_two_mul_squarefree`,
  `ModularForm.finrank_gamma0EisensteinSubspace_of_isTrivialCharLevel`: trivial-character levels
  and their characterization `N = 2^ν m` (`ν ≤ 3`, odd squarefree `m`).
- `ModularForm.raisedE4`, `ModularForm.raisedE6`, `ModularForm.linearIndependent_raisedE6`,
  `ModularForm.span_raisedE6_eq_gamma0EisensteinSubspace`: raised level-one Eisenstein series
  `E₄(t z)` and `E₆(t z)` on `Γ₀(N)` and spanning of the weight-six Eisenstein space.
- `ModularForm.e2DiffMulE4`, `ModularForm.e4MulE2Diff`,
  `ModularForm.exists_e2DiffMulE4_sub_sum_raisedE6_mem_cuspFormSubmodule`,
  `ModularForm.exists_e4MulE2Diff_sub_sum_raisedE6_mem_cuspFormSubmodule`: quasimodular
  weight-six products and their unique cusp-constancy decomposition in `span {E₆(t z)}`.
- `ModularForm.eq_of_qExpansion_Gamma0_sturm`, `ModularForm.gamma0TwistedEisenstein`,
  `ModularForm.qExpansion_coeff_gamma0TwistedEisenstein_of_ne_zero`: `Γ₀(N)` Sturm equality and
  raised quadratic-character Eisenstein series `E_{k,χ,χ}(t z)`.
-/

public noncomputable section

open Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup ModularForm TauCeti
  UpperHalfPlane
open TauCeti.EisensteinSeries
open scoped ArithmeticFunction.sigma ComplexOrder MatrixGroups Pointwise RealInnerProductSpace

namespace ModularForm

/-! ### 1. The Eisenstein Subspace of `M_k(Γ₀(N))`, Dimension, and Trivial-Character Levels -/

section EisensteinSubspace

/-- The Eisenstein subspace of `M_k(Γ₀(N))` for weight `k ≥ 3`, obtained by transporting the
trivial-nebentypus Eisenstein subspace `TauCeti.eisensteinSubspace 1 hk` along
`TauCeti.modFormCharSpaceOneEquiv`. -/
def gamma0EisensteinSubspace (N : ℕ) [NeZero N] (k : ℕ) (hk : 3 ≤ (k : ℤ)) :
    Submodule ℂ (ModularForm ((Gamma0 N).map (mapGL ℝ)) k) :=
  (TauCeti.eisensteinSubspace (N := N) (k := k) (1 : (ZMod N)ˣ →* ℂˣ) hk).map
    (TauCeti.modFormCharSpaceOneEquiv N k).toLinearMap

/-- Defining equation for `ModularForm.gamma0EisensteinSubspace`. -/
theorem gamma0EisensteinSubspace_def (N : ℕ) [NeZero N] (k : ℕ) (hk : 3 ≤ (k : ℤ)) :
    gamma0EisensteinSubspace N k hk =
      (TauCeti.eisensteinSubspace (N := N) (k := k) (1 : (ZMod N)ˣ →* ℂˣ) hk).map
        (TauCeti.modFormCharSpaceOneEquiv N k).toLinearMap :=
  (rfl)

/-- Membership criterion for `ModularForm.gamma0EisensteinSubspace`. -/
@[simp]
theorem mem_gamma0EisensteinSubspace_iff {N : ℕ} [NeZero N] {k : ℕ} (hk : 3 ≤ (k : ℤ))
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) :
    f ∈ gamma0EisensteinSubspace N k hk ↔
      (TauCeti.modFormCharSpaceOneEquiv N k).symm f ∈
        TauCeti.eisensteinSubspace (N := N) (k := k) (1 : (ZMod N)ˣ →* ℂˣ) hk := by
  rw [gamma0EisensteinSubspace_def, Submodule.mem_map]
  exact ⟨by rintro ⟨g, hg, rfl⟩; simpa using hg,
    fun h ↦ ⟨_, h, (TauCeti.modFormCharSpaceOneEquiv N k).apply_symm_apply f⟩⟩

private theorem range_cuspToModFormCharSpace_map_equiv (N : ℕ) [NeZero N] (k : ℕ) :
    (LinearMap.range (cuspToModFormCharSpace (N := N) (k : ℤ)
        (1 : (ZMod N)ˣ →* ℂˣ))).map (TauCeti.modFormCharSpaceOneEquiv N k).toLinearMap =
      cuspFormSubmodule ((Gamma0 N).map (mapGL ℝ)) k := by
  ext f
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_cuspFormSubmodule_iff]
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    refine ⟨TauCeti.cuspFormCharSpaceOneEquiv N k s, ext fun z ↦ ?_⟩
    rw [CuspForm.toModularFormₗ_apply, TauCeti.coe_cuspFormCharSpaceOneEquiv_apply,
      TauCeti.coe_modFormCharSpaceOneEquiv_apply, TauCeti.coe_cuspToModFormCharSpace,
      ModularFormClass.coe_modularForm]
  · rintro ⟨s, rfl⟩
    refine ⟨cuspToModFormCharSpace (k : ℤ) 1 ((TauCeti.cuspFormCharSpaceOneEquiv N k).symm s),
      ⟨_, rfl⟩, ext fun z ↦ ?_⟩
    rw [TauCeti.coe_modFormCharSpaceOneEquiv_apply, TauCeti.coe_cuspToModFormCharSpace,
      ModularFormClass.coe_modularForm, TauCeti.coe_cuspFormCharSpaceOneEquiv_symm_apply,
      CuspForm.coe_restrict, CuspForm.toModularFormₗ_apply]

/-- **The cusp–Eisenstein decomposition of `M_k(Γ₀(N))`**: for `k ≥ 3`, the Eisenstein subspace
`gamma0EisensteinSubspace` is complementary to the cusp-form submodule. -/
theorem isCompl_gamma0EisensteinSubspace_cuspFormSubmodule (N : ℕ) [NeZero N] (k : ℕ)
    (hk : 3 ≤ (k : ℤ)) :
    IsCompl (gamma0EisensteinSubspace N k hk)
      (cuspFormSubmodule ((Gamma0 N).map (mapGL ℝ)) k) := by
  have hc := TauCeti.isCompl_eisensteinSubspace_range_cuspToModFormCharSpace
    (N := N) (k := k) (1 : (ZMod N)ˣ →* ℂˣ) hk
  rw [gamma0EisensteinSubspace_def, ← range_cuspToModFormCharSpace_map_equiv N k]
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    obtain rfl : y = x := (TauCeti.modFormCharSpaceOneEquiv N k).injective hyx
    rw [Submodule.disjoint_def.mp hc.disjoint y hx hy, map_zero]
  · rw [codisjoint_iff, ← Submodule.map_sup, hc.codisjoint.eq_top, Submodule.map_top,
      LinearEquiv.range]

private lemma mulChar_eq_inv_of_mul_toUnitHom_eq_one {N : ℕ}
    {χ₁ χ₂ : DirichletCharacter ℂ N} (h : (χ₁ * χ₂).toUnitHom = 1) : χ₂ = χ₁⁻¹ := by
  refine MulChar.ext fun u ↦ ?_
  have hu : χ₁ u * χ₂ u = 1 := by
    simpa [MulChar.coe_toUnitHom, MulChar.mul_apply] using
      congrArg (fun f : (ZMod N)ˣ →* ℂˣ ↦ ((f u : ℂˣ) : ℂ)) h
  rw [MulChar.inv_apply_eq_inv']
  exact eq_inv_of_mul_eq_one_right hu

private lemma changeLevel_inv_eq {d N : ℕ} (h : d ∣ N) (ψ : DirichletCharacter ℂ d) :
    (DirichletCharacter.changeLevel h ψ)⁻¹ = DirichletCharacter.changeLevel h ψ⁻¹ := by
  refine MulChar.ext fun u ↦ ?_
  simp [MulChar.inv_apply_eq_inv', DirichletCharacter.changeLevel_eq_cast_of_dvd]

private lemma sigma_char_ext {N : ℕ} [NeZero N] {g₁ g₂ : N.divisors}
    {χ₁ : DirichletCharacter ℂ (Nat.gcd g₁.val (N / g₁.val))}
    {χ₂ : DirichletCharacter ℂ (Nat.gcd g₂.val (N / g₂.val))}
    (hg : g₁.val = g₂.val)
    (hχ : DirichletCharacter.changeLevel
        ((Nat.gcd_dvd_left _ _).trans (Nat.dvd_of_mem_divisors g₁.2)) χ₁ =
      DirichletCharacter.changeLevel
        ((Nat.gcd_dvd_left _ _).trans (Nat.dvd_of_mem_divisors g₂.2)) χ₂) :
    (⟨g₁, χ₁⟩ : Σ g : N.divisors, DirichletCharacter ℂ (Nat.gcd g.val (N / g.val))) =
      ⟨g₂, χ₂⟩ := by
  obtain ⟨g₁, hg₁⟩ := g₁; obtain ⟨g₂, hg₂⟩ := g₂
  dsimp only at hg; subst hg; congr 1
  exact DirichletCharacter.changeLevel_injective _ hχ

private lemma charIndex_u_eq_v_of_nebentypus_one {N k : ℕ} [NeZero N] (a : CharIndex N k)
    (ha : a.nebentypus = 1) :
    a.phi.changeLevel a.v_dvd = (a.psi⁻¹).changeLevel a.u_dvd ∧ a.u = a.v := by
  have hphi : a.phi.changeLevel a.v_dvd = (a.psi⁻¹).changeLevel a.u_dvd := by
    rw [← changeLevel_inv_eq]
    exact mulChar_eq_inv_of_mul_toUnitHom_eq_one (by simpa [CharIndex.nebentypus_def] using ha)
  refine ⟨hphi, ?_⟩
  have hcond := congrArg DirichletCharacter.conductor hphi
  rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel,
    DirichletCharacter.conductor_inv, a.psi_primitive, a.phi_primitive] at hcond
  exact hcond.symm

private lemma charIndex_factorsThrough_gcd {N k : ℕ} [NeZero N] (a : CharIndex N k)
    (huv : a.u = a.v) :
    (a.psi.changeLevel a.u_dvd).FactorsThrough (Nat.gcd (a.t * a.u) (N / (a.t * a.u))) := by
  have hgN : a.t * a.u ∣ N := (Dvd.intro _ (mul_assoc _ _ _)).trans a.level_dvd
  have hvg : a.v ∣ N / (a.t * a.u) :=
    Nat.dvd_div_of_mul_dvd (by rw [mul_assoc]; exact a.level_dvd)
  refine (DirichletCharacter.mem_conductorSet_iff_conductor_dvd _
    ((Nat.gcd_dvd_left _ _).trans hgN)).mpr ?_
  rw [DirichletCharacter.conductor_changeLevel, a.psi_primitive]
  exact Nat.dvd_gcd (dvd_mul_left a.u a.t) (huv ▸ hvg)

private noncomputable def charIndexOneToLevel (N k : ℕ) [NeZero N]
    (x : {a : CharIndex N k // a.nebentypus = 1}) :
    Σ g : N.divisors, DirichletCharacter ℂ (Nat.gcd g.val (N / g.val)) :=
  let a := x.1
  have huv := (charIndex_u_eq_v_of_nebentypus_one a x.2).2
  have hgN : a.t * a.u ∣ N := (Dvd.intro _ (mul_assoc _ _ _)).trans a.level_dvd
  have hgcdN : Nat.gcd (a.t * a.u) (N / (a.t * a.u)) ∣ N := (Nat.gcd_dvd_left _ _).trans hgN
  ⟨⟨a.t * a.u, Nat.mem_divisors.mpr ⟨hgN, NeZero.ne N⟩⟩,
    DirichletCharacter.factorsThroughEquiv hgcdN
      ⟨a.psi.changeLevel a.u_dvd, charIndex_factorsThrough_gcd a huv⟩⟩

private lemma changeLevel_charIndexOneToLevel {N k : ℕ} [NeZero N]
    (x : {a : CharIndex N k // a.nebentypus = 1}) :
    DirichletCharacter.changeLevel ((Nat.gcd_dvd_left _ _).trans
        (Nat.dvd_of_mem_divisors (charIndexOneToLevel N k x).1.2))
      (charIndexOneToLevel N k x).2 = x.1.psi.changeLevel x.1.u_dvd := by
  dsimp only [charIndexOneToLevel]
  simp only [DirichletCharacter.factorsThroughEquiv_apply]
  have huv := (charIndex_u_eq_v_of_nebentypus_one x.1 x.2).2
  exact (charIndex_factorsThrough_gcd x.1 huv).eq_changeLevel.symm

private lemma charIndexOneToLevel_injective (N k : ℕ) [NeZero N] :
    Function.Injective (charIndexOneToLevel N k) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  have htu : a.t * a.u = b.t * b.u := congrArg (fun y ↦ y.1.val) h
  obtain ⟨hphi_a, _⟩ := charIndex_u_eq_v_of_nebentypus_one a ha
  obtain ⟨hphi_b, _⟩ := charIndex_u_eq_v_of_nebentypus_one b hb
  have hψ : a.psi.changeLevel a.u_dvd = b.psi.changeLevel b.u_dvd := by
    rw [← changeLevel_charIndexOneToLevel ⟨a, ha⟩, ← changeLevel_charIndexOneToLevel ⟨b, hb⟩]
    exact congrArg (fun y : Σ g : N.divisors, DirichletCharacter ℂ (Nat.gcd g.val (N / g.val)) ↦
      DirichletCharacter.changeLevel
        ((Nat.gcd_dvd_left _ _).trans (Nat.dvd_of_mem_divisors y.1.2)) y.2) h
  have hu : a.u = b.u := by
    have hc := congrArg DirichletCharacter.conductor hψ
    rwa [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel,
      a.psi_primitive, b.psi_primitive] at hc
  have ht : a.t = b.t := Nat.mul_right_cancel (Nat.pos_of_dvd_of_pos a.u_dvd (NeZero.pos N))
    (htu.trans (by rw [hu]))
  have hφ : a.phi.changeLevel a.v_dvd = b.phi.changeLevel b.v_dvd := by
    rw [hphi_a, hphi_b, ← changeLevel_inv_eq, ← changeLevel_inv_eq, hψ]
  exact Subtype.ext (CharIndex.eq_of_changeLevel_eq ht hψ hφ)

private lemma charIndexOneToLevel_surjective (N k : ℕ) [NeZero N] (heven : Even k) :
    Function.Surjective (charIndexOneToLevel N k) := by
  rintro ⟨⟨g, hg⟩, χ₀⟩
  have hgN : g ∣ N := Nat.dvd_of_mem_divisors hg
  have hgcdN : Nat.gcd g (N / g) ∣ N := (Nat.gcd_dvd_left g (N / g)).trans hgN
  have hcg : χ₀.conductor ∣ g := χ₀.conductor_dvd_level.trans (Nat.gcd_dvd_left g (N / g))
  have hcNg : χ₀.conductor ∣ N / g := χ₀.conductor_dvd_level.trans (Nat.gcd_dvd_right g (N / g))
  let ψ := χ₀.primitiveCharacter
  have hpar : ψ (-1) * ψ⁻¹ (-1) = (-1) ^ (k : ℤ) := by
    have h1 : ψ (-1) * ψ⁻¹ (-1) = 1 := by
      rw [MulChar.inv_apply_eq_inv', mul_inv_cancel₀ ((IsUnit.neg isUnit_one).map ψ).ne_zero]
    rw [h1, (heven.natCast (α := ℤ)).neg_one_zpow]
  have hdvd : (g / χ₀.conductor) * (χ₀.conductor * χ₀.conductor) ∣ N := by
    rw [← mul_assoc, Nat.div_mul_cancel hcg]
    exact (mul_dvd_mul_left g hcNg).trans (dvd_of_eq (Nat.mul_div_cancel' hgN))
  let a : CharIndex N k :=
    { u := χ₀.conductor, v := χ₀.conductor, t := g / χ₀.conductor, psi := ψ, phi := ψ⁻¹,
      psi_primitive := χ₀.primitiveCharacter_isPrimitive,
      phi_primitive := by
        rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
        exact χ₀.primitiveCharacter_isPrimitive,
      parity := hpar, level_dvd := hdvd }
  have hneb : a.nebentypus = 1 := by
    rw [CharIndex.nebentypus_def]
    have h1 : ψ.changeLevel a.u_dvd * ψ⁻¹.changeLevel a.v_dvd = 1 := by
      change ψ.changeLevel a.u_dvd * ψ⁻¹.changeLevel a.u_dvd = 1
      rw [← map_mul, mul_inv_cancel, DirichletCharacter.changeLevel_one]
    rw [h1]; ext x; simp
  refine ⟨⟨a, hneb⟩, sigma_char_ext (Nat.div_mul_cancel hcg) ?_⟩
  simp only [DirichletCharacter.factorsThroughEquiv_apply]
  rw [(charIndex_factorsThrough_gcd a
    (charIndex_u_eq_v_of_nebentypus_one a hneb).2).eq_changeLevel.symm]
  change ψ.changeLevel a.u_dvd = DirichletCharacter.changeLevel hgcdN χ₀
  rw [DirichletCharacter.changeLevel_trans χ₀.primitiveCharacter χ₀.conductor_dvd_level hgcdN,
    DirichletCharacter.changeLevel_primitiveCharacter]

/-- **Dimension of the Eisenstein subspace of `M_k(Γ₀(N))`**: for even `k ≥ 4`, its complex
dimension is `∑_{d ∣ N} φ(gcd(d, N / d))`. -/
theorem finrank_gamma0EisensteinSubspace (N : ℕ) [NeZero N] (k : ℕ) (hk : 3 ≤ (k : ℤ))
    (heven : Even k) :
    Module.finrank ℂ (gamma0EisensteinSubspace N k hk) =
      ∑ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d)) := by
  rw [gamma0EisensteinSubspace_def,
    LinearEquiv.finrank_map_eq (TauCeti.modFormCharSpaceOneEquiv N k) _,
    TauCeti.finrank_eisensteinSubspace (1 : (ZMod N)ˣ →* ℂˣ) hk,
    Nat.card_congr (Equiv.ofBijective (charIndexOneToLevel N k)
      ⟨charIndexOneToLevel_injective N k, charIndexOneToLevel_surjective N k heven⟩),
    Nat.card_sigma, ← Finset.sum_coe_sort N.divisors]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have : NeZero (Nat.gcd d.val (N / d.val)) :=
    ⟨Nat.gcd_ne_zero_left (Nat.pos_of_mem_divisors d.2).ne'⟩
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ _

/-- A positive integer `N` is a **trivial-character level** (`𝔑`) if `φ(gcd(d, N / d)) = 1` for
every divisor `d ∣ N` (equivalently, every cusp of `Γ₀(N)` admits only the trivial character). -/
def IsTrivialCharLevel (N : ℕ) : Prop :=
  0 < N ∧ ∀ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d)) = 1

/-- Defining expression for `ModularForm.IsTrivialCharLevel`. -/
theorem isTrivialCharLevel_def (N : ℕ) :
    IsTrivialCharLevel N = (0 < N ∧ ∀ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d)) = 1) :=
  (rfl)

/-- Unfolded characterization of `ModularForm.IsTrivialCharLevel`. -/
@[simp, grind =]
theorem isTrivialCharLevel_iff {N : ℕ} :
    IsTrivialCharLevel N ↔ 0 < N ∧ ∀ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d)) = 1 :=
  Iff.rfl

private lemma factorization_le_of_isTrivialCharLevel {N : ℕ} (hN : IsTrivialCharLevel N)
    {p : ℕ} (hp : p.Prime) :
    (p = 2 → N.factorization p ≤ 3) ∧ (p ≠ 2 → N.factorization p ≤ 1) := by
  set e := N.factorization p; set d := p ^ (e / 2)
  have hpe : p ^ e ∣ N := Nat.ordProj_dvd N p
  have hd_dvd : d ∣ N := (pow_dvd_pow p (by omega : e / 2 ≤ e)).trans hpe
  have hd_div : d ∣ N / d := Nat.dvd_div_of_mul_dvd <| by
    rw [← pow_add]; exact (pow_dvd_pow p (by omega : e / 2 + e / 2 ≤ e)).trans hpe
  have hd_tot : d.totient = 1 := Nat.eq_one_of_dvd_one
    ((Nat.totient_dvd_of_dvd (Nat.dvd_gcd dvd_rfl hd_div)).trans
      (by rw [hN.2 d (Nat.mem_divisors.mpr ⟨hd_dvd, hN.1.ne'⟩)]))
  refine ⟨fun hp2 ↦ ?_, fun hp2 ↦ ?_⟩
  · subst hp2; by_contra! hgt
    have h2dvd := Nat.totient_dvd_of_dvd (pow_dvd_pow 2 (by omega : 2 ≤ e / 2))
    rw [hd_tot, Nat.totient_prime_pow Nat.prime_two (by norm_num)] at h2dvd; omega
  · by_contra! hgt
    have hpdvd := Nat.totient_dvd_of_dvd (dvd_pow_self p (by omega : e / 2 ≠ 0))
    rw [hd_tot, Nat.totient_prime hp] at hpdvd
    have := hp.two_le; have := Nat.le_of_dvd one_pos hpdvd; omega

/-- **Characterization of trivial-character levels**: `IsTrivialCharLevel N` holds if and only if
`N = 2^ν * m` with `ν ≤ 3` and `m` odd and squarefree. -/
theorem isTrivialCharLevel_iff_exists_pow_two_mul_squarefree {N : ℕ} :
    IsTrivialCharLevel N ↔ ∃ ν ≤ 3, ∃ m, Odd m ∧ Squarefree m ∧ N = 2 ^ ν * m := by
  constructor
  · intro hN
    set ν := N.factorization 2; set m := N / 2 ^ ν
    have h2ν : 2 ^ ν ∣ N := Nat.ordProj_dvd N 2
    have hm0 : m ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hN.1 h2ν) (pow_pos two_pos _)).ne'
    have hN_eq : N = 2 ^ ν * m := (Nat.mul_div_cancel' h2ν).symm
    have hm_odd : Odd m := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro h2m
      have h2ν1 : 2 ^ (ν + 1) ∣ N := by rw [hN_eq, pow_succ]; exact mul_dvd_mul_left _ h2m
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hN.1.ne').mp h2ν1
      omega
    have hm_sq : Squarefree m := by
      rw [Nat.squarefree_iff_factorization_le_one hm0]
      intro p
      by_cases hp : p.Prime
      · by_cases hp2 : p = 2
        · subst hp2
          have hnot2 : ¬ 2 ∣ m := fun h ↦ by obtain ⟨k, hk⟩ := hm_odd; omega
          simp [Nat.factorization_eq_zero_of_not_dvd hnot2]
        · exact ((Nat.factorization_le_iff_dvd hm0 hN.1.ne').mpr
            ⟨2 ^ ν, by rw [hN_eq, mul_comm]⟩ p).trans
            ((factorization_le_of_isTrivialCharLevel hN hp).2 hp2)
      · simp [Nat.factorization_eq_zero_of_not_prime m hp]
    exact ⟨ν, (factorization_le_of_isTrivialCharLevel hN Nat.prime_two).1 rfl,
      m, hm_odd, hm_sq, hN_eq⟩
  · rintro ⟨ν, hν, m, hm_odd, hm_sq, rfl⟩
    have hm0 : m ≠ 0 := by rintro rfl; exact absurd hm_odd (by decide)
    refine ⟨Nat.mul_pos (pow_pos two_pos _) (Nat.pos_of_ne_zero hm0), fun d hd ↦ ?_⟩
    set g := Nat.gcd d (2 ^ ν * m / d)
    have hg_sq : g ^ 2 ∣ 2 ^ ν * m := by
      rw [sq, ← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hg0 : g ≠ 0 := Nat.gcd_ne_zero_left (Nat.pos_of_mem_divisors hd).ne'
    have hg_dvd_two : g ∣ 2 := by
      rw [← Nat.factorization_le_iff_dvd hg0 (by norm_num)]
      intro p
      have hpe_dvd : p ^ (2 * g.factorization p) ∣ 2 ^ ν * m := by
        refine (?_ : p ^ (2 * g.factorization p) ∣ g ^ 2).trans hg_sq
        rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd g p) 2
      by_cases hp : p.Prime
      · by_cases hp2 : p = 2
        · subst hp2
          have hle := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp
            (((Nat.coprime_two_left.mpr hm_odd).pow_left _).dvd_of_dvd_mul_right hpe_dvd)
          rw [Nat.Prime.factorization_self Nat.prime_two]; omega
        · have hcop : Nat.Coprime (p ^ (2 * g.factorization p)) (2 ^ ν) :=
            (hp.coprime_iff_not_dvd.mpr fun h ↦
              hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h)).resolve_left
                hp.ne_one)).pow_left _
          have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp hm0).mp
            (hcop.dvd_of_dvd_mul_left hpe_dvd)
          have hsq := (Nat.squarefree_iff_factorization_le_one hm0).mp hm_sq p
          have hfp2 : (2 : ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h ↦
            hp2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one)
          rw [hfp2]; omega
      · simp [Nat.factorization_eq_zero_of_not_prime g hp]
    have hg_le : g = 1 ∨ g = 2 := by
      have := Nat.le_of_dvd two_pos hg_dvd_two; have := Nat.pos_of_ne_zero hg0; omega
    rcases hg_le with h | h <;> simp [h]

/-- At a trivial-character level `N`, the Eisenstein subspace of `M_k(Γ₀(N))` has dimension
equal to the number of positive divisors `N.divisors.card` for any even `k ≥ 4`. -/
theorem finrank_gamma0EisensteinSubspace_of_isTrivialCharLevel (N : ℕ) [NeZero N]
    (hN : IsTrivialCharLevel N) (k : ℕ) (hk : 3 ≤ (k : ℤ)) (heven : Even k) :
    Module.finrank ℂ (gamma0EisensteinSubspace N k hk) = N.divisors.card := by
  rw [finrank_gamma0EisensteinSubspace N k hk heven]
  simpa using Finset.sum_congr rfl fun d hd ↦ hN.2 d hd

end EisensteinSubspace

/-! ### 2. Raised `E₄(t z)`, `E₆(t z)`, Quasimodular Products, and Cusp-Constancy -/

section RaisedEisenstein

/-- Conjugating `Γ₀(N)` by `diag(t, 1)` lands in `SL₂(ℤ)` whenever `t ∣ N`. -/
theorem gamma0_map_le_conjAct_scaleGL_SL (N t : ℕ) [NeZero t] (ht : t ∣ N) :
    ((Gamma0 N).map (mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (scaleGL t)⁻¹ • 𝒮ℒ := by
  have h := TauCeti.Gamma0_map_le_conjAct_scaleGL_of_dvd (M := 1) (d := t) (N := N)
    (by simpa using ht)
  rw [Gamma0_one_top, Subgroup.map_top] at h
  exact h

/-- The raised weight-four Eisenstein series `E₄(t z)` on `Γ₀(N)` for `t ∣ N`. -/
def raisedE4 (N t : ℕ) [NeZero t] (ht : t ∣ N) :
    ModularForm ((Gamma0 N).map (mapGL ℝ)) 4 :=
  TauCeti.ModularForm.levelRaise t (gamma0_map_le_conjAct_scaleGL_SL N t ht) E₄

/-- Defining equation for `ModularForm.raisedE4`. -/
theorem raisedE4_def (N t : ℕ) [NeZero t] (ht : t ∣ N) :
    raisedE4 N t ht =
      TauCeti.ModularForm.levelRaise t (gamma0_map_le_conjAct_scaleGL_SL N t ht) E₄ :=
  (rfl)

/-- Pointwise evaluation of `ModularForm.raisedE4`: `(raisedE4 N t ht) z = E₄(t z)`. -/
@[simp]
theorem raisedE4_apply (N t : ℕ) [NeZero t] (ht : t ∣ N) (z : ℍ) :
    raisedE4 N t ht z = E₄ (scaleGL t • z) := by
  rw [raisedE4_def, TauCeti.ModularForm.levelRaise_apply]

/-- The raised weight-six Eisenstein series `E₆(t z)` on `Γ₀(N)` for `t ∣ N`. -/
def raisedE6 (N t : ℕ) [NeZero t] (ht : t ∣ N) :
    ModularForm ((Gamma0 N).map (mapGL ℝ)) 6 :=
  TauCeti.ModularForm.levelRaise t (gamma0_map_le_conjAct_scaleGL_SL N t ht) E₆

/-- Defining equation for `ModularForm.raisedE6`. -/
theorem raisedE6_def (N t : ℕ) [NeZero t] (ht : t ∣ N) :
    raisedE6 N t ht =
      TauCeti.ModularForm.levelRaise t (gamma0_map_le_conjAct_scaleGL_SL N t ht) E₆ :=
  (rfl)

/-- Pointwise evaluation of `ModularForm.raisedE6`: `(raisedE6 N t ht) z = E₆(t z)`. -/
@[simp]
theorem raisedE6_apply (N t : ℕ) [NeZero t] (ht : t ∣ N) (z : ℍ) :
    raisedE6 N t ht z = E₆ (scaleGL t • z) := by
  rw [raisedE6_def, TauCeti.ModularForm.levelRaise_apply]

/-- The `q`-expansion coefficients of `E₄(t z)` at `∞`. -/
theorem qExpansion_coeff_raisedE4 (N t : ℕ) [NeZero t] (ht : t ∣ N) (n : ℕ) :
    (qExpansion 1 (raisedE4 N t ht)).coeff n =
      if n = 0 then 1 else if t ∣ n then 240 * (σ 3 (n / t) : ℂ) else 0 := by
  rw [raisedE4_def, TauCeti.ModularForm.qExpansion_levelRaise_coeff one_mem_strictPeriods_SL]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num) (by decide)]
  · simp only [hn, ↓reduceIte]
    split_ifs with htn
    · exact TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero
        (Nat.div_ne_zero_iff.mpr ⟨NeZero.ne t, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) htn⟩)
    · rfl

/-- The `q`-expansion coefficients of `E₆(t z)` at `∞`. -/
theorem qExpansion_coeff_raisedE6 (N t : ℕ) [NeZero t] (ht : t ∣ N) (n : ℕ) :
    (qExpansion 1 (raisedE6 N t ht)).coeff n =
      if n = 0 then 1 else if t ∣ n then -504 * (σ 5 (n / t) : ℂ) else 0 := by
  rw [raisedE6_def, TauCeti.ModularForm.qExpansion_levelRaise_coeff one_mem_strictPeriods_SL]
  have hE6 (m : ℕ) :
      (qExpansion 1 E₆).coeff m = if m = 0 then 1 else -504 * (σ 5 m : ℂ) := by
    have hq := congrArg (PowerSeries.coeff m) TauCeti.ModularForm.qExpansion_E₆_eq
    rw [PowerSeries.coeff_map, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_ofNat_mul,
      TauCeti.coeff_divisorSumSeries] at hq
    rcases eq_or_ne m 0 with rfl | hm
    · simp at hq ⊢; linear_combination hq
    · simp [hm] at hq ⊢; linear_combination hq
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hE6 0]
  · simp only [hn, ↓reduceIte]
    split_ifs with htn
    · simp [hE6 (n / t),
        Nat.div_ne_zero_iff.mpr ⟨NeZero.ne t, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) htn⟩]
    · rfl

private lemma constantTermAt_SL2Z_eq_coeff_zero {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) :
    constantTermAt γ f = (qExpansion 1 f).coeff 0 := by
  rw [constantTermAt_eq_coeff_zero_qExpansionAt, qExpansionAt_SL2Z]

/-- The constant term of `E₄(t z)` at any cusp represented by `γ ∈ SL(2, ℤ)` is
`(gcd(γ₁₀, t) / t)^4`. -/
theorem constantTermAt_raisedE4 (N t : ℕ) [NeZero N] [NeZero t] (ht : t ∣ N) (γ : SL(2, ℤ)) :
    constantTermAt γ (raisedE4 N t ht) = (Int.gcd (γ 1 0) t : ℂ) ^ 4 / (t : ℂ) ^ 4 := by
  obtain ⟨δ, -, -, hδ⟩ := exists_constantTermAt_levelRaise E₄
    (gamma0_map_le_conjAct_scaleGL_SL N t ht) γ
  rw [raisedE4_def, hδ, constantTermAt_SL2Z_eq_coeff_zero,
    EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num) (by decide), mul_one,
    zpow_ofNat, div_pow]

/-- The constant term of `E₆(t z)` at any cusp represented by `γ ∈ SL(2, ℤ)` is
`(gcd(γ₁₀, t) / t)^6`. -/
theorem constantTermAt_raisedE6 (N t : ℕ) [NeZero N] [NeZero t] (ht : t ∣ N) (γ : SL(2, ℤ)) :
    constantTermAt γ (raisedE6 N t ht) = (Int.gcd (γ 1 0) t : ℂ) ^ 6 / (t : ℂ) ^ 6 := by
  obtain ⟨δ, -, -, hδ⟩ := exists_constantTermAt_levelRaise E₆
    (gamma0_map_le_conjAct_scaleGL_SL N t ht) γ
  rw [raisedE6_def, hδ, constantTermAt_SL2Z_eq_coeff_zero,
    EisensteinSeries.E_qExpansion_coeff_zero (k := 6) (by norm_num) (by decide), mul_one,
    zpow_ofNat, div_pow]

private theorem bernoulli_six : bernoulli 6 = 1 / 42 := by decide +kernel

/-- Every raised weight-six Eisenstein series `E₆(t z)` (`t ∣ N`) lies in
`gamma0EisensteinSubspace N 6`. -/
theorem raisedE6_mem_gamma0EisensteinSubspace (N t : ℕ) [NeZero N] [NeZero t] (ht : t ∣ N) :
    raisedE6 N t ht ∈ gamma0EisensteinSubspace N 6 (by norm_num) := by
  have hk6 : 3 ≤ ((6 : ℕ) : ℤ) := by norm_num
  rw [mem_gamma0EisensteinSubspace_iff hk6]
  let a : CharIndex N 6 :=
    { u := 1, v := 1, t := t, psi := 1, phi := 1,
      psi_primitive := DirichletCharacter.isPrimitive_one_level_one,
      phi_primitive := DirichletCharacter.isPrimitive_one_level_one,
      parity := by simp; norm_num, level_dvd := by simpa using ht }
  have ha : a.nebentypus = 1 := CharIndex.nebentypus_eq_one _ ⟨rfl, rfl⟩
  have hmem := mem_eisensteinSubspace (N := N) (k := 6) 1 hk6 a ha
  have heq : (-504 : ℂ) • a.inCharSpace hk6 ha =
      (TauCeti.modFormCharSpaceOneEquiv N ((6 : ℕ) : ℤ)).symm (raisedE6 N t ht) := by
    refine Subtype.ext (qExpansion_injective one_pos (one_mem_strictPeriods_Gamma1_map N) ?_)
    ext n
    have hres : qExpansion 1
        (((TauCeti.modFormCharSpaceOneEquiv N ((6 : ℕ) : ℤ)).symm (raisedE6 N t ht) :
          modFormCharSpace (N := N) ((6 : ℕ) : ℤ) 1) :
          ModularForm ((Gamma1 N).map (mapGL ℝ)) ((6 : ℕ) : ℤ)) =
        qExpansion 1 (raisedE6 N t ht) := by
      ext m
      rw [TauCeti.coe_modFormCharSpaceOneEquiv_symm_apply, qExpansion_coeff, qExpansion_coeff]
      rfl
    have hres_n := congrArg (PowerSeries.coeff n) hres
    change (qExpansion 1 ((((-504 : ℂ) • a.inCharSpace hk6 ha : modFormCharSpace (N := N) 6 1) :
      ModularForm ((Gamma1 N).map (mapGL ℝ)) 6))).coeff n =
      (qExpansion 1 (((TauCeti.modFormCharSpaceOneEquiv N ((6 : ℕ) : ℤ)).symm
        (raisedE6 N t ht) : modFormCharSpace (N := N) ((6 : ℕ) : ℤ) 1) :
        ModularForm ((Gamma1 N).map (mapGL ℝ)) ((6 : ℕ) : ℤ))).coeff n
    rw [hres_n, qExpansion_coeff_raisedE6, SetLike.val_smul, FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map N),
      PowerSeries.coeff_smul, smul_eq_mul, CharIndex.coe_inCharSpace]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [↓reduceIte, CharIndex.form_def]
      rw [qExpansion_normalizedCharEisensteinSeriesMFRaise_coeff_zero
        (ψ := (1 : DirichletCharacter ℂ 1)) (φ := (1 : DirichletCharacter ℂ 1))
        hk6 a.level_dvd a.parity a.phi_primitive]
      simp only [↓reduceIte, DirichletCharacter.generalizedBernoulli_modOne,
        ← bernoulli_eq_bernoulli'_of_ne_one (by norm_num : 6 ≠ 1), bernoulli_six]
      norm_num
    · simp only [hn, ↓reduceIte, a.qExpansion_form_coeff hk6 hn]
      split_ifs with htn
      · rw [a.twistedDivisorSum_of_eq_one ⟨rfl, rfl⟩]
      · simp
  rw [← heq]
  exact Submodule.smul_mem _ _ hmem

private lemma isUnit_gcdPowDivisorMatrix (N : ℕ) :
    IsUnit (Matrix.of fun d t : N.divisors ↦ (Nat.gcd d.val t.val : ℂ) ^ 6 / (t.val : ℂ) ^ 6) := by
  have hG := (Matrix.posDef_gcd_pow (𝕜 := ℂ) (f := fun d : N.divisors ↦ d.val)
    Subtype.val_injective (fun d ↦ (Nat.pos_of_mem_divisors d.property).ne')
    (by norm_num : (6 : ℕ) ≠ 0)).isUnit
  have hD : IsUnit (Matrix.diagonal fun t : N.divisors ↦ ((t.val : ℂ) ^ 6)⁻¹) :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun t ↦ IsUnit.mk0 _ (inv_ne_zero (pow_ne_zero 6
      (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors t.property).ne'))))
  convert hG.mul hD using 1
  ext d t; simp [Matrix.mul_diagonal, div_eq_mul_inv]

/-- The raised weight-six Eisenstein series `{E₆(t z) | t ∣ N}` are linearly independent in
`M_6(Γ₀(N))`. -/
theorem linearIndependent_raisedE6 (N : ℕ) [NeZero N] :
    LinearIndependent ℂ (fun t : N.divisors ↦
      let _ : NeZero t.1 := ⟨(Nat.pos_of_mem_divisors t.2).ne'⟩
      raisedE6 N t.1 (Nat.dvd_of_mem_divisors t.2)) := by
  refine LinearIndependent.of_comp (TauCeti.constantTermsAtDivisors (N := N) (k := 6)) ?_
  have hcol := Matrix.linearIndependent_cols_of_isUnit (isUnit_gcdPowDivisorMatrix N)
  convert hcol using 1
  funext t d
  let _ : NeZero t.1 := ⟨(Nat.pos_of_mem_divisors t.2).ne'⟩
  rw [Function.comp_apply, constantTermsAtDivisors_apply, constantTermAt_raisedE6,
    coe_divisorCuspRep]
  simp [Matrix.col_apply, Matrix.of_apply]

/-- At a trivial-character level `N`, the raised series `{E₆(t z) | t ∣ N}` span the weight-six
Eisenstein subspace `gamma0EisensteinSubspace N 6`. -/
theorem span_raisedE6_eq_gamma0EisensteinSubspace (N : ℕ) [NeZero N] (hN : IsTrivialCharLevel N) :
    Submodule.span ℂ (Set.range (fun t : N.divisors ↦
        let _ : NeZero t.1 := ⟨(Nat.pos_of_mem_divisors t.2).ne'⟩
        raisedE6 N t.1 (Nat.dvd_of_mem_divisors t.2))) =
      gamma0EisensteinSubspace N 6 (by norm_num) := by
  refine Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun t ↦ ?_)) ?_
  · let _ : NeZero t.1 := ⟨(Nat.pos_of_mem_divisors t.2).ne'⟩
    exact raisedE6_mem_gamma0EisensteinSubspace N t.1 (Nat.dvd_of_mem_divisors t.2)
  · rw [finrank_span_eq_card (linearIndependent_raisedE6 N), Fintype.card_coe]
    exact (finrank_gamma0EisensteinSubspace_of_isTrivialCharLevel N hN 6 (by norm_num)
      (by decide)).le

/-- The weight-six modular form `(α E₂(α z) - E₂(z)) E₄(β z)` on `Γ₀(α * β)`. -/
def e2DiffMulE4 (α β : ℕ) [NeZero α] [NeZero β] :
    ModularForm ((Gamma0 (α * β)).map (mapGL ℝ)) 6 :=
  ModularForm.mcast (rfl : (2 : ℤ) + 4 = 6)
    ((-(correctedE2 α).restrict
      (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (dvd_mul_right α β)))).mul
      (raisedE4 (α * β) β (dvd_mul_left β α)))

/-- Defining equation for `ModularForm.e2DiffMulE4`. -/
theorem e2DiffMulE4_def (α β : ℕ) [NeZero α] [NeZero β] :
    e2DiffMulE4 α β = ModularForm.mcast (rfl : (2 : ℤ) + 4 = 6)
      ((-(correctedE2 α).restrict
        (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (dvd_mul_right α β)))).mul
        (raisedE4 (α * β) β (dvd_mul_left β α))) := (rfl)

/-- Pointwise formula `(e2DiffMulE4 α β) z = (α E₂(α z) - E₂(z)) E₄(β z)`. -/
@[simp]
theorem e2DiffMulE4_apply (α β : ℕ) [NeZero α] [NeZero β] (z : ℍ) :
    e2DiffMulE4 α β z =
      ((α : ℂ) * _root_.EisensteinSeries.E2 (scaleGL α • z) - _root_.EisensteinSeries.E2 z) *
        E₄ (scaleGL β • z) := by
  rw [e2DiffMulE4_def, coe_mcast, coe_mul, Pi.mul_apply, neg_apply, ModularForm.coe_restrict,
    correctedE2_apply, raisedE4_apply]; ring

/-- The weight-six modular form `E₄(α z) (E₂(z) - β E₂(β z))` on `Γ₀(α * β)`. -/
def e4MulE2Diff (α β : ℕ) [NeZero α] [NeZero β] :
    ModularForm ((Gamma0 (α * β)).map (mapGL ℝ)) 6 :=
  ModularForm.mcast (rfl : (4 : ℤ) + 2 = 6)
    ((raisedE4 (α * β) α (dvd_mul_right α β)).mul
      ((correctedE2 β).restrict
        (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (dvd_mul_left β α)))))

/-- Defining equation for `ModularForm.e4MulE2Diff`. -/
theorem e4MulE2Diff_def (α β : ℕ) [NeZero α] [NeZero β] :
    e4MulE2Diff α β = ModularForm.mcast (rfl : (4 : ℤ) + 2 = 6)
      ((raisedE4 (α * β) α (dvd_mul_right α β)).mul
        ((correctedE2 β).restrict
          (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (dvd_mul_left β α))))) := (rfl)

/-- Pointwise formula `(e4MulE2Diff α β) z = E₄(α z) (E₂(z) - β E₂(β z))`. -/
@[simp]
theorem e4MulE2Diff_apply (α β : ℕ) [NeZero α] [NeZero β] (z : ℍ) :
    e4MulE2Diff α β z =
      E₄ (scaleGL α • z) *
        (_root_.EisensteinSeries.E2 z - (β : ℂ) * _root_.EisensteinSeries.E2 (scaleGL β • z)) := by
  rw [e4MulE2Diff_def, coe_mcast, coe_mul, Pi.mul_apply, raisedE4_apply, ModularForm.coe_restrict,
    correctedE2_apply]

/-- When `α = β`, `(α E₂(α z) - E₂(z)) E₄(α z) = - (E₄(α z) (E₂(z) - α E₂(α z)))`. -/
theorem e2DiffMulE4_eq_neg_e4MulE2Diff (α : ℕ) [NeZero α] :
    e2DiffMulE4 α α = -e4MulE2Diff α α := by
  ext z; simp only [e2DiffMulE4_apply, neg_apply, e4MulE2Diff_apply]; ring

private lemma qExpansion_restrict_eq {M N : ℕ} (h : M ∣ N) {k : ℤ}
    (f : ModularForm ((Gamma0 M).map (mapGL ℝ)) k) :
    qExpansion 1 (f.restrict (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd h))) =
      qExpansion 1 f := by
  ext m; rw [qExpansion_coeff, qExpansion_coeff]; rfl

private lemma qExpansion_e2DiffMulE4 (α β : ℕ) [NeZero α] [NeZero β] :
    qExpansion 1 (e2DiffMulE4 α β) =
      -qExpansion 1 (correctedE2 α) * qExpansion 1 (raisedE4 (α * β) β (dvd_mul_left β α)) := by
  rw [e2DiffMulE4_def, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_mul one_pos (one_mem_strictPeriods_Gamma0_map (α * β)),
    ← ModularForm.qExpansionLinearMap_apply one_pos (one_mem_strictPeriods_Gamma0_map (α * β)),
    map_neg, ModularForm.qExpansionLinearMap_apply, qExpansion_restrict_eq (dvd_mul_right α β)]

private lemma qExpansion_e4MulE2Diff (α β : ℕ) [NeZero α] [NeZero β] :
    qExpansion 1 (e4MulE2Diff α β) =
      qExpansion 1 (raisedE4 (α * β) α (dvd_mul_right α β)) * qExpansion 1 (correctedE2 β) := by
  rw [e4MulE2Diff_def, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_mul one_pos (one_mem_strictPeriods_Gamma0_map (α * β)),
    qExpansion_restrict_eq (dvd_mul_left β α)]

/-- The `n`-th `q`-expansion coefficient of `e2DiffMulE4 α β` as a divisor convolution sum. -/
theorem qExpansion_coeff_e2DiffMulE4 (α β : ℕ) [NeZero α] [NeZero β] (n : ℕ) :
    (qExpansion 1 (e2DiffMulE4 α β)).coeff n =
      ∑ p ∈ Finset.antidiagonal n,
        (if p.1 = 0 then (α : ℂ) - 1
          else 24 * ((σ 1 p.1 : ℂ) - if α ∣ p.1 then (α : ℂ) * (σ 1 (p.1 / α) : ℂ) else 0)) *
        (if p.2 = 0 then 1
          else if β ∣ p.2 then 240 * (σ 3 (p.2 / β) : ℂ) else 0) := by
  rw [qExpansion_e2DiffMulE4, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hneg : (-qExpansion 1 (correctedE2 α)).coeff p.1 =
      -(qExpansion 1 (correctedE2 α)).coeff p.1 :=
    map_neg (PowerSeries.coeff (R := ℂ) p.1) (qExpansion 1 (correctedE2 α))
  rw [hneg, qExpansion_coeff_correctedE2, qExpansion_coeff_raisedE4]
  split_ifs <;> ring

/-- The constant coefficient of `e2DiffMulE4 α β` is `α - 1`. -/
@[simp]
theorem qExpansion_coeff_zero_e2DiffMulE4 (α β : ℕ) [NeZero α] [NeZero β] :
    (qExpansion 1 (e2DiffMulE4 α β)).coeff 0 = (α : ℂ) - 1 := by
  simpa using qExpansion_coeff_e2DiffMulE4 α β 0

private lemma sum_antidiagonal_split {n : ℕ} (hn : n ≠ 0) (f : ℕ × ℕ → ℂ) :
    ∑ p ∈ Finset.antidiagonal n, f p =
      f (0, n) + f (n, 0) +
        ∑ p ∈ (Finset.antidiagonal n).filter (fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0), f p := by
  have hne : (0, n) ≠ (n, 0) := fun h ↦ hn (congrArg Prod.fst h).symm
  have hpart : Finset.antidiagonal n =
      insert (0, n) (insert (n, 0)
        ((Finset.antidiagonal n).filter fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0)) := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_antidiagonal, Prod.ext_iff]
    constructor
    · intro hp
      rcases eq_or_ne p.1 0 with h1 | h1
      · exact Or.inl ⟨h1, by omega⟩
      · rcases eq_or_ne p.2 0 with h2 | h2
        · exact Or.inr (Or.inl ⟨by omega, h2⟩)
        · exact Or.inr (Or.inr ⟨hp, h1, h2⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hp, -⟩) <;> [omega; omega; exact hp]
  conv_lhs => rw [hpart]
  rw [Finset.sum_insert (by simp [hne]), Finset.sum_insert (by simp), add_assoc]

/-- Positive `q`-expansion coefficients of `e2DiffMulE4 α β` with the `p = (0, n)` and `p = (n, 0)`
boundary terms separated from the interior convolution sum. -/
theorem qExpansion_coeff_e2DiffMulE4_of_ne_zero (α β : ℕ) [NeZero α] [NeZero β]
    {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 (e2DiffMulE4 α β)).coeff n =
      ((α : ℂ) - 1) * (if β ∣ n then 240 * (σ 3 (n / β) : ℂ) else 0) +
      24 * ((σ 1 n : ℂ) - if α ∣ n then (α : ℂ) * (σ 1 (n / α) : ℂ) else 0) +
      ∑ p ∈ (Finset.antidiagonal n).filter (fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0),
        24 * ((σ 1 p.1 : ℂ) - if α ∣ p.1 then (α : ℂ) * (σ 1 (p.1 / α) : ℂ) else 0) *
        (if β ∣ p.2 then 240 * (σ 3 (p.2 / β) : ℂ) else 0) := by
  rw [qExpansion_coeff_e2DiffMulE4, sum_antidiagonal_split hn]
  simp only [hn, ↓reduceIte, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
  simp [h1, h2]

/-- The `n`-th `q`-expansion coefficient of `e4MulE2Diff α β` as a divisor convolution sum. -/
theorem qExpansion_coeff_e4MulE2Diff (α β : ℕ) [NeZero α] [NeZero β] (n : ℕ) :
    (qExpansion 1 (e4MulE2Diff α β)).coeff n =
      ∑ p ∈ Finset.antidiagonal n,
        (if p.1 = 0 then 1
          else if α ∣ p.1 then 240 * (σ 3 (p.1 / α) : ℂ) else 0) *
        (if p.2 = 0 then 1 - (β : ℂ)
          else -24 * ((σ 1 p.2 : ℂ) - if β ∣ p.2 then (β : ℂ) * (σ 1 (p.2 / β) : ℂ) else 0)) := by
  rw [qExpansion_e4MulE2Diff, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [qExpansion_coeff_raisedE4, qExpansion_coeff_correctedE2]

/-- The constant coefficient of `e4MulE2Diff α β` is `1 - β`. -/
@[simp]
theorem qExpansion_coeff_zero_e4MulE2Diff (α β : ℕ) [NeZero α] [NeZero β] :
    (qExpansion 1 (e4MulE2Diff α β)).coeff 0 = 1 - (β : ℂ) := by
  simpa using qExpansion_coeff_e4MulE2Diff α β 0

/-- Positive `q`-expansion coefficients of `e4MulE2Diff α β` with the `p = (0, n)` and `p = (n, 0)`
boundary terms separated from the interior convolution sum. -/
theorem qExpansion_coeff_e4MulE2Diff_of_ne_zero (α β : ℕ) [NeZero α] [NeZero β]
    {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 (e4MulE2Diff α β)).coeff n =
      -24 * ((σ 1 n : ℂ) - if β ∣ n then (β : ℂ) * (σ 1 (n / β) : ℂ) else 0) +
      (if α ∣ n then 240 * (σ 3 (n / α) : ℂ) else 0) * (1 - (β : ℂ)) +
      ∑ p ∈ (Finset.antidiagonal n).filter (fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0),
        (if α ∣ p.1 then 240 * (σ 3 (p.1 / α) : ℂ) else 0) *
        (-24 * ((σ 1 p.2 : ℂ) - if β ∣ p.2 then (β : ℂ) * (σ 1 (p.2 / β) : ℂ) else 0)) := by
  rw [qExpansion_coeff_e4MulE2Diff, sum_antidiagonal_split hn]
  simp only [hn, ↓reduceIte, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
  simp [h1, h2]

private lemma constantTermAt_restrict_eq {M N : ℕ} [NeZero M] [NeZero N] (h : M ∣ N) {k : ℤ}
    (f : ModularForm ((Gamma0 M).map (mapGL ℝ)) k) (γ : SL(2, ℤ)) :
    constantTermAt γ (f.restrict (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd h))) =
      constantTermAt γ f := by
  rw [constantTermAt_eq_valueAtInfty, constantTermAt_eq_valueAtInfty]; rfl

private lemma constantTermAt_mcast_eq {N : ℕ} [NeZero N] {k₁ k₂ : ℤ} (hk : k₁ = k₂)
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k₁) (γ : SL(2, ℤ)) :
    constantTermAt γ (ModularForm.mcast hk f) = constantTermAt γ f := by
  subst hk; rfl

private lemma int_gcd_gcd_of_dvd {N t : ℕ} (ht : t ∣ N) (c : ℤ) :
    Int.gcd c t = Nat.gcd (Int.gcd c N) t := by
  change c.natAbs.gcd t = (c.natAbs.gcd N).gcd t
  rw [Nat.gcd_assoc, Nat.gcd_eq_right ht]

private theorem existsUnique_sub_sum_raisedE6_mem_cuspFormSubmodule
    (N : ℕ) [NeZero N] (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) 6)
    (b : N.divisors → ℂ)
    (hb : ∀ γ : SL(2, ℤ), constantTermAt γ f =
      b ⟨Int.gcd (γ 1 0) N,
        Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _), NeZero.ne N⟩⟩) :
    ∃! X : N.divisors → ℂ,
      (f - ∑ t : N.divisors,
          (let _ : NeZero t.1 := ⟨(Nat.pos_of_mem_divisors t.2).ne'⟩
          X t • raisedE6 N t.1 (Nat.dvd_of_mem_divisors t.2))) ∈
        cuspFormSubmodule ((Gamma0 N).map (mapGL ℝ)) 6 := by
  classical
  let M : Matrix N.divisors N.divisors ℂ :=
    Matrix.of fun d t ↦ (Nat.gcd d.val t.val : ℂ) ^ 6 / (t.val : ℂ) ^ 6
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_gcdPowDivisorMatrix N)
  let X₀ : N.divisors → ℂ := M⁻¹ *ᵥ b
  have hMX₀ : M *ᵥ X₀ = b := by
    calc M *ᵥ (M⁻¹ *ᵥ b) = (M * M⁻¹) *ᵥ b := Matrix.mulVec_mulVec b M M⁻¹
      _ = b := by rw [Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  have hct (X : N.divisors → ℂ) (γ : SL(2, ℤ)) :
      constantTermAt γ (∑ t : N.divisors,
          let _ : NeZero t.1 := ⟨(Nat.pos_of_mem_divisors t.2).ne'⟩
          X t • raisedE6 N t.1 (Nat.dvd_of_mem_divisors t.2)) =
        ∑ t : N.divisors,
          X t * ((Nat.gcd (Int.gcd (γ 1 0) N) t.val : ℂ) ^ 6 / (t.val : ℂ) ^ 6) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    let _ : NeZero t.1 := ⟨(Nat.pos_of_mem_divisors t.2).ne'⟩
    rw [map_smul, smul_eq_mul, constantTermAt_raisedE6,
      int_gcd_gcd_of_dvd (Nat.dvd_of_mem_divisors t.2) (γ 1 0)]
  have hmem₀ : (f - ∑ t : N.divisors,
        (let _ : NeZero t.1 := ⟨(Nat.pos_of_mem_divisors t.2).ne'⟩
        X₀ t • raisedE6 N t.1 (Nat.dvd_of_mem_divisors t.2))) ∈
      cuspFormSubmodule ((Gamma0 N).map (mapGL ℝ)) 6 := by
    rw [mem_cuspFormSubmodule_iff_constantTermAt_eq_zero]
    intro γ; rw [map_sub, sub_eq_zero, hb γ, hct X₀ γ]
    let dγ : N.divisors := ⟨Int.gcd (γ 1 0) N,
      Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _), NeZero.ne N⟩⟩
    have hsum : ∑ t : N.divisors, X₀ t * ((Nat.gcd dγ.val t.val : ℂ) ^ 6 / (t.val : ℂ) ^ 6) =
        (M *ᵥ X₀) dγ := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun t _ ↦ mul_comm (X₀ t) _
    exact (hsum.trans (congrFun hMX₀ dγ)).symm
  refine ⟨X₀, hmem₀, fun X' hX' ↦ ?_⟩
  have hcusp : (∑ t : N.divisors,
        (let _ : NeZero t.1 := ⟨(Nat.pos_of_mem_divisors t.2).ne'⟩
        (X₀ t - X' t) • raisedE6 N t.1 (Nat.dvd_of_mem_divisors t.2))) ∈
      cuspFormSubmodule ((Gamma0 N).map (mapGL ℝ)) 6 := by
    have hsub := Submodule.sub_mem _ hX' hmem₀
    convert hsub using 1; simp only [sub_smul, Finset.sum_sub_distrib]; abel_nf
  have hM_diff : M *ᵥ (X₀ - X') = 0 := by
    ext d
    have h0 := (mem_cuspFormSubmodule_iff_constantTermAt_eq_zero _).mp hcusp (divisorCuspRep d)
    rw [hct] at h0
    have hd : Int.gcd (divisorCuspRep d 1 0) N = d.val := by
      rw [coe_divisorCuspRep]; simpa using Nat.gcd_eq_left (Nat.dvd_of_mem_divisors d.2)
    rw [hd] at h0
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.zero_apply]
    rw [← h0]; exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ (X₀ t - X' t)
  have hdiff0 : X₀ - X' = 0 := by
    calc X₀ - X' = (1 : Matrix N.divisors N.divisors ℂ) *ᵥ (X₀ - X') := (Matrix.one_mulVec _).symm
      _ = (M⁻¹ * M) *ᵥ (X₀ - X') := by rw [Matrix.nonsing_inv_mul M hdet]
      _ = M⁻¹ *ᵥ (M *ᵥ (X₀ - X')) := (Matrix.mulVec_mulVec _ M⁻¹ M).symm
      _ = 0 := by rw [hM_diff, Matrix.mulVec_zero]
  exact (sub_eq_zero.mp hdiff0).symm

/-- **Cusp-constancy decomposition of `(α E₂(α z) - E₂(z)) E₄(β z)`**: for EVERY `α, β ≥ 1`,
its constant terms depend only on `gcd(γ₁₀, α β)`, so subtracting a unique linear combination of
`{E₆(t z) | t ∣ α β}` yields a cusp form in `S_6(Γ₀(α β))`. -/
theorem exists_e2DiffMulE4_sub_sum_raisedE6_mem_cuspFormSubmodule (α β : ℕ) [NeZero α] [NeZero β] :
    ∃! X : (α * β).divisors → ℂ,
      (e2DiffMulE4 α β - ∑ t : (α * β).divisors,
          (let _ : NeZero t.1 := ⟨(Nat.pos_of_mem_divisors t.2).ne'⟩
          X t • raisedE6 (α * β) t.1 (Nat.dvd_of_mem_divisors t.2))) ∈
        cuspFormSubmodule ((Gamma0 (α * β)).map (mapGL ℝ)) 6 := by
  let b : (α * β).divisors → ℂ := fun d ↦
    ((Nat.gcd d.val α : ℂ) ^ 2 / α - 1) * ((Nat.gcd d.val β : ℂ) ^ 4 / β ^ 4)
  refine existsUnique_sub_sum_raisedE6_mem_cuspFormSubmodule (α * β) (e2DiffMulE4 α β) b fun γ ↦ ?_
  rw [e2DiffMulE4_def, constantTermAt_mcast_eq, constantTermAt_mul, map_neg,
    constantTermAt_restrict_eq (dvd_mul_right α β), constantTermAt_correctedE2,
    constantTermAt_raisedE4]
  simp only [b]
  rw [int_gcd_gcd_of_dvd (dvd_mul_right α β) (γ 1 0),
    int_gcd_gcd_of_dvd (dvd_mul_left β α) (γ 1 0)]
  ring

/-- **Cusp-constancy decomposition of `E₄(α z) (E₂(z) - β E₂(β z))`**: for EVERY `α, β ≥ 1`,
subtracting a unique linear combination of `{E₆(t z) | t ∣ α β}` yields a cusp form in
`S_6(Γ₀(α β))`. -/
theorem exists_e4MulE2Diff_sub_sum_raisedE6_mem_cuspFormSubmodule (α β : ℕ) [NeZero α] [NeZero β] :
    ∃! X : (α * β).divisors → ℂ,
      (e4MulE2Diff α β - ∑ t : (α * β).divisors,
          (let _ : NeZero t.1 := ⟨(Nat.pos_of_mem_divisors t.2).ne'⟩
          X t • raisedE6 (α * β) t.1 (Nat.dvd_of_mem_divisors t.2))) ∈
        cuspFormSubmodule ((Gamma0 (α * β)).map (mapGL ℝ)) 6 := by
  let b : (α * β).divisors → ℂ := fun d ↦
    ((Nat.gcd d.val α : ℂ) ^ 4 / α ^ 4) * (1 - (Nat.gcd d.val β : ℂ) ^ 2 / β)
  refine existsUnique_sub_sum_raisedE6_mem_cuspFormSubmodule (α * β) (e4MulE2Diff α β) b fun γ ↦ ?_
  rw [e4MulE2Diff_def, constantTermAt_mcast_eq, constantTermAt_mul, constantTermAt_raisedE4,
    constantTermAt_restrict_eq (dvd_mul_left β α), constantTermAt_correctedE2]
  simp only [b]
  rw [int_gcd_gcd_of_dvd (dvd_mul_right α β) (γ 1 0),
    int_gcd_gcd_of_dvd (dvd_mul_left β α) (γ 1 0)]

end RaisedEisenstein

/-! ### 3. `Γ₀(N)` Sturm Bound and Raised Quadratic-Character Eisenstein Series -/

section SturmAndTwistedEisenstein

/-- **Sturm equality on `Γ₀(N)`**: two weight-`k` modular forms on `Γ₀(N)` whose `q`-expansions
at `∞` agree through degree `⌊k · [SL₂(ℤ) : Γ₀(N)] / 12⌋` are equal. -/
theorem eq_of_qExpansion_Gamma0_sturm {N k : ℕ} [NeZero N]
    {f g : ModularForm ((Gamma0 N).map (mapGL ℝ)) k}
    (h : ∀ i ≤ (k * (Gamma0 N).index) / 12,
      (qExpansion 1 f).coeff i = (qExpansion 1 g).coeff i) : f = g := by
  refine sub_eq_zero.mp (sturm_bound_finiteIndex_SL2Z (f - g) ?_)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0 N]
  refine lt_of_lt_of_le (show (((((k : ℤ) * (Gamma0 N).index).toNat / 12 : ℕ) : ℕ∞)) <
      (((((k : ℤ) * (Gamma0 N).index).toNat / 12 + 1 : ℕ) : ℕ∞)) by
      exact_mod_cast Nat.lt_succ_self _)
    (PowerSeries.nat_le_order _ _ fun i hi ↦ ?_)
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos (one_mem_strictPeriods_Gamma0_map N),
    map_sub, sub_eq_zero]
  exact h i (by
    have hto : ((k : ℤ) * (Gamma0 N).index).toNat = k * (Gamma0 N).index := by
      exact_mod_cast Int.toNat_natCast (k * (Gamma0 N).index)
    omega)

private def quadCharIndex {N k u : ℕ} (heven : Even k) (t : ℕ) (χ : DirichletCharacter ℂ u)
    (hprim : χ.IsPrimitive) (hquad : χ * χ = 1) (hdvd : t * (u * u) ∣ N) :
    CharIndex N k where
  u := u
  v := u
  t := t
  psi := χ
  phi := χ
  psi_primitive := hprim
  phi_primitive := hprim
  parity := by
    have h1 : χ (-1) * χ (-1) = 1 := by
      rw [← MulChar.mul_apply, hquad, MulChar.one_apply isUnit_one.neg]
    rw [h1, (heven.natCast (α := ℤ)).neg_one_zpow]
  level_dvd := hdvd

private lemma quadCharIndex_nebentypus {N k u : ℕ} (heven : Even k) (t : ℕ)
    (χ : DirichletCharacter ℂ u) (hprim : χ.IsPrimitive) (hquad : χ * χ = 1)
    (hdvd : t * (u * u) ∣ N) :
    (quadCharIndex heven t χ hprim hquad hdvd).nebentypus = 1 := by
  rw [CharIndex.nebentypus_def]
  have hdu : u ∣ N := (dvd_mul_right u u).trans ((dvd_mul_left (u * u) t).trans hdvd)
  have h1 : χ.changeLevel hdu * χ.changeLevel hdu = 1 := by
    rw [← map_mul, hquad, DirichletCharacter.changeLevel_one]
  change (χ.changeLevel hdu * χ.changeLevel hdu).toUnitHom = 1
  rw [h1]
  ext x
  simp

/-- The raised weight-`k` twisted Eisenstein series `E_{k, χ, χ}(t z)` in `M_k(Γ₀(N))` associated
to a primitive quadratic Dirichlet character `χ` of conductor `u` and raising factor `t` with
`t · u² ∣ N`. -/
def gamma0TwistedEisenstein (N k : ℕ) [NeZero N] (hk : 3 ≤ (k : ℤ)) (heven : Even k) {u : ℕ}
    (t : ℕ) (χ : DirichletCharacter ℂ u) (hprim : χ.IsPrimitive) (hquad : χ * χ = 1)
    (hdvd : t * (u * u) ∣ N) :
    ModularForm ((Gamma0 N).map (mapGL ℝ)) k :=
  TauCeti.modFormCharSpaceOneEquiv N k
    ((quadCharIndex heven t χ hprim hquad hdvd).inCharSpace hk
      (quadCharIndex_nebentypus heven t χ hprim hquad hdvd))

/-- Every raised quadratic-character twisted Eisenstein series lies in `gamma0EisensteinSubspace`.
-/
theorem gamma0TwistedEisenstein_mem_gamma0EisensteinSubspace (N k : ℕ) [NeZero N]
    (hk : 3 ≤ (k : ℤ)) (heven : Even k) {u : ℕ} (t : ℕ) (χ : DirichletCharacter ℂ u)
    (hprim : χ.IsPrimitive) (hquad : χ * χ = 1) (hdvd : t * (u * u) ∣ N) :
    gamma0TwistedEisenstein N k hk heven t χ hprim hquad hdvd ∈
      gamma0EisensteinSubspace N k hk := by
  rw [gamma0TwistedEisenstein, mem_gamma0EisensteinSubspace_iff, LinearEquiv.symm_apply_apply]
  exact TauCeti.mem_eisensteinSubspace (N := N) (k := k) (chi := 1) hk
    (quadCharIndex heven t χ hprim hquad hdvd)
    (quadCharIndex_nebentypus heven t χ hprim hquad hdvd)

/-- The `q`-expansion of `gamma0TwistedEisenstein` coincides with that of the underlying
`CharIndex.form`. -/
private lemma qExpansion_gamma0TwistedEisenstein (N k : ℕ) [NeZero N] (hk : 3 ≤ (k : ℤ))
    (heven : Even k) {u : ℕ} (t : ℕ) (χ : DirichletCharacter ℂ u) (hprim : χ.IsPrimitive)
    (hquad : χ * χ = 1) (hdvd : t * (u * u) ∣ N) :
    qExpansion 1 (gamma0TwistedEisenstein N k hk heven t χ hprim hquad hdvd) =
      qExpansion 1 ((quadCharIndex heven t χ hprim hquad hdvd).form hk) := by
  have hcoe : ⇑(gamma0TwistedEisenstein N k hk heven t χ hprim hquad hdvd) =
      ⇑((quadCharIndex heven t χ hprim hquad hdvd).form hk) := by
    ext z
    simp [gamma0TwistedEisenstein, TauCeti.coe_modFormCharSpaceOneEquiv_apply,
      CharIndex.coe_inCharSpace]
  ext m
  rw [qExpansion_coeff, qExpansion_coeff, hcoe]

/-- For a nontrivial primitive quadratic character (`1 < u`), the constant term at `∞` of
`gamma0TwistedEisenstein` is `0`. -/
@[simp]
theorem qExpansion_coeff_zero_gamma0TwistedEisenstein (N k : ℕ) [NeZero N] (hk : 3 ≤ (k : ℤ))
    (heven : Even k) {u : ℕ} (hu : 1 < u) (t : ℕ) (χ : DirichletCharacter ℂ u)
    (hprim : χ.IsPrimitive) (hquad : χ * χ = 1) (hdvd : t * (u * u) ∣ N) :
    (qExpansion 1 (gamma0TwistedEisenstein N k hk heven t χ hprim hquad hdvd)).coeff 0 = 0 := by
  rw [qExpansion_gamma0TwistedEisenstein, CharIndex.form_def]
  have ht0 : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd hdvd)
  have huu0 : NeZero (u * u) := NeZero.of_dvd (dvd_of_mul_left_dvd hdvd)
  have hu0 : NeZero u := NeZero.of_dvd ((dvd_mul_right u u).trans (dvd_of_mul_left_dvd hdvd))
  change (qExpansion 1 (normalizedCharEisensteinSeriesMFRaise χ χ t hk hdvd)).coeff 0 = 0
  rw [qExpansion_normalizedCharEisensteinSeriesMFRaise χ χ hk hdvd]
  rw [show (0 : ℕ) = t * 0 from (mul_zero t).symm, PowerSeries.coeff_expand_mul]
  rw [normalizedCharEisensteinSeriesMF_def χ χ hk dvd_rfl]
  rw [← ModularForm.qExpansionLinearMap_apply one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map (u * u))]
  rw [map_smul, PowerSeries.coeff_smul, smul_eq_mul,
    ModularForm.qExpansionLinearMap_apply]
  have hpar : χ (-1) * χ (-1) = (-1) ^ k := by
    have h1 : χ (-1) * χ (-1) = 1 := by
      rw [← MulChar.mul_apply, hquad, MulChar.one_apply isUnit_one.neg]
    rw [h1, heven.neg_one_pow]
  rw [qExpansion_charEisensteinSeriesMF_coeff χ χ hk dvd_rfl hpar 0]
  have : Nontrivial (ZMod u) := ZMod.nontrivial_iff.mpr hu.ne'
  simp [MulChar.map_zero]

/-- For `n ≠ 0`, the `n`-th Fourier coefficient of `gamma0TwistedEisenstein` equals
`χ(n / t) σ_{k - 1}(n / t)` when `t ∣ n`, and `0` otherwise. -/
theorem qExpansion_coeff_gamma0TwistedEisenstein_of_ne_zero (N k : ℕ) [NeZero N]
    (hk : 3 ≤ (k : ℤ)) (heven : Even k) {u : ℕ} (t : ℕ) (χ : DirichletCharacter ℂ u)
    (hprim : χ.IsPrimitive) (hquad : χ * χ = 1) (hdvd : t * (u * u) ∣ N) {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 (gamma0TwistedEisenstein N k hk heven t χ hprim hquad hdvd)).coeff n =
      if t ∣ n then χ ((n / t : ℕ) : ZMod u) * (σ (k - 1) (n / t) : ℂ) else 0 := by
  rw [qExpansion_gamma0TwistedEisenstein, CharIndex.qExpansion_form_coeff _ hk hn]
  change (if t ∣ n then DirichletCharacter.twistedDivisorSum (k - 1) χ χ (n / t) else 0) = _
  split_ifs with htn
  · rw [DirichletCharacter.twistedDivisorSum_apply, ArithmeticFunction.sigma_apply]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdm : d ∣ n / t := Nat.dvd_of_mem_divisors hd
    rw [← map_mul, ← Nat.cast_mul, Nat.div_mul_cancel hdm]
  · rfl

end SturmAndTwistedEisenstein

end ModularForm

end
