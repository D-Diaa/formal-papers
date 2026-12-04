module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Nakayama
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
public import PaperLib.NumberTheory.ModularityLifting.HidaFamily.FullHeckeAlgebra
public import TauCeti.AlgebraicGeometry.ModularCurve.YOne
public import TauCeti.NumberTheory.ModularForms.Newforms.Decomposition
public import TauCeti.NumberTheory.ModularForms.Newforms.NumberField
public import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Nebentypus
public import TauCeti.RingTheory.RootsOfUnity.Basic

import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# Strong Multiplicity One Cutout and Degenerate Modular Frobenius Power Scalarization

Building on `CastelnuovoCorrespondence`, this module constructs the prime-to-`M ℓ` Strong
Multiplicity One idempotent cutout on `S₂(Γ₁(M))` at an auxiliary level `M = q₀ * N` and proves
the degenerate modular Frobenius power scalarization identity under standard Lean axioms:

1. **Auxiliary level `M = q₀ * N` and `𝕋'ℚ(M, 2)`**: choosing an auxiliary prime `q₀ ≥ 5` with
   `¬ q₀ ∣ N * ℓ` (`M := auxLevel N ℓ`, `5 ≤ M`, `N ∣ M`, `¬ ℓ ∣ M`), we construct `𝕋'ℤ(M, 2)`
   and `𝕋'ℚ(M, 2)` inside `End_ℂ(S₂(Γ₁(M)))`, prove finite-dimensionality, commutativity, and
   reducedness via `HidaFamily.fullHeckeAlgebraInt M 2`, construct the idempotent projector
   `e_f ∈ 𝕋'ℚ(M, 2)` fixing `f_M`, and prove `e_f * T_ℓ = e_f * A_ℓ` via Strong Multiplicity One.
2. **Degenerate discriminant and Frobenius power scalarization**: when `a_ℓ(f)² = 4 χ_f(ℓ) ℓ`,
   we prove `e_f * (A_ℓ² - 4 ⟨ℓ⟩ ℓ) = 0`, deduce `ẽ_f * (2 Frob_ℓ - Ã_ℓ) = 0` by Castelnuovo
   Rosati-stable reducedness on any Castelnuovo-positive correspondence ring (in particular
   `CorrZero` on `ModCurveFunctionField M ℓ`), and clear denominators at `s := 4 * Nat.totient M`
   to obtain `N₁ > 0` and `E₁ ∈ 𝕋'ℤ(M, 2)` acting on `f_M` by `N₁` with
   `Ẽ₁ * Frob_ℓ ^ s = (ℓ ^ (s / 2) : ℕ) • Ẽ₁`.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton Univ.
  Press (1971), Chapters 3 and 7.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  **228**, Springer (2005), §5.8 and §6.5.
-/

public section

open AlgebraicGeometry CategoryTheory CongruenceSubgroup HeckeRing.GL2 Matrix.SpecialLinearGroup
open ModularForm PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open TauCeti UpperHalfPlane
open scoped IntermediateField MatrixGroups ModularForm TensorProduct

namespace PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity

/-! ### 1. Auxiliary Level `M = q₀ * N`, `𝕋'ℚ(M, 2)`, and Strong Multiplicity One Cutout -/

section PrimeToLevelEllHecke

/-- Canonical auxiliary prime `q₀ ≥ 5` with `¬ q₀ ∣ N * ℓ`, chosen above `max 5 (N * ℓ + 1)`. -/
noncomputable def auxPrime (N ℓ : ℕ) : ℕ :=
  (Nat.exists_infinite_primes (max 5 (N * ℓ + 1))).choose

theorem prime_auxPrime (N ℓ : ℕ) : (auxPrime N ℓ).Prime :=
  (Nat.exists_infinite_primes (max 5 (N * ℓ + 1))).choose_spec.2

theorem five_le_auxPrime (N ℓ : ℕ) : 5 ≤ auxPrime N ℓ :=
  (le_max_left 5 (N * ℓ + 1)).trans (Nat.exists_infinite_primes (max 5 (N * ℓ + 1))).choose_spec.1

private theorem mul_succ_le_auxPrime (N ℓ : ℕ) : N * ℓ + 1 ≤ auxPrime N ℓ :=
  (le_max_right 5 (N * ℓ + 1)).trans
    (Nat.exists_infinite_primes (max 5 (N * ℓ + 1))).choose_spec.1

theorem auxPrime_not_dvd_mul (N ℓ : ℕ) [NeZero N] (hℓ : ℓ.Prime) :
    ¬ auxPrime N ℓ ∣ N * ℓ := fun hdvd ↦ by
  have hgt := mul_succ_le_auxPrime N ℓ
  have hle := Nat.le_of_dvd (Nat.mul_pos (NeZero.pos N) hℓ.pos) hdvd
  omega

/-- Auxiliary level `M := auxPrime N ℓ * N`. -/
noncomputable def auxLevel (N ℓ : ℕ) : ℕ := auxPrime N ℓ * N

instance instNeZeroAuxLevel (N ℓ : ℕ) [NeZero N] : NeZero (auxLevel N ℓ) :=
  ⟨Nat.mul_ne_zero (prime_auxPrime N ℓ).ne_zero (NeZero.ne N)⟩

/-- Basic arithmetic properties of `M := auxLevel N ℓ`: `5 ≤ M`, `N ∣ M`, and `¬ ℓ ∣ M`. -/
theorem auxLevel_spec (N ℓ : ℕ) [NeZero N] (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) :
    5 ≤ auxLevel N ℓ ∧ N ∣ auxLevel N ℓ ∧ ¬ ℓ ∣ auxLevel N ℓ := by
  refine ⟨(by simpa using five_le_auxPrime N ℓ : 5 ≤ auxPrime N ℓ * 1).trans
    (Nat.mul_le_mul_left _ NeZero.one_le), dvd_mul_left N _, fun hdiv ↦ ?_⟩
  rcases hℓ.dvd_mul.mp hdiv with hℓq | hℓN'
  · have heq : ℓ = auxPrime N ℓ := (Nat.prime_dvd_prime_iff_eq hℓ (prime_auxPrime N ℓ)).mp hℓq
    have hgt := mul_succ_le_auxPrime N ℓ
    have hN1 : 1 ≤ N := NeZero.one_le
    nlinarith
  · exact hℓN hℓN'

/-- Generators `{T_q}_{q ∤ M ℓ} ∪ {⟨u⟩}_{u ∈ (ZMod M)ˣ}` of `𝕋'ℤ(M, 2)` on `S₂(Γ₁(M))`. -/
noncomputable def primeToLevelEllHeckeGenerators (M ℓ : ℕ) [NeZero M] :
    Set (Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) 2)) :=
  Set.range (fun q : {q : ℕ // q.Prime ∧ ¬ q ∣ M * ℓ} ↦ @heckeTCuspNat M _ 2 q.1 ⟨q.2.1.ne_zero⟩) ∪
    Set.range (diamondOpCusp (N := M) 2)

/-- Integral prime-to-`M ℓ` cuspidal Hecke algebra `𝕋'ℤ(M, 2)` on `S₂(Γ₁(M))`. -/
noncomputable def primeToLevelEllHeckeAlgebraInt (M ℓ : ℕ) [NeZero M] :
    Subalgebra ℤ (Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) 2)) :=
  Algebra.adjoin ℤ (primeToLevelEllHeckeGenerators M ℓ)

/-- Canonical `ℚ`-algebra structure on `End_ℂ(S₂(Γ₁(M)))` by restricting scalars from `ℂ`. -/
@[instance_reducible]
noncomputable scoped instance instAlgebraRatCuspEnd (M : ℕ) :
    Algebra ℚ (Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) 2)) :=
  Algebra.restrictScalars ℚ ℂ _

/-- Rational prime-to-`M ℓ` cuspidal Hecke algebra `𝕋'ℚ(M, 2)` on `S₂(Γ₁(M))`. -/
noncomputable def primeToLevelEllHeckeAlgebraRat (M ℓ : ℕ) [NeZero M] :
    Subalgebra ℚ (Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) 2)) :=
  Algebra.adjoin ℚ (primeToLevelEllHeckeAlgebraInt M ℓ : Set _)

theorem heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (M ℓ : ℕ) [NeZero M]
    {q : ℕ} (hq : q.Prime) (hqMℓ : ¬ q ∣ M * ℓ) :
    @heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩ ∈ primeToLevelEllHeckeAlgebraInt M ℓ :=
  Algebra.subset_adjoin (Or.inl ⟨⟨q, hq, hqMℓ⟩, rfl⟩)

theorem diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (M ℓ : ℕ) [NeZero M] (u : (ZMod M)ˣ) :
    diamondOpCusp 2 u ∈ primeToLevelEllHeckeAlgebraInt M ℓ :=
  Algebra.subset_adjoin (Or.inr ⟨u, rfl⟩)

theorem primeToLevelEllHeckeAlgebraInt_le_rat (M ℓ : ℕ) [NeZero M] :
    (primeToLevelEllHeckeAlgebraInt M ℓ :
      Set (Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) 2))) ⊆
        (primeToLevelEllHeckeAlgebraRat M ℓ : Set _) :=
  Algebra.subset_adjoin

theorem primeToLevelEllHeckeAlgebraInt_le_full (M ℓ : ℕ) [NeZero M] :
    primeToLevelEllHeckeAlgebraInt M ℓ ≤ HidaFamily.fullHeckeAlgebraInt M 2 := by
  rw [primeToLevelEllHeckeAlgebraInt, Algebra.adjoin_le_iff]
  rintro _ (⟨⟨q, hq, _⟩, rfl⟩ | ⟨u, rfl⟩)
  · exact HidaFamily.heckeTCuspNat_mem_fullHeckeAlgebraInt M 2 hq
  · exact HidaFamily.diamondOpCusp_mem_fullHeckeAlgebraInt M 2 u

/-- `𝕋'ℤ(M, 2)` is finitely generated as a `ℤ`-module. -/
theorem moduleFinite_primeToLevelEllHeckeAlgebraInt (M ℓ : ℕ) [NeZero M] :
    Module.Finite ℤ (primeToLevelEllHeckeAlgebraInt M ℓ) := by
  let _ : Module.Finite ℤ (HidaFamily.fullHeckeAlgebraInt M 2) :=
    HidaFamily.moduleFinite_fullHeckeAlgebraInt M le_rfl
  let inc : primeToLevelEllHeckeAlgebraInt M ℓ →ₗ[ℤ] HidaFamily.fullHeckeAlgebraInt M 2 :=
    { toFun := fun x ↦ ⟨x.1, primeToLevelEllHeckeAlgebraInt_le_full M ℓ x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  exact Module.Finite.of_injective inc fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : HidaFamily.fullHeckeAlgebraInt M 2 → _) h)

/-- `𝕋'ℚ(M, 2)` is finite-dimensional over `ℚ`. -/
theorem finiteDimensional_primeToLevelEllHeckeAlgebraRat (M ℓ : ℕ) [NeZero M] :
    FiniteDimensional ℚ (primeToLevelEllHeckeAlgebraRat M ℓ) := by
  have hfg : (primeToLevelEllHeckeAlgebraInt M ℓ).toSubmodule.FG :=
    (Module.Finite.iff_fg (N := (primeToLevelEllHeckeAlgebraInt M ℓ).toSubmodule)).mp
      (moduleFinite_primeToLevelEllHeckeAlgebraInt M ℓ)
  refine (Module.Finite.iff_fg (N := (primeToLevelEllHeckeAlgebraRat M ℓ).toSubmodule)).mpr ?_
  rw [primeToLevelEllHeckeAlgebraRat, Algebra.adjoin_coe_eq_span]
  exact hfg.span

/-- Multiplication in `𝕋'ℤ(M, 2)` is commutative (inherited from `fullHeckeAlgebraInt M 2`). -/
theorem mul_comm_primeToLevelEllHeckeAlgebraInt {M ℓ : ℕ} [NeZero M]
    (a b : primeToLevelEllHeckeAlgebraInt M ℓ) : a * b = b * a :=
  Subtype.ext <| congrArg (Subtype.val : HidaFamily.fullHeckeAlgebraInt M 2 → _)
    (mul_comm (⟨a.1, primeToLevelEllHeckeAlgebraInt_le_full M ℓ a.2⟩ :
      HidaFamily.fullHeckeAlgebraInt M 2)
      ⟨b.1, primeToLevelEllHeckeAlgebraInt_le_full M ℓ b.2⟩)

theorem adjoin_rat_mul_comm {A : Type*} [Ring A] [Algebra ℚ A] {S : Set A}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) :
    ∀ a ∈ Algebra.adjoin ℚ S, ∀ b ∈ Algebra.adjoin ℚ S, a * b = b * a := by
  have hgen : ∀ x ∈ S, ∀ y ∈ Algebra.adjoin ℚ S, x * y = y * x := fun x hx y hy ↦ by
    induction hy using Algebra.adjoin_induction with
    | mem z hz => exact hS x hx z hz
    | algebraMap q => exact (Algebra.commutes q x).symm
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
    | mul _ _ _ _ ih₁ ih₂ => rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
  intro a ha b hb
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact hgen x hx b hb
  | algebraMap q => exact Algebra.commutes q b
  | add _ _ _ _ ih₁ ih₂ => rw [add_mul, mul_add, ih₁, ih₂]
  | mul _ _ _ _ ih₁ ih₂ => rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]

/-- Multiplication in `𝕋'ℚ(M, 2)` is commutative. -/
theorem mul_comm_primeToLevelEllHeckeAlgebraRat {M ℓ : ℕ} [NeZero M]
    (a b : primeToLevelEllHeckeAlgebraRat M ℓ) : a * b = b * a :=
  Subtype.ext <| adjoin_rat_mul_comm
    (fun x hx y hy ↦ congrArg Subtype.val
      (mul_comm_primeToLevelEllHeckeAlgebraInt ⟨x, hx⟩ ⟨y, hy⟩)) a.1 a.2 b.1 b.2

@[instance_reducible]
noncomputable instance instCommRingPrimeToLevelEllHeckeAlgebraRat (M ℓ : ℕ) [NeZero M] :
    CommRing (primeToLevelEllHeckeAlgebraRat M ℓ) where
  __ := (inferInstance : Ring (primeToLevelEllHeckeAlgebraRat M ℓ))
  mul_comm := mul_comm_primeToLevelEllHeckeAlgebraRat

private theorem rat_algebraMap_cuspEnd_apply {M : ℕ} (q : ℚ)
    (v : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2) :
    (algebraMap ℚ (Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) 2)) q) v = (q : ℂ) • v :=
  rfl

theorem levelRaise_newform_ne_zero {M M' d : ℕ} [NeZero M'] [NeZero d]
    (hdvd : d * M' ∣ M) (g : Newform M' 2) :
    TauCeti.CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd) g.toCuspForm ≠ 0 :=
  fun h0 ↦ g.ne_zero <| TauCeti.CuspForm.levelRaiseₗ_injective
    (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd)
    (by rw [TauCeti.CuspForm.levelRaiseₗ_apply, h0, map_zero])

theorem exists_smul_levelRaise_of_mem_rat {M ℓ M' d : ℕ} [NeZero M] [NeZero M'] [NeZero d]
    (hdvd : d * M' ∣ M) (g : Newform M' 2)
    {T : Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) 2)}
    (hT : T ∈ primeToLevelEllHeckeAlgebraRat M ℓ) :
    ∃ c : ℂ,
      T (TauCeti.CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd) g.toCuspForm) =
        c • TauCeti.CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd)
          g.toCuspForm := by
  set v := TauCeti.CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd) g.toCuspForm
  have hint : ∀ S ∈ primeToLevelEllHeckeAlgebraInt M ℓ, ∃ c : ℂ, S v = c • v := fun S hS ↦ by
    induction hS using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨⟨q, hq, hqMℓ⟩, rfl⟩ | ⟨u, rfl⟩
      · exact ⟨_, g.heckeTCuspNat_levelRaise_eq_eigenvalue_smul hdvd hq
          (hq.coprime_iff_not_dvd.mpr fun hqM' ↦ hqMℓ (dvd_mul_of_dvd_left hqM' ℓ))⟩
      · refine ⟨(g.χ (ZMod.unitsMap ((Dvd.intro_left d rfl).trans hdvd) u) : ℂ), ?_⟩
        rw [TauCeti.CuspForm.diamondOpCusp_levelRaise hdvd 2 u,
          diamondOpCusp_apply_of_mem_cuspFormCharSpace 2 g.χ _ g.mem_charSpace,
          ← TauCeti.CuspForm.levelRaiseₗ_apply, map_smul, TauCeti.CuspForm.levelRaiseₗ_apply]
    | algebraMap z => exact ⟨(z : ℂ), by simp [Int.cast_smul_eq_zsmul]⟩
    | add _ _ _ _ ihx ihy =>
      obtain ⟨cx, hcx⟩ := ihx; obtain ⟨cy, hcy⟩ := ihy
      exact ⟨cx + cy, by rw [LinearMap.add_apply, hcx, hcy, add_smul]⟩
    | mul _ _ _ _ ihx ihy =>
      obtain ⟨cx, hcx⟩ := ihx; obtain ⟨cy, hcy⟩ := ihy
      exact ⟨cx * cy, by rw [mul_apply_eq_comp, hcy, map_smul, hcx, smul_smul, mul_comm cy cx]⟩
  induction hT using Algebra.adjoin_induction with
  | mem S hS => exact hint S hS
  | algebraMap q => exact ⟨(q : ℂ), rat_algebraMap_cuspEnd_apply q v⟩
  | add _ _ _ _ ihx ihy =>
    obtain ⟨cx, hcx⟩ := ihx; obtain ⟨cy, hcy⟩ := ihy
    exact ⟨cx + cy, by rw [LinearMap.add_apply, hcx, hcy, add_smul]⟩
  | mul _ _ _ _ ihx ihy =>
    obtain ⟨cx, hcx⟩ := ihx; obtain ⟨cy, hcy⟩ := ihy
    exact ⟨cx * cy, by rw [mul_apply_eq_comp, hcy, map_smul, hcx, smul_smul, mul_comm cy cx]⟩

private theorem end_eq_of_forall_levelRaise {M : ℕ} [NeZero M]
    {T₁ T₂ : Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) 2)}
    (h : ∀ (M' d : ℕ) [NeZero M'] [NeZero d] (hdvd : d * M' ∣ M) (g : Newform M' 2),
      T₁ (TauCeti.CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd) g.toCuspForm) =
        T₂ (TauCeti.CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd)
          g.toCuspForm)) :
    T₁ = T₂ := by
  refine LinearMap.ext fun F ↦ ?_
  have hmem : F ∈ Submodule.span ℂ {G : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2 |
      ∃ (M' d : ℕ) (_ : NeZero M') (_ : NeZero d) (hdvd : d * M' ∣ M) (g : Newform M' 2),
        TauCeti.CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd) g.toCuspForm =
          G} :=
    (Newform.span_levelRaise_eq_top M 2) ▸ Submodule.mem_top
  refine Submodule.span_induction ?_
    (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂])
    (fun _ _ _ h₁ ↦ by rw [map_smul, map_smul, h₁]) hmem
  rintro _ ⟨M', d, hM', hd, hdvd, g, rfl⟩
  exact @h M' d hM' hd hdvd g

/-- `𝕋'ℚ(M, 2)` is a reduced ring (`IsReduced (primeToLevelEllHeckeAlgebraRat M ℓ)`). -/
instance instIsReducedPrimeToLevelEllHeckeAlgebraRat (M ℓ : ℕ) [NeZero M] :
    IsReduced (primeToLevelEllHeckeAlgebraRat M ℓ) := by
  refine ⟨fun T ⟨n, hn⟩ ↦ Subtype.ext <| end_eq_of_forall_levelRaise fun M' d _ _ hdvd g ↦ ?_⟩
  set v := TauCeti.CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd) g.toCuspForm
  obtain ⟨c, hc⟩ := exists_smul_levelRaise_of_mem_rat hdvd g T.2
  have hpow : ∀ m : ℕ, (T.1 ^ m) v = (c ^ m) • v := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hc, smul_smul, pow_succ]
  have hTn : T.1 ^ n = 0 := by rw [← Subalgebra.coe_pow, hn, ZeroMemClass.coe_zero]
  have hv0 : (c ^ n) • v = 0 := by rw [← hpow n, hTn, LinearMap.zero_apply]
  have hc0 : c = 0 := eq_zero_of_pow_eq_zero
    ((smul_eq_zero.mp hv0).resolve_right (levelRaise_newform_ne_zero hdvd g))
  rw [hc, hc0, zero_smul]; rfl

/-- Canonical level-raised oldform `f_M := V₁ f ∈ S₂(Γ₁(M))` attached to `f : Newform N 2`. -/
noncomputable def oldspaceEigenform {N M : ℕ} [NeZero N]
    (f : Newform N 2) (hNM : N ∣ M) :
    CuspForm ((Gamma1 M).map (mapGL ℝ)) 2 :=
  TauCeti.CuspForm.levelRaise 1
    (Gamma1_map_le_conjAct_scaleGL_of_dvd (by simpa only [one_mul] using hNM)) f.toCuspForm

theorem oldspaceEigenform_ne_zero {N M : ℕ} [NeZero N]
    (f : Newform N 2) (hNM : N ∣ M) :
    oldspaceEigenform f hNM ≠ 0 :=
  levelRaise_newform_ne_zero (by simpa only [one_mul] using hNM) f

/-- Joint-eigenvector character `levelRaiseChar ℓ hdvd g : 𝕋'ℚ(M, 2) →ₐ[ℚ] ℂ` on `V_d g`. -/
noncomputable def levelRaiseChar {M M' d : ℕ} (ℓ : ℕ) [NeZero M] [NeZero M'] [NeZero d]
    (hdvd : d * M' ∣ M) (g : Newform M' 2) :
    primeToLevelEllHeckeAlgebraRat M ℓ →ₐ[ℚ] ℂ :=
  let v := TauCeti.CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd) g.toCuspForm
  have hv_ne : v ≠ 0 := levelRaise_newform_ne_zero hdvd g
  let eig : primeToLevelEllHeckeAlgebraRat M ℓ → ℂ :=
    fun T ↦ (exists_smul_levelRaise_of_mem_rat hdvd g T.2).choose
  have heig : ∀ T : primeToLevelEllHeckeAlgebraRat M ℓ, T.1 v = eig T • v :=
    fun T ↦ (exists_smul_levelRaise_of_mem_rat hdvd g T.2).choose_spec
  { toFun := eig
    map_one' := smul_left_injective ℂ hv_ne <| (heig 1).symm.trans (one_smul ℂ v).symm
    map_mul' := fun T S ↦ smul_left_injective ℂ hv_ne <| by
      dsimp only
      rw [← heig (T * S), show (T * S).1 v = T.1 (S.1 v) from rfl, heig S, map_smul, heig T,
        smul_smul, mul_comm]
    map_zero' := smul_left_injective ℂ hv_ne <| (heig 0).symm.trans (zero_smul ℂ v).symm
    map_add' := fun T S ↦ smul_left_injective ℂ hv_ne <| by
      dsimp only
      rw [← heig (T + S), show (T + S).1 v = T.1 v + S.1 v from rfl, heig T, heig S, add_smul]
    commutes' := fun q ↦ smul_left_injective ℂ hv_ne <|
      (heig (algebraMap ℚ _ q)).symm.trans (rat_algebraMap_cuspEnd_apply q v) }

theorem levelRaiseChar_spec {M M' d : ℕ} (ℓ : ℕ) [NeZero M] [NeZero M'] [NeZero d]
    (hdvd : d * M' ∣ M) (g : Newform M' 2) (T : primeToLevelEllHeckeAlgebraRat M ℓ) :
    T.1 (TauCeti.CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd) g.toCuspForm) =
      levelRaiseChar ℓ hdvd g T •
        TauCeti.CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd) g.toCuspForm :=
  (exists_smul_levelRaise_of_mem_rat hdvd g T.2).choose_spec

/-- Eigenvalue character `ψ_f : 𝕋'ℚ(M, 2) →ₐ[ℚ] ℂ` attached to `oldspaceEigenform f hNM`. -/
noncomputable def oldspaceEigenformChar {N M : ℕ} (ℓ : ℕ) [NeZero N] [NeZero M]
    (f : Newform N 2) (hNM : N ∣ M) :
    primeToLevelEllHeckeAlgebraRat M ℓ →ₐ[ℚ] ℂ :=
  levelRaiseChar ℓ (d := 1) (by simpa only [one_mul] using hNM) f

theorem oldspaceEigenformChar_spec {N M : ℕ} (ℓ : ℕ) [NeZero N] [NeZero M]
    (f : Newform N 2) (hNM : N ∣ M) (T : primeToLevelEllHeckeAlgebraRat M ℓ) :
    T.1 (oldspaceEigenform f hNM) =
      oldspaceEigenformChar ℓ f hNM T • oldspaceEigenform f hNM :=
  levelRaiseChar_spec ℓ (d := 1) (by simpa only [one_mul] using hNM) f T

/-- Every finite-dimensional reduced commutative `ℚ`-algebra `A` admits for each `ψ : A →ₐ[ℚ] ℂ`
an idempotent `e : A` (`e * e = e`) with `ψ e = 1` and `∀ x : A, ψ x = 0 → e * x = 0`. -/
theorem exists_idempotent_of_algHom_complex {A : Type*} [CommRing A] [IsReduced A]
    [Algebra ℚ A] [FiniteDimensional ℚ A] (ψ : A →ₐ[ℚ] ℂ) :
    ∃ e : A, e * e = e ∧ ψ e = 1 ∧ ∀ x : A, ψ x = 0 → e * x = 0 := by
  let 𝔪 : Ideal A := RingHom.ker ψ.toRingHom
  have _ : IsNoetherian ℚ A := IsNoetherian.iff_fg.mpr inferInstance
  have hfg_ideal : ∀ I : Ideal A, I.FG := fun I ↦ by
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian (I.restrictScalars ℚ)
    refine ⟨s, le_antisymm (Ideal.span_le.mpr fun z hz ↦ ?_) fun x hx ↦ ?_⟩
    · have hz' : z ∈ I.restrictScalars ℚ := hs ▸ Submodule.subset_span hz
      exact hz'
    · have hx' : x ∈ Submodule.span ℚ (s : Set A) := by rw [hs]; exact hx
      refine Submodule.span_induction (p := fun y _ ↦ y ∈ Ideal.span (s : Set A))
        (fun y hy ↦ Ideal.subset_span hy) (Ideal.zero_mem _)
        (fun _ _ _ _ h₁ h₂ ↦ Ideal.add_mem _ h₁ h₂) (fun q y _ hy ↦ ?_) hx'
      change q • y ∈ Ideal.span (s : Set A)
      rw [Algebra.smul_def]
      exact (Ideal.span (s : Set A)).mul_mem_left (algebraMap ℚ A q) hy
  obtain ⟨k, hk1, hk_eq⟩ : ∃ k : ℕ, 1 ≤ k ∧ 𝔪 ^ (k + 1) = 𝔪 ^ k := by
    by_contra hno
    have hno' : ∀ n : ℕ, 1 ≤ n → 𝔪 ^ (n + 1) ≠ 𝔪 ^ n := fun n hn h ↦ hno ⟨n, hn, h⟩
    have hlt_step : ∀ n : ℕ, 1 ≤ n →
        Module.finrank ℚ ((𝔪 ^ (n + 1)).restrictScalars ℚ) <
          Module.finrank ℚ ((𝔪 ^ n).restrictScalars ℚ) := fun n hn ↦
      Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ n)) fun heq ↦
          hno' n hn (Ideal.ext fun z ↦ SetLike.ext_iff.mp heq z))
    have hbound : ∀ m : ℕ,
        Module.finrank ℚ ((𝔪 ^ (m + 1)).restrictScalars ℚ) + m ≤ Module.finrank ℚ A := fun m ↦ by
      induction m with
      | zero => exact Nat.add_zero _ ▸ Submodule.finrank_le _
      | succ m ih => have := hlt_step (m + 1) (Nat.succ_pos m); omega
    have := hbound (Module.finrank ℚ A + 1); omega
  have hstab : ∀ d : ℕ, 𝔪 ^ (k + d) = 𝔪 ^ k := fun d ↦ by
    induction d with
    | zero => rfl
    | succ d ih => rw [← Nat.add_assoc, pow_succ, ih, ← pow_succ, hk_eq]
  have hpow_eq : 𝔪 ^ k ≤ (𝔪 ^ k) • (𝔪 ^ k) := by
    rw [smul_eq_mul, ← pow_two, ← pow_mul, show k * 2 = k + k by ring, hstab k]
  obtain ⟨r, hr_mem, hr_ann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (𝔪 ^ k) (𝔪 ^ k)
      (hfg_ideal (𝔪 ^ k)) hpow_eq
  have hk0 : k ≠ 0 := by omega
  have he_sub : 1 - r ∈ 𝔪 := by simpa using 𝔪.neg_mem (Ideal.pow_le_self hk0 hr_mem)
  have hψe : ψ r = 1 := by
    have h0 : ψ (1 - r) = 0 := he_sub
    rw [map_sub, map_one, sub_eq_zero] at h0; exact h0.symm
  have hann : ∀ x : A, ψ x = 0 → r * x = 0 := fun x hx0 ↦ by
    have hr_xk : r * x ^ k = 0 := hr_ann (x ^ k) (Ideal.pow_mem_pow hx0 k)
    rcases Nat.exists_eq_succ_of_ne_zero hk0 with ⟨k', rfl⟩
    exact eq_zero_of_pow_eq_zero
      (by rw [mul_pow, pow_succ r k', mul_assoc, hr_xk, mul_zero] : (r * x) ^ (k' + 1) = 0)
  refine ⟨r, ?_, hψe, hann⟩
  have h0 := hann (1 - r) he_sub
  rw [mul_sub, mul_one, sub_eq_zero] at h0
  exact h0.symm

/-- **Unconditional Idempotent Projector `e_f ∈ 𝕋'ℚ(M, 2)`**: for any `f : Newform N 2` (`N ∣ M`),
there exists an idempotent `e_f ∈ 𝕋'ℚ(M, 2)` fixing `f_M` and killing `ker ψ_f`. -/
theorem exists_oldspace_idempotent_rat {N M : ℕ} (ℓ : ℕ) [NeZero N] [NeZero M]
    (f : Newform N 2) (hNM : N ∣ M) :
    ∃ e_f : primeToLevelEllHeckeAlgebraRat M ℓ,
      e_f * e_f = e_f ∧
      e_f.1 (oldspaceEigenform f hNM) = oldspaceEigenform f hNM ∧
      ∀ x : primeToLevelEllHeckeAlgebraRat M ℓ,
        x.1 (oldspaceEigenform f hNM) = 0 → e_f * x = 0 := by
  let _ := finiteDimensional_primeToLevelEllHeckeAlgebraRat M ℓ
  obtain ⟨e_f, he_idem, he_one, he_ann⟩ :=
    exists_idempotent_of_algHom_complex (oldspaceEigenformChar ℓ f hNM)
  refine ⟨e_f, he_idem, ?_, fun x hx0 ↦ he_ann x ?_⟩
  · rw [oldspaceEigenformChar_spec ℓ f hNM e_f, he_one, one_smul]
  · apply smul_left_injective ℂ (oldspaceEigenform_ne_zero f hNM)
    dsimp only; rw [← oldspaceEigenformChar_spec ℓ f hNM x, hx0, zero_smul]

/-- **Strong Multiplicity One Prime-to-`M ℓ` Rigidity**: agreement on diamond operators mod `M` and
on `T_q` for `q ∤ M * ℓ` implies `N = M'` and equality of all Fourier coefficients. -/
theorem strongMultiplicityOne_coeff_eq_of_primeToLevelEll {N M M' ℓ : ℕ}
    [NeZero N] [NeZero M] [NeZero M'] (hℓ : ℓ.Prime)
    (f : Newform N 2) (g : Newform M' 2) (hNM : N ∣ M) (hM'M : M' ∣ M)
    (hχ : ∀ u : (ZMod M)ˣ,
      (f.χ (ZMod.unitsMap hNM u) : ℂ) = (g.χ (ZMod.unitsMap hM'M u) : ℂ))
    (hhecke : ∀ (q : ℕ) (hq : q.Prime) (hqN : q.Coprime N) (hqM' : q.Coprime M'),
      ¬ q ∣ M * ℓ → f.eigenvalue ⟨q, hq.pos⟩ hqN = g.eigenvalue ⟨q, hq.pos⟩ hqM') :
    N = M' ∧ ⇑f.toCuspForm = ⇑g.toCuspForm ∧
      ∀ n : ℕ, (qExpansion 1 f.toCuspForm).coeff n = (qExpansion 1 g.toCuspForm).coeff n := by
  have hχ_eq : f.χ.comp (ZMod.unitsMap hNM) = g.χ.comp (ZMod.unitsMap hM'M) :=
    MonoidHom.ext fun u ↦ Units.ext (hχ u)
  have hS : ∀ (p : ℕ) (hp : p.Prime) (hpM : Nat.Coprime p M), p ∉ ({ℓ} : Finset ℕ) →
      f.eigenvalue ⟨p, hp.pos⟩ (hpM.coprime_dvd_right hNM) =
        g.eigenvalue ⟨p, hp.pos⟩ (hpM.coprime_dvd_right hM'M) := fun p hp hpM hpℓ ↦
    hhecke p hp (hpM.coprime_dvd_right hNM) (hpM.coprime_dvd_right hM'M) fun hdvd ↦
      (hp.dvd_mul.mp hdvd).elim (hp.coprime_iff_not_dvd.mp hpM) fun hpℓ' ↦
        (by simpa using hpℓ : p ≠ ℓ) ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp hpℓ')
  obtain ⟨hlev, hcoe⟩ := Newform.level_eq_and_coe_eq_of_comp_unitsMap_eq f g hNM hM'M
    hχ_eq rfl (S := {ℓ}) hS
  refine ⟨hlev, hcoe, fun n ↦ ?_⟩
  subst hlev; rw [DFunLike.coe_injective hcoe]

private theorem exists_algEquiv_algebraicClosureRat_extending
    (L : IntermediateField ℚ (algebraicClosure ℚ ℂ))
    (ι : L →ₐ[ℚ] algebraicClosure ℚ ℂ) :
    ∃ σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ, ∀ x : L, σ x.1 = ι x := by
  let _ : IsAlgClosed (algebraicClosure ℚ ℂ) := IsAlgClosure.isAlgClosed ℚ
  have _ : Algebra.IsAlgebraic L (algebraicClosure ℚ ℂ) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) L
  obtain ⟨φ, hφ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := ℚ) (L := L) (M := algebraicClosure ℚ ℂ) (E := algebraicClosure ℚ ℂ) ι
  have hsurj : Function.Surjective φ := fun z ↦ by
    have hz_int : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
    let p := minpoly ℚ z
    let S : Finset (algebraicClosure ℚ ℂ) :=
      (p.map (algebraMap ℚ (algebraicClosure ℚ ℂ))).roots.toFinset
    have hmem_iff : ∀ w : algebraicClosure ℚ ℂ, w ∈ S ↔ Polynomial.aeval w p = 0 := fun w ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots ((minpoly.monic hz_int).map _).ne_zero,
        Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
    let φS : S → S := fun ⟨w, hw⟩ ↦ ⟨φ w, (hmem_iff _).mpr <| by
      rw [Polynomial.aeval_algHom_apply φ w p, (hmem_iff w).mp hw, map_zero]⟩
    obtain ⟨⟨w, _⟩, hw⟩ := Finite.surjective_of_injective
      (f := φS) (fun _ _ h ↦ Subtype.ext (φ.injective (congrArg Subtype.val h)))
      ⟨z, (hmem_iff z).mpr (minpoly.aeval ℚ z)⟩
    exact ⟨w, congrArg Subtype.val hw⟩
  exact ⟨AlgEquiv.ofBijective φ ⟨φ.injective, hsurj⟩,
    fun x ↦ congrFun (congrArg DFunLike.coe hφ) x⟩

private theorem levelRaiseChar_diamond {M M' d : ℕ} (ℓ : ℕ) [NeZero M] [NeZero M'] [NeZero d]
    (hdvd : d * M' ∣ M) (g : Newform M' 2) (u : (ZMod M)ˣ) :
    levelRaiseChar ℓ hdvd g ⟨diamondOpCusp 2 u, primeToLevelEllHeckeAlgebraInt_le_rat M ℓ
      (diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt M ℓ u)⟩ =
        (g.χ (ZMod.unitsMap ((Dvd.intro_left d rfl).trans hdvd) u) : ℂ) := by
  apply smul_left_injective ℂ (levelRaise_newform_ne_zero hdvd g)
  dsimp only; rw [← levelRaiseChar_spec]
  change (diamondOpCusp 2 u) _ = _
  rw [TauCeti.CuspForm.diamondOpCusp_levelRaise hdvd 2 u,
    diamondOpCusp_apply_of_mem_cuspFormCharSpace 2 g.χ _ g.mem_charSpace,
    ← TauCeti.CuspForm.levelRaiseₗ_apply, map_smul, TauCeti.CuspForm.levelRaiseₗ_apply]

private theorem levelRaiseChar_hecke {M M' d : ℕ} (ℓ : ℕ) [NeZero M] [NeZero M'] [NeZero d]
    (hdvd : d * M' ∣ M) (g : Newform M' 2) {q : ℕ} (hq : q.Prime) (hqMℓ : ¬ q ∣ M * ℓ) :
    let _ : NeZero q := ⟨hq.ne_zero⟩
    levelRaiseChar ℓ hdvd g ⟨heckeTCuspNat 2 q, primeToLevelEllHeckeAlgebraInt_le_rat M ℓ
      (heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt M ℓ hq hqMℓ)⟩ =
        (qExpansion 1 g.toCuspForm).coeff q := by
  let _ : NeZero q := ⟨hq.ne_zero⟩
  have hqM : Nat.Coprime q M :=
    hq.coprime_iff_not_dvd.mpr fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)
  apply smul_left_injective ℂ (levelRaise_newform_ne_zero hdvd g)
  dsimp only; rw [← levelRaiseChar_spec]
  change heckeTCuspNat 2 q _ = _
  rw [g.heckeTCuspNat_levelRaise_eq_eigenvalue_smul hdvd hq hqM,
    ← g.qExpansion_coeff_eq_eigenvalue ⟨q, hq.pos⟩
      (hqM.coprime_dvd_right (dvd_of_mul_left_dvd hdvd)), PNat.mk_coe]

private theorem heckeEll_cutout_of_forall_levelRaiseChar_ne_zero {M ℓ : ℕ} [NeZero M]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) (e_f A_ℓ : primeToLevelEllHeckeAlgebraRat M ℓ)
    (heig_eq : ∀ (M' d : ℕ) [NeZero M'] [NeZero d] (hdvd : d * M' ∣ M) (g : Newform M' 2),
      levelRaiseChar ℓ hdvd g e_f ≠ 0 →
      g.eigenvalue ⟨ℓ, hℓ.pos⟩
        ((hℓ.coprime_iff_not_dvd.mpr hℓM).coprime_dvd_right (dvd_of_mul_left_dvd hdvd)) =
      levelRaiseChar ℓ hdvd g A_ℓ) :
    let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
    e_f.1 * heckeTCuspNat 2 ℓ = e_f.1 * A_ℓ.1 := by
  let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  refine end_eq_of_forall_levelRaise fun M' d _ _ hdvd g ↦ ?_
  set v := TauCeti.CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd) g.toCuspForm
  have hℓM_cop : Nat.Coprime ℓ M := hℓ.coprime_iff_not_dvd.mpr hℓM
  have hTℓ : heckeTCuspNat 2 ℓ v =
      g.eigenvalue ⟨ℓ, hℓ.pos⟩ (hℓM_cop.coprime_dvd_right (dvd_of_mul_left_dvd hdvd)) • v :=
    g.heckeTCuspNat_levelRaise_eq_eigenvalue_smul hdvd hℓ hℓM_cop
  have hAℓ : A_ℓ.1 v = levelRaiseChar ℓ hdvd g A_ℓ • v := levelRaiseChar_spec ℓ hdvd g A_ℓ
  have hce : e_f.1 v = levelRaiseChar ℓ hdvd g e_f • v := levelRaiseChar_spec ℓ hdvd g e_f
  rcases eq_or_ne (levelRaiseChar ℓ hdvd g e_f) 0 with hce0 | hce_ne
  · rw [mul_apply_eq_comp, hTℓ, map_smul, hce, hce0, zero_smul, smul_zero,
      mul_apply_eq_comp, hAℓ, map_smul, hce, hce0, zero_smul, smul_zero]
  · rw [mul_apply_eq_comp, hTℓ, heig_eq M' d hdvd g hce_ne, mul_apply_eq_comp, hAℓ]

/-- **Strong Multiplicity One Cutout (`e_f * T_ℓ = e_f * A_ℓ`) for Rational-Eigensystem Newforms**:
unconditional cutout when `f` has rational prime-to-`M` Fourier coefficients and nebentypus. -/
theorem exists_idempotent_and_heckeEll_cutout_of_rat_coeffs {N M ℓ : ℕ}
    [NeZero N] [NeZero M] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (f : Newform N 2) (hNM : N ∣ M)
    (hcoeff_rat : ∀ q : ℕ, q.Prime → ¬ q ∣ M →
      ∃ c : ℚ, (qExpansion 1 f.toCuspForm).coeff q = (c : ℂ))
    (hχ_rat : ∀ u : (ZMod N)ˣ, ∃ c : ℚ, (f.χ u : ℂ) = (c : ℂ)) :
    let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
    ∃ e_f A_ℓ : primeToLevelEllHeckeAlgebraRat M ℓ,
      e_f * e_f = e_f ∧
      e_f.1 (oldspaceEigenform f hNM) = oldspaceEigenform f hNM ∧
      (∀ x : primeToLevelEllHeckeAlgebraRat M ℓ,
        x.1 (oldspaceEigenform f hNM) = 0 → e_f * x = 0) ∧
      e_f.1 * heckeTCuspNat 2 ℓ = e_f.1 * A_ℓ.1 := by
  let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨e_f, he_idem, he_fix, he_ann⟩ := exists_oldspace_idempotent_rat ℓ f hNM
  obtain ⟨cℓ, hcℓ⟩ := hcoeff_rat ℓ hℓ hℓM
  let A_ℓ : primeToLevelEllHeckeAlgebraRat M ℓ := algebraMap ℚ _ cℓ
  refine ⟨e_f, A_ℓ, he_idem, he_fix, he_ann,
    heckeEll_cutout_of_forall_levelRaiseChar_ne_zero hℓ hℓM e_f A_ℓ fun M' d _ _ hdvd g hce_ne ↦ ?_⟩
  have hM'M : M' ∣ M := dvd_of_mul_left_dvd hdvd
  have hker : ∀ x : primeToLevelEllHeckeAlgebraRat M ℓ,
      oldspaceEigenformChar ℓ f hNM x = 0 → levelRaiseChar ℓ hdvd g x = 0 := fun x hx0 ↦
    (mul_eq_zero.mp (by
      rw [← map_mul, he_ann x (by rw [oldspaceEigenformChar_spec, hx0, zero_smul]), map_zero] :
        levelRaiseChar ℓ hdvd g e_f * _ = 0)).resolve_left hce_ne
  have hd1 : 1 * N ∣ M := by simpa only [one_mul] using hNM
  have hχ_eq : ∀ u : (ZMod M)ˣ,
      (f.χ (ZMod.unitsMap hNM u) : ℂ) = (g.χ (ZMod.unitsMap hM'M u) : ℂ) := fun u ↦ by
    obtain ⟨cu, hcu⟩ := hχ_rat (ZMod.unitsMap hNM u)
    let Du : primeToLevelEllHeckeAlgebraRat M ℓ :=
      ⟨diamondOpCusp 2 u, primeToLevelEllHeckeAlgebraInt_le_rat M ℓ
        (diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt M ℓ u)⟩ - algebraMap ℚ _ cu
    have hg0 := hker Du (by
      simp [Du, oldspaceEigenformChar, levelRaiseChar_diamond ℓ hd1 f u, hcu])
    simp only [Du, map_sub, levelRaiseChar_diamond ℓ hdvd g u] at hg0
    rw [AlgHom.commutes] at hg0
    have hcu_eq : (g.χ (ZMod.unitsMap hM'M u) : ℂ) = (cu : ℂ) := by
      simpa using sub_eq_zero.mp hg0
    exact hcu.trans hcu_eq.symm
  have hhecke_eq : ∀ (q : ℕ) (hq : q.Prime) (hqN : q.Coprime N) (hqM' : q.Coprime M'),
      ¬ q ∣ M * ℓ → f.eigenvalue ⟨q, hq.pos⟩ hqN = g.eigenvalue ⟨q, hq.pos⟩ hqM' :=
    fun q hq hqN hqM' hqMℓ ↦ by
      obtain ⟨cq, hcq⟩ := hcoeff_rat q hq (fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ))
      let _ : NeZero q := ⟨hq.ne_zero⟩
      let Tq : primeToLevelEllHeckeAlgebraRat M ℓ :=
        ⟨heckeTCuspNat 2 q, primeToLevelEllHeckeAlgebraInt_le_rat M ℓ
          (heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt M ℓ hq hqMℓ)⟩ - algebraMap ℚ _ cq
      have hg0 := hker Tq (by
        simp [Tq, oldspaceEigenformChar, levelRaiseChar_hecke ℓ hd1 f hq hqMℓ, hcq])
      simp only [Tq, map_sub, levelRaiseChar_hecke ℓ hdvd g hq hqMℓ] at hg0
      rw [AlgHom.commutes] at hg0
      have hcq_eq : (qExpansion 1 g.toCuspForm).coeff q = (cq : ℂ) := by
        simpa using sub_eq_zero.mp hg0
      rw [← f.qExpansion_coeff_eq_eigenvalue ⟨q, hq.pos⟩ hqN,
        ← g.qExpansion_coeff_eq_eigenvalue ⟨q, hq.pos⟩ hqM', PNat.mk_coe, hcq, hcq_eq]
  obtain ⟨_, _, hcoeffs⟩ :=
    strongMultiplicityOne_coeff_eq_of_primeToLevelEll hℓ f g hNM hM'M hχ_eq hhecke_eq
  rw [← g.qExpansion_coeff_eq_eigenvalue ⟨ℓ, hℓ.pos⟩ _, PNat.mk_coe, ← hcoeffs ℓ, hcℓ]
  simp [A_ℓ]

private theorem exists_mem_intermediateField_of_galoisFixed
    (K' : IntermediateField ℚ (algebraicClosure ℚ ℂ)) (α : algebraicClosure ℚ ℂ)
    (hfix : ∀ σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ,
      (∀ z ∈ K', σ z = z) → σ α = α) : α ∈ K' := by
  let _ : IsAlgClosed (algebraicClosure ℚ ℂ) := IsAlgClosure.isAlgClosed ℚ
  have hα_int : IsIntegral K' α := (Algebra.IsIntegral.isIntegral (R := ℚ) α).tower_top
  by_contra hnot
  have hdeg : 2 ≤ (minpoly K' α).natDegree := by
    have hpos := minpoly.natDegree_pos hα_int
    by_contra hlt
    have hc := (minpoly.monic hα_int).eq_X_add_C (by omega)
    have haeval := minpoly.aeval K' α
    rw [hc, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haeval
    exact hnot ((eq_neg_of_add_eq_zero_left haeval) ▸ K'.neg_mem ((minpoly K' α).coeff 0).2)
  have hsep : ((minpoly K' α).map (algebraMap K' (algebraicClosure ℚ ℂ))).Separable :=
    Polynomial.Separable.map (Algebra.IsSeparable.isSeparable K' α)
  have hcard : ((minpoly K' α).map (algebraMap K' (algebraicClosure ℚ ℂ))).roots.toFinset.card =
      (minpoly K' α).natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      ← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _),
      Polynomial.natDegree_map]
  obtain ⟨β, hβ_mem, hβα⟩ :
      ∃ β ∈ ((minpoly K' α).map (algebraMap K' (algebraicClosure ℚ ℂ))).roots.toFinset,
        β ≠ α := by
    by_contra hall
    have hall' : ∀ β ∈ ((minpoly K' α).map (algebraMap K' (algebraicClosure ℚ ℂ))).roots.toFinset,
        β = α := fun β hβ ↦ by by_contra hne; exact hall ⟨β, hβ, hne⟩
    have hle1 : ((minpoly K' α).map (algebraMap K' (algebraicClosure ℚ ℂ))).roots.toFinset.card ≤
        1 := by
      calc _ ≤ ({α} : Finset _).card := Finset.card_le_card fun z hz ↦
              Finset.mem_singleton.mpr (hall' z hz)
        _ = 1 := Finset.card_singleton α
    omega
  rw [Multiset.mem_toFinset, Polynomial.mem_roots ((minpoly.monic hα_int).map _).ne_zero,
    Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hβ_mem
  have _ : Fact (Irreducible (minpoly K' α)) := ⟨minpoly.irreducible hα_int⟩
  let ι_α : AdjoinRoot (minpoly K' α) →ₐ[K'] algebraicClosure ℚ ℂ :=
    AdjoinRoot.liftAlgHom (minpoly K' α) (Algebra.ofId K' _) α (minpoly.aeval K' α)
  let ι_β : AdjoinRoot (minpoly K' α) →ₐ[K'] algebraicClosure ℚ ℂ :=
    AdjoinRoot.liftAlgHom (minpoly K' α) (Algebra.ofId K' _) β hβ_mem
  let e_sub : ι_α.fieldRange →ₐ[K'] algebraicClosure ℚ ℂ :=
    ι_β.comp (AlgEquiv.ofInjectiveField ι_α).symm.toAlgHom
  let L_α : IntermediateField ℚ (algebraicClosure ℚ ℂ) := ι_α.fieldRange.restrictScalars ℚ
  let e_sub_rat : L_α →ₐ[ℚ] algebraicClosure ℚ ℂ :=
    { e_sub.toRingHom with commutes' := fun q ↦ e_sub.commutes (algebraMap ℚ K' q) }
  obtain ⟨σ, hσ⟩ := exists_algEquiv_algebraicClosureRat_extending L_α e_sub_rat
  have hσK' : ∀ z ∈ K', σ z = z := fun z hz ↦ by
    have hz_mem : z ∈ L_α := ⟨algebraMap K' _ ⟨z, hz⟩, ι_α.commutes ⟨z, hz⟩⟩
    rw [hσ ⟨z, hz_mem⟩]
    change ι_β ((AlgEquiv.ofInjectiveField ι_α).symm ⟨z, hz_mem⟩) = z
    have hsymm : (AlgEquiv.ofInjectiveField ι_α).symm ⟨z, hz_mem⟩ = algebraMap K' _ ⟨z, hz⟩ :=
      (AlgEquiv.ofInjectiveField ι_α).injective
        ((AlgEquiv.apply_symm_apply _ _).trans (Subtype.ext (ι_α.commutes ⟨z, hz⟩).symm))
    rw [hsymm, ι_β.commutes]; rfl
  have hσ_α : σ α = β := by
    have hι_α_root : ι_α (AdjoinRoot.root (minpoly K' α)) = α :=
      AdjoinRoot.liftAlgHom_root (minpoly K' α) (Algebra.ofId K' _) α (minpoly.aeval K' α)
    have hα_mem_L : α ∈ L_α := ⟨AdjoinRoot.root (minpoly K' α), hι_α_root⟩
    rw [hσ ⟨α, hα_mem_L⟩]
    change ι_β ((AlgEquiv.ofInjectiveField ι_α).symm ⟨α, hα_mem_L⟩) = β
    have hsymm : (AlgEquiv.ofInjectiveField ι_α).symm ⟨α, hα_mem_L⟩ =
        AdjoinRoot.root (minpoly K' α) :=
      (AlgEquiv.ofInjectiveField ι_α).injective
        ((AlgEquiv.apply_symm_apply _ _).trans (Subtype.ext hι_α_root.symm))
    rw [hsymm]
    exact AdjoinRoot.liftAlgHom_root (minpoly K' α) (Algebra.ofId K' _) β hβ_mem
  exact hβα (hσ_α.symm.trans (hfix σ hσK'))

/-- **Strong Multiplicity One Cutout (`e_f * T_ℓ = e_f * A_ℓ`) for General Weight-`2` Newforms**
under `Aut(ℚ̄/ℚ)`-conjugate closure of newforms of level `N` (Shimura's Theorem 3.52). -/
theorem exists_idempotent_and_heckeEll_cutout_rat {N M ℓ : ℕ}
    [NeZero N] [NeZero M] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (f : Newform N 2) (hNM : N ∣ M)
    (hGal : ∀ σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ,
      ∃ f' : Newform N 2,
        (∀ u : (ZMod N)ˣ,
          (f'.χ u : ℂ) = (σ ⟨(f.χ u : ℂ),
            mem_algebraicClosure_iff'.mpr (f.χ.isIntegral_coe_apply u).tower_top⟩ : ℂ)) ∧
        ∀ n : ℕ, (qExpansion 1 f'.toCuspForm).coeff n =
          (σ ⟨(qExpansion 1 f.toCuspForm).coeff n,
            mem_algebraicClosure_iff'.mpr
              (f.isIntegral_qExpansion_coeff le_rfl n).tower_top⟩ : ℂ)) :
    let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
    ∃ e_f A_ℓ : primeToLevelEllHeckeAlgebraRat M ℓ,
      e_f * e_f = e_f ∧
      e_f.1 (oldspaceEigenform f hNM) = oldspaceEigenform f hNM ∧
      (∀ x : primeToLevelEllHeckeAlgebraRat M ℓ,
        x.1 (oldspaceEigenform f hNM) = 0 → e_f * x = 0) ∧
      e_f.1 * heckeTCuspNat 2 ℓ = e_f.1 * A_ℓ.1 := by
  let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  let _ := finiteDimensional_primeToLevelEllHeckeAlgebraRat M ℓ
  obtain ⟨e_f, he_idem, he_fix, he_ann⟩ := exists_oldspace_idempotent_rat ℓ f hNM
  let ψ := oldspaceEigenformChar ℓ f hNM
  have hψ_alg : ∀ T : primeToLevelEllHeckeAlgebraRat M ℓ, ψ T ∈ algebraicClosure ℚ ℂ := fun T ↦ by
    have _ : FiniteDimensional ℚ ψ.range := LinearMap.finiteDimensional_range ψ.toLinearMap
    exact ((Algebra.IsIntegral.isIntegral (⟨ψ T, ⟨T, rfl⟩⟩ : ψ.range)).map ψ.range.val)
  let ψQbar : primeToLevelEllHeckeAlgebraRat M ℓ →ₐ[ℚ] algebraicClosure ℚ ℂ :=
    { toFun := fun T ↦ ⟨ψ T, hψ_alg T⟩, map_one' := Subtype.ext ψ.map_one,
      map_mul' := fun x y ↦ Subtype.ext (ψ.map_mul x y), map_zero' := Subtype.ext ψ.map_zero,
      map_add' := fun x y ↦ Subtype.ext (ψ.map_add x y),
      commutes' := fun q ↦ Subtype.ext (ψ.commutes q) }
  have hfield_K : IsField ψQbar.range := by
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx0 ↦ ?_⟩
    have _ : FiniteDimensional ℚ ψQbar.range := LinearMap.finiteDimensional_range ψQbar.toLinearMap
    let mulL : ψQbar.range →ₗ[ℚ] ψQbar.range :=
      { toFun := fun y ↦ x * y, map_add' := mul_add x,
        map_smul' := fun q y ↦ by rw [RingHom.id_apply, mul_smul_comm] }
    exact (LinearMap.surjective_of_injective (f := mulL) fun _ _ h ↦ mul_left_cancel₀ hx0 h) 1
  let K' : IntermediateField ℚ (algebraicClosure ℚ ℂ) :=
    { ψQbar.range with
      inv_mem' := fun z hz ↦ by
        rcases eq_or_ne z 0 with rfl | hz0
        · rw [inv_zero]; exact ψQbar.range.zero_mem
        · obtain ⟨u, hu⟩ := hfield_K.mul_inv_cancel (a := ⟨z, hz⟩)
            (fun h ↦ hz0 (congrArg Subtype.val h))
          exact (inv_eq_of_mul_eq_one_right (congrArg Subtype.val hu)) ▸ u.2 }
  let α : algebraicClosure ℚ ℂ :=
    ⟨(qExpansion 1 f.toCuspForm).coeff ℓ, (f.isIntegral_qExpansion_coeff le_rfl ℓ).tower_top⟩
  have hd1 : 1 * N ∣ M := by simpa only [one_mul] using hNM
  have hα_mem : α ∈ K' := exists_mem_intermediateField_of_galoisFixed K' α fun σ hσK' ↦ by
    obtain ⟨f', hf'χ, hf'c⟩ := hGal σ
    have hχ_eq : ∀ u : (ZMod M)ˣ,
        (f.χ (ZMod.unitsMap hNM u) : ℂ) = (f'.χ (ZMod.unitsMap hNM u) : ℂ) := fun u ↦ by
      let Du : primeToLevelEllHeckeAlgebraRat M ℓ :=
        ⟨diamondOpCusp 2 u, primeToLevelEllHeckeAlgebraInt_le_rat M ℓ
          (diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt M ℓ u)⟩
      have hDu : ψ Du = (f.χ (ZMod.unitsMap hNM u) : ℂ) := levelRaiseChar_diamond ℓ hd1 f u
      rw [hf'χ _, hσK' _ ⟨Du, Subtype.ext hDu⟩]
    have hhecke_eq : ∀ (q : ℕ) (hq : q.Prime) (hqN : q.Coprime N) (hqN' : q.Coprime N),
        ¬ q ∣ M * ℓ → f.eigenvalue ⟨q, hq.pos⟩ hqN = f'.eigenvalue ⟨q, hq.pos⟩ hqN' :=
      fun q hq hqN hqN' hqMℓ ↦ by
        let _ : NeZero q := ⟨hq.ne_zero⟩
        let Tq : primeToLevelEllHeckeAlgebraRat M ℓ :=
          ⟨heckeTCuspNat 2 q, primeToLevelEllHeckeAlgebraInt_le_rat M ℓ
            (heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt M ℓ hq hqMℓ)⟩
        have hTq : ψ Tq = (qExpansion 1 f.toCuspForm).coeff q :=
          levelRaiseChar_hecke ℓ hd1 f hq hqMℓ
        rw [← f.qExpansion_coeff_eq_eigenvalue ⟨q, hq.pos⟩ hqN,
          ← f'.qExpansion_coeff_eq_eigenvalue ⟨q, hq.pos⟩ hqN', PNat.mk_coe, hf'c q,
          hσK' _ ⟨Tq, Subtype.ext hTq⟩]
    obtain ⟨_, _, hcoeffs⟩ :=
      strongMultiplicityOne_coeff_eq_of_primeToLevelEll hℓ f f' hNM hNM hχ_eq hhecke_eq
    exact Subtype.ext ((hf'c ℓ).symm.trans (hcoeffs ℓ).symm)
  obtain ⟨A_ℓ, hA_ℓ_qbar⟩ : ∃ A_ℓ : primeToLevelEllHeckeAlgebraRat M ℓ, ψQbar A_ℓ = α := hα_mem
  refine ⟨e_f, A_ℓ, he_idem, he_fix, he_ann,
    heckeEll_cutout_of_forall_levelRaiseChar_ne_zero hℓ hℓM e_f A_ℓ fun M' d _ _ hdvd g hce_ne ↦ ?_⟩
  have hM'M : M' ∣ M := dvd_of_mul_left_dvd hdvd
  let ψg := levelRaiseChar ℓ hdvd g
  have hker : ∀ x : primeToLevelEllHeckeAlgebraRat M ℓ, ψ x = 0 → ψg x = 0 := fun x hx0 ↦
    (mul_eq_zero.mp (by
      rw [← map_mul, he_ann x (by rw [oldspaceEigenformChar_spec, hx0, zero_smul]), map_zero] :
        ψg e_f * _ = 0)).resolve_left hce_ne
  have hψg_alg : ∀ T : primeToLevelEllHeckeAlgebraRat M ℓ, ψg T ∈ algebraicClosure ℚ ℂ := fun T ↦ by
    have _ : FiniteDimensional ℚ ψg.range := LinearMap.finiteDimensional_range ψg.toLinearMap
    exact ((Algebra.IsIntegral.isIntegral (⟨ψg T, ⟨T, rfl⟩⟩ : ψg.range)).map ψg.range.val)
  have hchoose_ψ : ∀ z : K', ψ z.2.choose = (z.1 : ℂ) :=
    fun z ↦ congrArg Subtype.val z.2.choose_spec
  let σ_K' : K' →ₐ[ℚ] algebraicClosure ℚ ℂ :=
    { toFun := fun z ↦ ⟨ψg z.2.choose, hψg_alg z.2.choose⟩
      map_one' := Subtype.ext <| sub_eq_zero.mp <| by
        simpa [map_sub] using hker ((1 : K').2.choose - 1)
          (by rw [map_sub, map_one, hchoose_ψ]; exact sub_self 1)
      map_mul' := fun x y ↦ Subtype.ext <| sub_eq_zero.mp <| by
        simpa [map_sub, map_mul] using hker ((x * y).2.choose - x.2.choose * y.2.choose)
          (by rw [map_sub, map_mul, hchoose_ψ, hchoose_ψ, hchoose_ψ]; exact sub_self _)
      map_zero' := Subtype.ext <| hker (0 : K').2.choose (hchoose_ψ 0)
      map_add' := fun x y ↦ Subtype.ext <| sub_eq_zero.mp <| by
        simpa [map_sub, map_add] using hker ((x + y).2.choose - (x.2.choose + y.2.choose))
          (by rw [map_sub, map_add, hchoose_ψ, hchoose_ψ, hchoose_ψ]; exact sub_self _)
      commutes' := fun q ↦ Subtype.ext <| sub_eq_zero.mp <| by
        simpa [map_sub] using hker ((algebraMap ℚ K' q).2.choose - algebraMap ℚ _ q)
          (by rw [map_sub, AlgHom.commutes, hchoose_ψ]; exact sub_self _) }
  obtain ⟨τ, hτ⟩ := exists_algEquiv_algebraicClosureRat_extending K' σ_K'
  have hτ_on_ψ : ∀ T : primeToLevelEllHeckeAlgebraRat M ℓ, (τ (ψQbar T) : ℂ) = ψg T := fun T ↦ by
    have h1 := congrArg (Subtype.val : algebraicClosure ℚ ℂ → ℂ) (hτ ⟨ψQbar T, ⟨T, rfl⟩⟩)
    have hsub := hker ((⟨ψQbar T, ⟨T, rfl⟩⟩ : K').2.choose - T)
      (by rw [map_sub, hchoose_ψ]; exact sub_self _)
    rw [map_sub] at hsub
    exact h1.trans (sub_eq_zero.mp hsub)
  obtain ⟨f_τ, hfτ_χ, hfτ_c⟩ := hGal τ
  have hχ_eq : ∀ u : (ZMod M)ˣ,
      (f_τ.χ (ZMod.unitsMap hNM u) : ℂ) = (g.χ (ZMod.unitsMap hM'M u) : ℂ) := fun u ↦ by
    let Du : primeToLevelEllHeckeAlgebraRat M ℓ :=
      ⟨diamondOpCusp 2 u, primeToLevelEllHeckeAlgebraInt_le_rat M ℓ
        (diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt M ℓ u)⟩
    have hDu_f : ψ Du = (f.χ (ZMod.unitsMap hNM u) : ℂ) := levelRaiseChar_diamond ℓ hd1 f u
    have hDu_qbar : (⟨(f.χ (ZMod.unitsMap hNM u) : ℂ),
        (f.χ.isIntegral_coe_apply _).tower_top⟩ : algebraicClosure ℚ ℂ) = ψQbar Du :=
      Subtype.ext hDu_f.symm
    rw [hfτ_χ _, hDu_qbar, hτ_on_ψ Du, levelRaiseChar_diamond ℓ hdvd g u]
  have hhecke_eq : ∀ (q : ℕ) (hq : q.Prime) (hqN : q.Coprime N) (hqM' : q.Coprime M'),
      ¬ q ∣ M * ℓ → f_τ.eigenvalue ⟨q, hq.pos⟩ hqN = g.eigenvalue ⟨q, hq.pos⟩ hqM' :=
    fun q hq hqN hqM' hqMℓ ↦ by
      let _ : NeZero q := ⟨hq.ne_zero⟩
      let Tq : primeToLevelEllHeckeAlgebraRat M ℓ :=
        ⟨heckeTCuspNat 2 q, primeToLevelEllHeckeAlgebraInt_le_rat M ℓ
          (heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt M ℓ hq hqMℓ)⟩
      have hTq_f : ψ Tq = (qExpansion 1 f.toCuspForm).coeff q :=
        levelRaiseChar_hecke ℓ hd1 f hq hqMℓ
      have hTq_qbar : (⟨(qExpansion 1 f.toCuspForm).coeff q,
          (f.isIntegral_qExpansion_coeff le_rfl q).tower_top⟩ : algebraicClosure ℚ ℂ) = ψQbar Tq :=
        Subtype.ext hTq_f.symm
      rw [← f_τ.qExpansion_coeff_eq_eigenvalue ⟨q, hq.pos⟩ hqN,
        ← g.qExpansion_coeff_eq_eigenvalue ⟨q, hq.pos⟩ hqM', PNat.mk_coe, hfτ_c q,
        hTq_qbar, hτ_on_ψ Tq, levelRaiseChar_hecke ℓ hdvd g hq hqMℓ]
  obtain ⟨_, _, hcoeffs⟩ :=
    strongMultiplicityOne_coeff_eq_of_primeToLevelEll hℓ f_τ g hNM hM'M hχ_eq hhecke_eq
  have hα_qbar : (⟨(qExpansion 1 f.toCuspForm).coeff ℓ,
      (f.isIntegral_qExpansion_coeff le_rfl ℓ).tower_top⟩ : algebraicClosure ℚ ℂ) = ψQbar A_ℓ :=
    hA_ℓ_qbar.symm
  rw [← g.qExpansion_coeff_eq_eigenvalue ⟨ℓ, hℓ.pos⟩ _, PNat.mk_coe, ← hcoeffs ℓ, hfτ_c ℓ,
    hα_qbar, hτ_on_ψ A_ℓ]

/-! ### 2. Degenerate Discriminant, Modular Curve `Y₁(M)_{𝔽_ℓ}`, and Integral Frobenius Power -/

/-- Canonical diamond operator `⟨ℓ⟩_M ∈ 𝕋'ℤ(M, 2)` for `Nat.Coprime ℓ M`. -/
noncomputable def diamondEllInt (M ℓ : ℕ) [NeZero M] (hℓM : Nat.Coprime ℓ M) :
    primeToLevelEllHeckeAlgebraInt M ℓ :=
  ⟨diamondOpCusp 2 (ZMod.unitOfCoprime ℓ hℓM),
    diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt M ℓ (ZMod.unitOfCoprime ℓ hℓM)⟩

/-- Canonical diamond operator `⟨ℓ⟩_M ∈ 𝕋'ℚ(M, 2)` for `Nat.Coprime ℓ M`. -/
noncomputable def diamondEllRat (M ℓ : ℕ) [NeZero M] (hℓM : Nat.Coprime ℓ M) :
    primeToLevelEllHeckeAlgebraRat M ℓ :=
  ⟨diamondOpCusp 2 (ZMod.unitOfCoprime ℓ hℓM),
    primeToLevelEllHeckeAlgebraInt_le_rat M ℓ (diamondEllInt M ℓ hℓM).2⟩

/-- **Degenerate Discriminant Vanishing (`e_f * (A_ℓ² - 4 ⟨ℓ⟩ ℓ) = 0`)**: if `a_ℓ(f)² = 4 χ_f(ℓ) ℓ`,
then `e_f * (A_ℓ ^ 2 - 4 * ⟨ℓ⟩_M * ℓ) = 0` in `𝕋'ℚ(M, 2)`. -/
theorem idempotent_mul_discriminant_eq_zero {N M ℓ : ℕ} [NeZero N] [NeZero M]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) (f : Newform N 2) (hNM : N ∣ M)
    (e_f A_ℓ : primeToLevelEllHeckeAlgebraRat M ℓ)
    (he_fix : e_f.1 (oldspaceEigenform f hNM) = oldspaceEigenform f hNM)
    (he_ann : ∀ x : primeToLevelEllHeckeAlgebraRat M ℓ,
      x.1 (oldspaceEigenform f hNM) = 0 → e_f * x = 0)
    (hcut : e_f.1 * @heckeTCuspNat M _ 2 ℓ ⟨hℓ.ne_zero⟩ = e_f.1 * A_ℓ.1)
    (hdeg : (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 =
      4 * (f.χ (ZMod.unitOfCoprime ℓ
        ((hℓ.coprime_iff_not_dvd.mpr hℓM).coprime_dvd_right hNM)) : ℂ) * (ℓ : ℂ)) :
    e_f * (A_ℓ ^ 2 - 4 * diamondEllRat M ℓ (hℓ.coprime_iff_not_dvd.mpr hℓM) *
      (ℓ : primeToLevelEllHeckeAlgebraRat M ℓ)) = 0 := by
  let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hℓM_cop : Nat.Coprime ℓ M := hℓ.coprime_iff_not_dvd.mpr hℓM
  have hd1 : 1 * N ∣ M := by simpa only [one_mul] using hNM
  let ψ := oldspaceEigenformChar ℓ f hNM
  have hψA : ψ A_ℓ = (qExpansion 1 f.toCuspForm).coeff ℓ := by
    apply smul_left_injective ℂ (oldspaceEigenform_ne_zero f hNM)
    dsimp only
    have h1 : (e_f.1 * (heckeTCuspNat (N := M) 2 ℓ)) (oldspaceEigenform f hNM) =
        (qExpansion 1 f.toCuspForm).coeff ℓ • oldspaceEigenform f hNM := by
      rw [mul_apply_eq_comp, oldspaceEigenform,
        f.heckeTCuspNat_levelRaise_eq_eigenvalue_smul hd1 hℓ hℓM_cop,
        ← f.qExpansion_coeff_eq_eigenvalue ⟨ℓ, hℓ.pos⟩ (hℓM_cop.coprime_dvd_right hNM),
        PNat.mk_coe, map_smul, ← oldspaceEigenform, he_fix]
    have h2 : (e_f.1 * A_ℓ.1) (oldspaceEigenform f hNM) = ψ A_ℓ • oldspaceEigenform f hNM := by
      rw [mul_apply_eq_comp, oldspaceEigenformChar_spec ℓ f hNM A_ℓ, map_smul, he_fix]
    exact (h2.symm.trans (congrFun (congrArg DFunLike.coe hcut.symm) _)).trans h1
  have hψD : ψ (diamondEllRat M ℓ hℓM_cop) =
      (f.χ (ZMod.unitOfCoprime ℓ (hℓM_cop.coprime_dvd_right hNM)) : ℂ) :=
    (levelRaiseChar_diamond ℓ hd1 f (ZMod.unitOfCoprime ℓ hℓM_cop)).trans (by congr 2; ext; simp)
  let disc : primeToLevelEllHeckeAlgebraRat M ℓ :=
    A_ℓ ^ 2 - 4 * diamondEllRat M ℓ hℓM_cop * (ℓ : primeToLevelEllHeckeAlgebraRat M ℓ)
  have hψ_disc : ψ disc = 0 := by
    simp only [disc, map_sub, map_pow, map_mul, map_ofNat, map_natCast, hψA, hψD]
    exact sub_eq_zero.mpr hdeg
  exact he_ann disc (by rw [oldspaceEigenformChar_spec ℓ f hNM disc, hψ_disc, zero_smul])

/-- Reduced affine modular curve base `(EllObj.yOne (Spec (.of (ZMod ℓ))) M).base` over `𝔽_ℓ`. -/
noncomputable def ModCurveBase (M ℓ : ℕ) [NeZero M] : Scheme :=
  (TauCeti.AlgebraicGeometry.EllObj.yOne (Spec (.of (ZMod ℓ))) M).base

/-- Global coordinate ring `Γ((EllObj.yOne (Spec (.of (ZMod ℓ))) M).base, ⊤)` over `𝔽_ℓ`. -/
noncomputable abbrev ModCurveCoordRing (M ℓ : ℕ) [NeZero M] : Type _ :=
  Γ((TauCeti.AlgebraicGeometry.EllObj.yOne (Spec (.of (ZMod ℓ))) M).base, ⊤)

/-- Canonical `ZMod ℓ`-algebra structure on `ModCurveCoordRing M ℓ` induced by `structureMap`. -/
@[instance_reducible]
noncomputable instance instAlgebraZModModCurveCoordRing (M ℓ : ℕ) [NeZero M] :
    Algebra (ZMod ℓ) (ModCurveCoordRing M ℓ) :=
  ((Scheme.ΓSpecIso (.of (ZMod ℓ))).inv ≫
    (TauCeti.AlgebraicGeometry.EllObj.yOne
      (Spec (.of (ZMod ℓ))) M).structureMap.appTop).hom.toAlgebra

/-- Modular function field `F̃_M := FractionRing Γ((EllObj.yOne (Spec (.of (ZMod ℓ))) M).base, ⊤)`
over `𝔽_ℓ = ZMod ℓ`. -/
noncomputable abbrev ModCurveFunctionField (M ℓ : ℕ) [NeZero M] : Type _ :=
  FractionRing Γ((TauCeti.AlgebraicGeometry.EllObj.yOne (Spec (.of (ZMod ℓ))) M).base, ⊤)

/-- For `4 ≤ M` and `¬ ℓ ∣ M` (`ℓ` prime), `(EllObj.yOne (Spec (.of (ZMod ℓ))) M)` is affine and
smooth over `Spec (ZMod ℓ)`. -/
theorem isAffine_and_smooth_modCurveBase (M ℓ : ℕ) [NeZero M] [Fact ℓ.Prime]
    (h4 : 4 ≤ M) (hℓM : ¬ ℓ ∣ M) :
    IsAffine (ModCurveBase M ℓ) ∧
      Smooth (TauCeti.AlgebraicGeometry.EllObj.yOne (Spec (.of (ZMod ℓ))) M).structureMap := by
  have hinv := Spec.natCast_residueField_ne_zero (K := ZMod ℓ) (N := M)
    ((ZMod.natCast_eq_zero_iff M ℓ).not.mpr hℓM)
  exact ⟨TauCeti.AlgebraicGeometry.EllObj.isAffine_yOne_base _ M hinv,
    TauCeti.AlgebraicGeometry.EllObj.smooth_yOne_structureMap _ M hinv h4⟩

/-- Canonical `ℚ`-algebra isomorphism `𝕋'ℤ(M, 2) ⊗[ℤ] ℚ ≃ₐ[ℚ] 𝕋'ℚ(M, 2)`. -/
noncomputable def primeToLevelEllHeckeTensorEquiv (M ℓ : ℕ) [NeZero M] :
    (primeToLevelEllHeckeAlgebraInt M ℓ ⊗[ℤ] ℚ) ≃ₐ[ℚ] primeToLevelEllHeckeAlgebraRat M ℓ :=
  let inc : primeToLevelEllHeckeAlgebraInt M ℓ →+* primeToLevelEllHeckeAlgebraRat M ℓ :=
    { toFun := fun T ↦ ⟨T.1, primeToLevelEllHeckeAlgebraInt_le_rat M ℓ T.2⟩,
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let μ := tensorRatLiftAlgHom inc
  AlgEquiv.ofBijective μ
    ⟨by
        rw [injective_iff_map_eq_zero]
        intro x hx0
        obtain ⟨D, T, hD, rfl⟩ := exists_tmul_inv_natCast_eq x
        have hD0 : ((D : ℚ)⁻¹ : ℚ) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hD.ne')
        have hx0' : ((D : ℚ)⁻¹) • (inc T).1 = 0 := by
          have h := congrArg Subtype.val hx0
          rwa [show μ (T ⊗ₜ[ℤ] (D : ℚ)⁻¹) = ((D : ℚ)⁻¹) • inc T from
            tensorRatLiftAlgHom_tmul inc T (D : ℚ)⁻¹] at h
        have hT0 : T = 0 := Subtype.ext ((smul_eq_zero.mp hx0').resolve_left hD0)
        simp [hT0],
      fun y ↦ by
        have hy : y.1 ∈ Submodule.span ℚ (primeToLevelEllHeckeAlgebraInt M ℓ : Set _) := by
          have h : (primeToLevelEllHeckeAlgebraRat M ℓ).toSubmodule =
              Submodule.span ℚ (primeToLevelEllHeckeAlgebraInt M ℓ : Set _) := by
            rw [primeToLevelEllHeckeAlgebraRat, Algebra.adjoin_coe_eq_span]
          exact h ▸ y.2
        have hμ0 : μ 0 = 0 :=
          (fun {A B : Type} [Ring A] [Ring B] [Algebra ℚ A] [Algebra ℚ B] (f : A →ₐ[ℚ] B) ↦
            map_zero f) μ
        have hμadd : ∀ x₁ x₂, μ (x₁ + x₂) = μ x₁ + μ x₂ :=
          (fun {A B : Type} [Ring A] [Ring B] [Algebra ℚ A] [Algebra ℚ B] (f : A →ₐ[ℚ] B) ↦
            map_add f) μ
        have hμsmul : ∀ (q : ℚ) x, μ (q • x) = q • μ x :=
          (fun {A B : Type} [Ring A] [Ring B] [Algebra ℚ A] [Algebra ℚ B] (f : A →ₐ[ℚ] B) ↦
            map_smul f) μ
        obtain ⟨x, hx⟩ : ∃ x, (μ x).1 = y.1 := Submodule.span_induction
          (fun z hz ↦ ⟨⟨z, hz⟩ ⊗ₜ[ℤ] (1 : ℚ), by
            rw [show μ (⟨z, hz⟩ ⊗ₜ[ℤ] (1 : ℚ)) = (1 : ℚ) • inc ⟨z, hz⟩ from
              tensorRatLiftAlgHom_tmul inc ⟨z, hz⟩ 1, one_smul]; rfl⟩)
          ⟨0, by rw [hμ0]; rfl⟩
          (fun _ _ _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ ⟨x₁ + x₂, by
            rw [hμadd]; exact congrArg₂ (· + ·) hx₁ hx₂⟩)
          (fun q _ _ ⟨x, hx⟩ ↦ ⟨q • x, by rw [hμsmul q x, Subalgebra.coe_smul, hx]⟩) hy
        exact ⟨x, Subtype.ext hx⟩⟩

@[simp]
theorem primeToLevelEllHeckeTensorEquiv_tmul (M ℓ : ℕ) [NeZero M]
    (T : primeToLevelEllHeckeAlgebraInt M ℓ) (q : ℚ) :
    (primeToLevelEllHeckeTensorEquiv M ℓ (T ⊗ₜ[ℤ] q)).1 = q • T.1 := by
  let inc : primeToLevelEllHeckeAlgebraInt M ℓ →+* primeToLevelEllHeckeAlgebraRat M ℓ :=
    { toFun := fun T ↦ ⟨T.1, primeToLevelEllHeckeAlgebraInt_le_rat M ℓ T.2⟩,
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change (tensorRatLiftAlgHom inc (T ⊗ₜ[ℤ] q)).1 = q • T.1
  rw [tensorRatLiftAlgHom_tmul]; rfl

/-- Base-change homomorphism `𝕋'ℚ(M, 2) →ₐ[ℚ] R ⊗[ℤ] ℚ` induced by `red : 𝕋'ℤ(M, 2) →+* R`. -/
noncomputable def liftHeckeRat {M ℓ : ℕ} [NeZero M] {R : Type*} [Ring R]
    (red : primeToLevelEllHeckeAlgebraInt M ℓ →+* R) :
    primeToLevelEllHeckeAlgebraRat M ℓ →ₐ[ℚ] (R ⊗[ℤ] ℚ) :=
  (tensorRatMapAlgHom red).comp (primeToLevelEllHeckeTensorEquiv M ℓ).symm.toAlgHom

@[simp]
theorem liftHeckeRat_int {M ℓ : ℕ} [NeZero M] {R : Type*} [Ring R]
    (red : primeToLevelEllHeckeAlgebraInt M ℓ →+* R)
    (T : primeToLevelEllHeckeAlgebraInt M ℓ) :
    liftHeckeRat red ⟨T.1, primeToLevelEllHeckeAlgebraInt_le_rat M ℓ T.2⟩ =
      red T ⊗ₜ[ℤ] (1 : ℚ) := by
  let TRat : primeToLevelEllHeckeAlgebraRat M ℓ :=
    ⟨T.1, primeToLevelEllHeckeAlgebraInt_le_rat M ℓ T.2⟩
  have h1 : primeToLevelEllHeckeTensorEquiv M ℓ (T ⊗ₜ[ℤ] (1 : ℚ)) = TRat :=
    Subtype.ext (by rw [primeToLevelEllHeckeTensorEquiv_tmul, one_smul])
  have hsymm : (primeToLevelEllHeckeTensorEquiv M ℓ).symm TRat = T ⊗ₜ[ℤ] (1 : ℚ) :=
    (primeToLevelEllHeckeTensorEquiv M ℓ).injective
      ((AlgEquiv.apply_symm_apply _ _).trans h1.symm)
  change (liftHeckeRat red) TRat = red T ⊗ₜ[ℤ] (1 : ℚ)
  rw [liftHeckeRat, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hsymm, tensorRatMapAlgHom_tmul]

private theorem liftHeckeRat_eq_tmul {M ℓ : ℕ} [NeZero M] {R : Type*} [Ring R]
    (red : primeToLevelEllHeckeAlgebraInt M ℓ →+* R)
    (X : primeToLevelEllHeckeAlgebraRat M ℓ) :
    ∃ (D : ℕ) (T : primeToLevelEllHeckeAlgebraInt M ℓ),
      0 < D ∧ X.1 = ((D : ℚ)⁻¹) • T.1 ∧ liftHeckeRat red X = red T ⊗ₜ[ℤ] (D : ℚ)⁻¹ := by
  obtain ⟨D, T, hD, hTX⟩ := exists_tmul_inv_natCast_eq
    ((primeToLevelEllHeckeTensorEquiv M ℓ).symm X)
  have hX_val : X.1 = ((D : ℚ)⁻¹) • T.1 := by
    have h := congrArg (fun z ↦ (primeToLevelEllHeckeTensorEquiv M ℓ z).1) hTX
    rwa [AlgEquiv.apply_symm_apply, primeToLevelEllHeckeTensorEquiv_tmul] at h
  have hlift : liftHeckeRat red X = red T ⊗ₜ[ℤ] (D : ℚ)⁻¹ := by
    have htmul : ∀ {A : Type} [Ring A] (φ : A →+* R) (t : A) (q : ℚ),
        tensorRatMapAlgHom φ (t ⊗ₜ[ℤ] q) = φ t ⊗ₜ[ℤ] q := fun φ t q ↦
      tensorRatMapAlgHom_tmul φ t q
    rw [liftHeckeRat, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hTX]
    exact htmul red T (D : ℚ)⁻¹
  exact ⟨D, T, hD, hX_val, hlift⟩

/-- Restriction of `HidaFamily.fullHeckeAlgebraInt M 2 →+* R` to `𝕋'ℤ(M, 2) →+* R`. -/
noncomputable def restrictFullHeckeHom {M ℓ : ℕ} [NeZero M] {R : Type*} [Ring R]
    (redFull : HidaFamily.fullHeckeAlgebraInt M 2 →+* R) :
    primeToLevelEllHeckeAlgebraInt M ℓ →+* R :=
  redFull.comp
    { toFun := fun x ↦ ⟨x.1, primeToLevelEllHeckeAlgebraInt_le_full M ℓ x.2⟩,
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

/-- Exponent `s := 4 * Nat.totient M` (`4 ≤ s`, `Even s`). -/
def totientExponent (M : ℕ) : ℕ := 4 * Nat.totient M

private theorem diamondOpCusp_pow {M : ℕ} (u : (ZMod M)ˣ) (n : ℕ) :
    (diamondOpCusp 2 u : Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) 2)) ^ n =
      diamondOpCusp 2 (u ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, diamondOpCusp_one]; rfl
  | succ n ih => rw [pow_succ, pow_succ, ih]; exact (diamondOpCusp_mul 2 _ u).symm

/-- Properties of `s := totientExponent M`: `4 ≤ s`, `Even s`, and `⟨ℓ⟩_M ^ (s / 2) = 1`. -/
theorem totientExponent_spec (M ℓ : ℕ) [NeZero M] (hℓM : Nat.Coprime ℓ M) :
    4 ≤ totientExponent M ∧ Even (totientExponent M) ∧
      diamondEllInt M ℓ hℓM ^ (totientExponent M / 2) = 1 ∧
      diamondEllRat M ℓ hℓM ^ (totientExponent M / 2) = 1 := by
  have htot_pos : 0 < Nat.totient M := Nat.totient_pos.mpr (NeZero.pos M)
  have hdiv : totientExponent M / 2 = 2 * Nat.totient M := by simp [totientExponent]; omega
  have hu_pow : (ZMod.unitOfCoprime ℓ hℓM) ^ (totientExponent M / 2) = 1 := by
    rw [hdiv, mul_comm, pow_mul, ← ZMod.card_units_eq_totient M, pow_card_eq_one, one_pow]
  have hpow_end : (diamondOpCusp 2 (ZMod.unitOfCoprime ℓ hℓM) :
      Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) 2)) ^ (totientExponent M / 2) = 1 := by
    rw [diamondOpCusp_pow, hu_pow, diamondOpCusp_one]; rfl
  exact ⟨by simp [totientExponent]; omega, ⟨2 * Nat.totient M, by simp [totientExponent]; ring⟩,
    Subtype.ext (by rw [Subalgebra.coe_pow]; exact hpow_end),
    Subtype.ext (by rw [Subalgebra.coe_pow]; exact hpow_end)⟩

private theorem frobenius_scalarization_of_comm_starSubalgebra
    {B : Type*} [Ring B] [StarRing B] [Algebra ℚ B]
    (τ : B →ₗ[ℚ] ℚ) (hτ_pos : ∀ x : B, x ≠ 0 → 0 < τ (star x * x))
    (𝒜 : Subalgebra ℚ B) (h𝒜_comm : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, a * b = b * a)
    (h𝒜_star : ∀ a ∈ 𝒜, star a ∈ 𝒜)
    (ℓ s : ℕ) (heven_s : Even s) (e A F T d : B)
    (he_mem : e ∈ 𝒜) (hA_mem : A ∈ 𝒜) (hF_mem : F ∈ 𝒜) (hd_mem : d ∈ 𝒜)
    (he_idem : e * e = e) (hcut : e * T = e * A)
    (hes : F ^ 2 - T * F + (ℓ : ℚ) • d = 0)
    (hdisc : e * (A ^ 2 - (4 * (ℓ : ℚ)) • d) = 0)
    (hd_pow : d ^ (s / 2) = 1) :
    (e * (2 * F - A)) ^ 2 = 0 ∧
    e * (2 * F - A) = 0 ∧
    e * F ^ s = ((ℓ : ℚ) ^ (s / 2)) • e := by
  have h2_mem : (2 : B) ∈ 𝒜 := by
    rw [← one_add_one_eq_two]; exact 𝒜.add_mem 𝒜.one_mem 𝒜.one_mem
  have h2F : (2 : B) * F = (2 : ℚ) • F := by
    rw [show (2 : B) = (2 : ℚ) • (1 : B) by
      rw [← Algebra.algebraMap_eq_smul_one, map_ofNat], smul_mul_assoc, one_mul]
  have hsq_zero : (e * (2 * F - A)) ^ 2 = 0 := by
    have hc_AF : A * F = F * A := h𝒜_comm _ hA_mem _ hF_mem
    have hc_2FA : (2 * F - A) * e = e * (2 * F - A) :=
      (h𝒜_comm _ he_mem _ (𝒜.sub_mem (𝒜.mul_mem h2_mem hF_mem) hA_mem)).symm
    have hF2 : e * F ^ 2 = e * A * F - (ℓ : ℚ) • (e * d) := by
      have h1 := congrArg (fun z ↦ e * z) hes
      rw [mul_zero, mul_add, mul_sub, ← mul_assoc, hcut, mul_smul_comm] at h1
      have h2 : e * F ^ 2 = e * A * F - (ℓ : ℚ) • (e * d) +
          (e * F ^ 2 - e * A * F + (ℓ : ℚ) • (e * d)) := by abel
      rwa [h1, add_zero] at h2
    calc
      (e * (2 * F - A)) ^ 2 = e * (e * (2 * F - A)) * (2 * F - A) := by
            rw [sq, ← mul_assoc, mul_assoc e (2 * F - A) e, hc_2FA, ← mul_assoc]
      _ = e * ((2 * F - A) * (2 * F - A)) := by
            rw [← mul_assoc e e, he_idem, mul_assoc]
      _ = e * ((4 : ℚ) • F ^ 2 - (4 : ℚ) • (A * F) + A ^ 2) := by
            congr 1
            rw [h2F, sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, smul_mul_assoc, mul_smul_comm,
              ← sq F, ← sq A, ← hc_AF]
            have h22 : (2 : ℚ) * 2 = 4 := by norm_num
            have h2add : (2 : ℚ) • (A * F) + (2 : ℚ) • (A * F) = (4 : ℚ) • (A * F) := by
              rw [← add_smul]; norm_num
            rw [h22, ← h2add]; abel
      _ = (4 : ℚ) • (e * F ^ 2) - (4 : ℚ) • (e * A * F) + e * A ^ 2 := by
            rw [mul_add, mul_sub, mul_smul_comm, mul_smul_comm, ← mul_assoc]
      _ = e * (A ^ 2 - (4 * (ℓ : ℚ)) • d) := by
            rw [hF2, smul_sub, smul_smul, mul_sub, mul_smul_comm]; abel
      _ = 0 := hdisc
  have hlin_zero : e * (2 * F - A) = 0 :=
    eq_zero_of_sq_eq_zero_of_mem_comm_starSubalgebra τ hτ_pos 𝒜 h𝒜_comm h𝒜_star
      (𝒜.mul_mem he_mem (𝒜.sub_mem (𝒜.mul_mem h2_mem hF_mem) hA_mem)) hsq_zero
  have h2eF : (2 : ℚ) • (e * F) = e * A := by
    have h0 := hlin_zero; rwa [mul_sub, h2F, mul_smul_comm, sub_eq_zero] at h0
  have heF2 : e * F ^ 2 = (ℓ : ℚ) • (e * d) := by
    have hc_eF : (e * F) * e = e * (e * F) := h𝒜_comm _ (𝒜.mul_mem he_mem hF_mem) _ he_mem
    have hc_eA : (e * A) * e = e * (e * A) := h𝒜_comm _ (𝒜.mul_mem he_mem hA_mem) _ he_mem
    have h4F2 : (4 : ℚ) • (e * F ^ 2) = e * A ^ 2 := by
      have hsq := congrArg (fun z ↦ z * z) h2eF
      rwa [smul_mul_smul_comm, show (2 : ℚ) * 2 = 4 by norm_num, ← mul_assoc, hc_eF,
        ← mul_assoc e e, he_idem, mul_assoc, ← sq, ← mul_assoc (e * A), hc_eA,
        ← mul_assoc e e, he_idem, mul_assoc, ← sq] at hsq
    have hdisc' : e * A ^ 2 = (4 * (ℓ : ℚ)) • (e * d) := by
      have h := hdisc; rwa [mul_sub, mul_smul_comm, sub_eq_zero] at h
    have h4_eq : (4 : ℚ) • (e * F ^ 2) = (4 : ℚ) • ((ℓ : ℚ) • (e * d)) := by
      rw [h4F2, hdisc', smul_smul]
    have hinv := congrArg (fun z : B ↦ (4⁻¹ : ℚ) • z) h4_eq
    rw [smul_smul, smul_smul, show (4⁻¹ : ℚ) * 4 = 1 by norm_num, one_smul, one_smul] at hinv
    exact hinv
  have heF_even : ∀ k : ℕ, e * F ^ (2 * k) = ((ℓ : ℚ) ^ k) • (e * d ^ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hc_Fd : F ^ 2 * d ^ k = d ^ k * F ^ 2 :=
        h𝒜_comm _ (𝒜.pow_mem hF_mem 2) _ (𝒜.pow_mem hd_mem k)
      rw [Nat.mul_succ, pow_add, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, ← hc_Fd, ← mul_assoc,
        heF2, smul_mul_assoc, smul_smul, ← pow_succ, mul_assoc, ← pow_succ']
  have hs_pow : e * F ^ s = ((ℓ : ℚ) ^ (s / 2)) • e := by
    have hs_two : 2 * (s / 2) = s := Nat.mul_div_cancel' (even_iff_two_dvd.mp heven_s)
    conv_lhs => rw [← hs_two]
    rw [heF_even (s / 2), hd_pow, mul_one]
  exact ⟨hsq_zero, hlin_zero, hs_pow⟩

/-- **Castelnuovo Nilpotence Vanishing and Integral Degenerate Frobenius Power Identity**:
in any Castelnuovo-positive correspondence ring `(R, star, d')` receiving
`redFull : HidaFamily.fullHeckeAlgebraInt M 2 →+* R` and carrying `Frob_ℓ : R` satisfying
Frobenius–Verschiebung, Rosati transpose formulas, commutativity, and Eichler–Shimura,
we have `(ẽ_f * (2 * Frob_ℓ - Ã_ℓ)) ^ 2 = 0`, hence **`ẽ_f * (2 * Frob_ℓ - Ã_ℓ) = 0`**,
**`ẽ_f * Frob_ℓ ^ s = (ℓ : ℚ) ^ (s / 2) • ẽ_f`** for `s := 4 * Nat.totient M`, and clearing
denominators yields `N₁ > 0` and **`E₁ ∈ 𝕋'ℤ(M, 2)`** with `E₁ f_M = N₁ • f_M` and
**`Ẽ₁ * Frob_ℓ ^ s = (ℓ ^ (s / 2) : ℕ) • Ẽ₁`** in `R`. -/
theorem castelnuovo_frobenius_scalarization_and_integral_power {N M ℓ : ℕ}
    [NeZero N] [NeZero M] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (f : Newform N 2) (hNM : N ∣ M)
    (e_f A_ℓ : primeToLevelEllHeckeAlgebraRat M ℓ)
    (he_idem : e_f * e_f = e_f)
    (he_fix : e_f.1 (oldspaceEigenform f hNM) = oldspaceEigenform f hNM)
    (hcut : e_f.1 * @heckeTCuspNat M _ 2 ℓ ⟨hℓ.ne_zero⟩ = e_f.1 * A_ℓ.1)
    (hdisc : e_f * (A_ℓ ^ 2 - 4 * diamondEllRat M ℓ (hℓ.coprime_iff_not_dvd.mpr hℓM) *
      (ℓ : primeToLevelEllHeckeAlgebraRat M ℓ)) = 0)
    {R : Type*} [Ring R] [StarRing R] (d' : R →+ ℤ)
    (hd'_pos : ∀ ξ : R, ξ ≠ 0 → 0 < d' (star ξ * ξ))
    (redFull : HidaFamily.fullHeckeAlgebraInt M 2 →+* R)
    (Frob_ℓ : R)
    (hfrob_norm : star Frob_ℓ * Frob_ℓ = (ℓ : R) ∧ Frob_ℓ * star Frob_ℓ = (ℓ : R))
    (hstar_hecke : ∀ (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ M * ℓ),
      star (restrictFullHeckeHom redFull ⟨@heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩,
        heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt M ℓ hq hqMℓ⟩) =
      restrictFullHeckeHom redFull ⟨diamondOpCusp 2
        (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr
          fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)))⁻¹,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt M ℓ _⟩ *
      restrictFullHeckeHom redFull ⟨@heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩,
        heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt M ℓ hq hqMℓ⟩)
    (hstar_diamond : ∀ u : (ZMod M)ˣ,
      star (restrictFullHeckeHom redFull ⟨diamondOpCusp 2 u,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt M ℓ u⟩) =
      restrictFullHeckeHom redFull ⟨diamondOpCusp 2 u⁻¹,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt M ℓ u⁻¹⟩)
    (hcomm_hecke : ∀ (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ M * ℓ),
      restrictFullHeckeHom redFull ⟨@heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩,
        heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt M ℓ hq hqMℓ⟩ * Frob_ℓ =
      Frob_ℓ * restrictFullHeckeHom redFull ⟨@heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩,
        heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt M ℓ hq hqMℓ⟩)
    (hcomm_diamond : ∀ u : (ZMod M)ˣ,
      restrictFullHeckeHom redFull ⟨diamondOpCusp 2 u,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt M ℓ u⟩ * Frob_ℓ =
      Frob_ℓ * restrictFullHeckeHom redFull ⟨diamondOpCusp 2 u,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt M ℓ u⟩)
    (hes : Frob_ℓ ^ 2 -
      redFull ⟨@heckeTCuspNat M _ 2 ℓ ⟨hℓ.ne_zero⟩,
        HidaFamily.heckeTCuspNat_mem_fullHeckeAlgebraInt M 2 hℓ⟩ * Frob_ℓ +
      restrictFullHeckeHom redFull
        (diamondEllInt M ℓ (hℓ.coprime_iff_not_dvd.mpr hℓM)) * (ℓ : R) = 0) :
    let red := restrictFullHeckeHom (ℓ := ℓ) redFull
    let e_tilde := liftHeckeRat red e_f
    let A_tilde := liftHeckeRat red A_ℓ
    let F_rat : R ⊗[ℤ] ℚ := Frob_ℓ ⊗ₜ[ℤ] 1
    let s := totientExponent M
    (e_tilde * (2 * F_rat - A_tilde)) ^ 2 = 0 ∧
    e_tilde * (2 * F_rat - A_tilde) = 0 ∧
    e_tilde * F_rat ^ s = ((ℓ : ℚ) ^ (s / 2)) • e_tilde ∧
    ∃ (N₁ : ℕ) (E₁ : primeToLevelEllHeckeAlgebraInt M ℓ),
      0 < N₁ ∧
      E₁.1 (oldspaceEigenform f hNM) = (N₁ : ℂ) • oldspaceEigenform f hNM ∧
      red E₁ * Frob_ℓ ^ s = (ℓ ^ (s / 2) : ℕ) • red E₁ := by
  let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hℓM_cop : Nat.Coprime ℓ M := hℓ.coprime_iff_not_dvd.mpr hℓM
  let red := restrictFullHeckeHom (ℓ := ℓ) redFull
  let e_tilde := liftHeckeRat red e_f
  let A_tilde := liftHeckeRat red A_ℓ
  let F_rat : R ⊗[ℤ] ℚ := Frob_ℓ ⊗ₜ[ℤ] 1
  let T_ell_R : R := redFull ⟨heckeTCuspNat 2 ℓ,
    HidaFamily.heckeTCuspNat_mem_fullHeckeAlgebraInt M 2 hℓ⟩
  let T_ell_rat : R ⊗[ℤ] ℚ := T_ell_R ⊗ₜ[ℤ] 1
  let d_ell_R : R := red (diamondEllInt M ℓ hℓM_cop)
  let d_ell_rat : R ⊗[ℤ] ℚ := d_ell_R ⊗ₜ[ℤ] 1
  obtain ⟨_, _, hinj_R, _, _, hpos_rat⟩ := castelnuovo_positivity_int_and_rat d' hd'_pos
  have hrh_add : ∀ {A : Type} [Ring A] (φ : A →+* R) (x y : A),
      φ (x + y) = φ x + φ y := fun φ ↦ map_add φ
  have hrh_mul : ∀ {A : Type} [Ring A] (φ : A →+* R) (x y : A),
      φ (x * y) = φ x * φ y := fun φ ↦ map_mul φ
  have hrh_int : ∀ {A : Type} [Ring A] (φ : A →+* R) (z : ℤ),
      φ (z : A) = (z : R) := fun φ ↦ map_intCast φ
  have hrh_zsmul : ∀ {A : Type} [Ring A] (φ : A →+* R) (z : ℤ) (x : A),
      φ (z • x) = z • φ x := fun φ ↦ map_zsmul φ
  have hred_comm_Frob : ∀ T : primeToLevelEllHeckeAlgebraInt M ℓ,
      red T * Frob_ℓ = Frob_ℓ * red T := fun ⟨T, hT⟩ ↦ by
    induction hT using Algebra.adjoin_induction with
    | mem g hg =>
      rcases hg with ⟨⟨q, hq, hqMℓ⟩, rfl⟩ | ⟨u, rfl⟩
      · exact hcomm_hecke q hq hqMℓ
      · exact hcomm_diamond u
    | algebraMap z =>
      change red (z : primeToLevelEllHeckeAlgebraInt M ℓ) * Frob_ℓ =
        Frob_ℓ * red (z : primeToLevelEllHeckeAlgebraInt M ℓ)
      rw [hrh_int red]
      exact (Commute.intCast_left (a := Frob_ℓ) (n := z)).eq
    | add x y hx hy ihx ihy =>
      change red (⟨x, hx⟩ + ⟨y, hy⟩) * Frob_ℓ = Frob_ℓ * red (⟨x, hx⟩ + ⟨y, hy⟩)
      rw [hrh_add red, add_mul, mul_add, ihx, ihy]
    | mul x y hx hy ihx ihy =>
      change red (⟨x, hx⟩ * ⟨y, hy⟩) * Frob_ℓ = Frob_ℓ * red (⟨x, hx⟩ * ⟨y, hy⟩)
      rw [hrh_mul red, mul_assoc, ihy, ← mul_assoc, ihx, mul_assoc]
  have hstar_mem_range : ∀ T : primeToLevelEllHeckeAlgebraInt M ℓ,
      ∃ S : primeToLevelEllHeckeAlgebraInt M ℓ, star (red T) = red S := fun ⟨T, hT⟩ ↦ by
    induction hT using Algebra.adjoin_induction with
    | mem g hg =>
      rcases hg with ⟨⟨q, hq, hqMℓ⟩, rfl⟩ | ⟨u, rfl⟩
      · exact ⟨⟨diamondOpCusp 2 (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr
            fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)))⁻¹,
            diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt M ℓ _⟩ *
          ⟨@heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩,
            heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt M ℓ hq hqMℓ⟩,
          by rw [hrh_mul red]; exact hstar_hecke q hq hqMℓ⟩
      · exact ⟨⟨diamondOpCusp 2 u⁻¹, diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt M ℓ u⁻¹⟩,
          hstar_diamond u⟩
    | algebraMap z =>
      refine ⟨(z : primeToLevelEllHeckeAlgebraInt M ℓ), ?_⟩
      change star (red (z : primeToLevelEllHeckeAlgebraInt M ℓ)) =
        red (z : primeToLevelEllHeckeAlgebraInt M ℓ)
      rw [hrh_int red, star_intCast]
    | add x y hx hy ihx ihy =>
      obtain ⟨Sx, hSx⟩ := ihx; obtain ⟨Sy, hSy⟩ := ihy
      exact ⟨Sx + Sy, by
        change star (red (⟨x, hx⟩ + ⟨y, hy⟩)) = _
        rw [hrh_add red, star_add, hSx, hSy, hrh_add red]⟩
    | mul x y hx hy ihx ihy =>
      obtain ⟨Sx, hSx⟩ := ihx; obtain ⟨Sy, hSy⟩ := ihy
      exact ⟨Sy * Sx, by
        change star (red (⟨x, hx⟩ * ⟨y, hy⟩)) = _
        rw [hrh_mul red, star_mul, hSx, hSy, hrh_mul red]⟩
  have hred_comm_starFrob : ∀ T : primeToLevelEllHeckeAlgebraInt M ℓ,
      red T * star Frob_ℓ = star Frob_ℓ * red T := fun T ↦ by
    obtain ⟨S, hS⟩ := hstar_mem_range T
    have h1 := congrArg star (hred_comm_Frob S)
    rw [star_mul, star_mul, ← hS, star_star] at h1; exact h1.symm
  let S_gen : Set (R ⊗[ℤ] ℚ) :=
    Set.range (fun T : primeToLevelEllHeckeAlgebraInt M ℓ ↦ (red T ⊗ₜ[ℤ] (1 : ℚ))) ∪
      {F_rat, star F_rat}
  let 𝒜 : Subalgebra ℚ (R ⊗[ℤ] ℚ) := Algebra.adjoin ℚ S_gen
  have h𝒜_comm : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, a * b = b * a := adjoin_rat_mul_comm fun a ha b hb ↦ by
    have htc : ∀ x y : R, x * y = y * x →
        (x ⊗ₜ[ℤ] (1 : ℚ)) * (y ⊗ₜ[ℤ] (1 : ℚ)) = (y ⊗ₜ[ℤ] (1 : ℚ)) * (x ⊗ₜ[ℤ] (1 : ℚ)) :=
      fun x y hxy ↦ by
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hxy]
    rcases ha with ⟨Ta, rfl⟩ | rfl | rfl <;> rcases hb with ⟨Tb, rfl⟩ | rfl | rfl
    · exact htc _ _ (by
        rw [← hrh_mul red, mul_comm_primeToLevelEllHeckeAlgebraInt Ta Tb, hrh_mul red])
    · exact htc _ _ (hred_comm_Frob Ta)
    · exact htc _ _ (hred_comm_starFrob Ta)
    · exact (htc _ _ (hred_comm_Frob Tb)).symm
    · rfl
    · exact htc _ _ (hfrob_norm.2.trans hfrob_norm.1.symm)
    · exact (htc _ _ (hred_comm_starFrob Tb)).symm
    · exact htc _ _ (hfrob_norm.1.trans hfrob_norm.2.symm)
    · rfl
  have h𝒜_star : ∀ a ∈ 𝒜, star a ∈ 𝒜 := fun a ha ↦ by
    induction ha using Algebra.adjoin_induction with
    | mem s hs =>
      rcases hs with ⟨T, rfl⟩ | rfl | rfl
      · obtain ⟨S, hS⟩ := hstar_mem_range T
        rw [TensorProduct.star_tmul, star_trivial (1 : ℚ), hS]
        exact Algebra.subset_adjoin (Or.inl ⟨S, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inr (Or.inr rfl))
      · rw [star_star]; exact Algebra.subset_adjoin (Or.inr (Or.inl rfl))
    | algebraMap q =>
      rw [Algebra.algebraMap_eq_smul_one, CastelnuovoCorrespondence.star_rat_smul, star_one]
      exact 𝒜.smul_mem 𝒜.one_mem q
    | add _ _ _ _ ihx ihy => rw [star_add]; exact 𝒜.add_mem ihx ihy
    | mul _ _ _ _ ihx ihy => rw [star_mul]; exact 𝒜.mul_mem ihy ihx
  have hlift_mem : ∀ X : primeToLevelEllHeckeAlgebraRat M ℓ, liftHeckeRat red X ∈ 𝒜 := fun X ↦ by
    obtain ⟨D, T, _, _, hX_eq⟩ := liftHeckeRat_eq_tmul red X
    rw [hX_eq, show red T ⊗ₜ[ℤ] (D : ℚ)⁻¹ = ((D : ℚ)⁻¹) • (red T ⊗ₜ[ℤ] (1 : ℚ)) by
      rw [rat_smul_tmul_int, mul_one]]
    exact 𝒜.smul_mem (Algebra.subset_adjoin (Or.inl ⟨T, rfl⟩)) _
  have hcut_rat : e_tilde * T_ell_rat = e_tilde * A_tilde := by
    obtain ⟨De, Te, hDe, he_eq, he_tilde_eq⟩ := liftHeckeRat_eq_tmul red e_f
    obtain ⟨DA, TA, hDA, hA_eq, hA_tilde_eq⟩ := liftHeckeRat_eq_tmul red A_ℓ
    have _ : (De : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDe.ne'
    have _ : (DA : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDA.ne'
    have hint_end : (DA : ℤ) • (Te.1 * heckeTCuspNat 2 ℓ) = Te.1 * TA.1 := by
      have hlhs : ((De : ℚ)⁻¹) • (Te.1 * heckeTCuspNat 2 ℓ) =
          ((De : ℚ)⁻¹ * (DA : ℚ)⁻¹) • (Te.1 * TA.1) := by
        have h := hcut
        rw [he_eq, hA_eq, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
          mul_comm (DA : ℚ)⁻¹ (De : ℚ)⁻¹] at h
        exact h
      have hq := congrArg (fun z : Module.End ℂ _ ↦ ((De : ℚ) * (DA : ℚ)) • z) hlhs
      rw [smul_smul, smul_smul, show ((De : ℚ) * DA) * (De : ℚ)⁻¹ = DA by field_simp,
        show ((De : ℚ) * DA) * ((De : ℚ)⁻¹ * (DA : ℚ)⁻¹) = 1 by field_simp, one_smul] at hq
      rw [Nat.cast_smul_eq_nsmul, ← natCast_zsmul] at hq
      exact hq
    have hR_eq := congrArg redFull (Subtype.ext hint_end :
      (DA : ℤ) • (⟨Te.1, primeToLevelEllHeckeAlgebraInt_le_full M ℓ Te.2⟩ *
        ⟨heckeTCuspNat 2 ℓ, HidaFamily.heckeTCuspNat_mem_fullHeckeAlgebraInt M 2 hℓ⟩ :
          HidaFamily.fullHeckeAlgebraInt M 2) =
      ⟨Te.1, primeToLevelEllHeckeAlgebraInt_le_full M ℓ Te.2⟩ *
        ⟨TA.1, primeToLevelEllHeckeAlgebraInt_le_full M ℓ TA.2⟩)
    rw [hrh_zsmul redFull, hrh_mul redFull, hrh_mul redFull] at hR_eq
    change (DA : ℤ) • (red Te * T_ell_R) = red Te * red TA at hR_eq
    change e_tilde = _ at he_tilde_eq
    change A_tilde = _ at hA_tilde_eq
    rw [he_tilde_eq, hA_tilde_eq, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have hDA_tmul : (red Te * T_ell_R) ⊗ₜ[ℤ] (De : ℚ)⁻¹ =
        ((DA : ℤ) • (red Te * T_ell_R)) ⊗ₜ[ℤ] ((De : ℚ)⁻¹ * (DA : ℚ)⁻¹) := by
      rw [TensorProduct.smul_tmul, zsmul_eq_mul, Int.cast_natCast]; congr 1; field_simp
    rw [hDA_tmul, hR_eq]
  have hes_rat : F_rat ^ 2 - T_ell_rat * F_rat + (ℓ : ℚ) • d_ell_rat = 0 := by
    have h0 : (Frob_ℓ ^ 2 - T_ell_R * Frob_ℓ + d_ell_R * (ℓ : R)) ⊗ₜ[ℤ] (1 : ℚ) = 0 := by
      rw [hes, TensorProduct.zero_tmul]
    have hpow2 : F_rat ^ 2 = (Frob_ℓ ^ 2) ⊗ₜ[ℤ] (1 : ℚ) := by
      rw [sq, sq, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have hmulT : T_ell_rat * F_rat = (T_ell_R * Frob_ℓ) ⊗ₜ[ℤ] (1 : ℚ) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have hmuld : (ℓ : ℚ) • d_ell_rat = (d_ell_R * (ℓ : R)) ⊗ₜ[ℤ] (1 : ℚ) := by
      have hcomm_ℓ : d_ell_R * (ℓ : R) = (ℓ : ℤ) • d_ell_R := by
        rw [(Nat.cast_commute ℓ d_ell_R).eq.symm, zsmul_eq_mul, Int.cast_natCast]
      rw [hcomm_ℓ, TensorProduct.smul_tmul, rat_smul_tmul_int, zsmul_eq_mul, Int.cast_natCast]
    rwa [TensorProduct.add_tmul, TensorProduct.sub_tmul, ← hpow2, ← hmulT, ← hmuld] at h0
  have he_idem_rat : e_tilde * e_tilde = e_tilde := by
    have hrat_mul : ∀ {A : Type} [Ring A] (φ : A →+* (R ⊗[ℤ] ℚ)) (x y : A),
        φ (x * y) = φ x * φ y := fun φ ↦ map_mul φ
    change (liftHeckeRat red).toRingHom e_f * (liftHeckeRat red).toRingHom e_f =
      (liftHeckeRat red).toRingHom e_f
    rw [← hrat_mul (liftHeckeRat red).toRingHom, he_idem]
  have hd_ell_lift : liftHeckeRat red (diamondEllRat M ℓ hℓM_cop) = d_ell_rat :=
    liftHeckeRat_int red (diamondEllInt M ℓ hℓM_cop)
  have hdisc_rat : e_tilde * (A_tilde ^ 2 - (4 * (ℓ : ℚ)) • d_ell_rat) = 0 := by
    have hrat_mul : ∀ {A : Type} [Ring A] (φ : A →+* (R ⊗[ℤ] ℚ)) (x y : A),
        φ (x * y) = φ x * φ y := fun φ ↦ map_mul φ
    have hrat_sub : ∀ {A : Type} [Ring A] (φ : A →+* (R ⊗[ℤ] ℚ)) (x y : A),
        φ (x - y) = φ x - φ y := fun φ ↦ map_sub φ
    have hrat_pow : ∀ {A : Type} [Ring A] (φ : A →+* (R ⊗[ℤ] ℚ)) (x : A) (n : ℕ),
        φ (x ^ n) = φ x ^ n := fun φ ↦ map_pow φ
    have hrat_nat : ∀ {A : Type} [Ring A] (φ : A →+* (R ⊗[ℤ] ℚ)) (n : ℕ),
        φ (n : A) = (n : R ⊗[ℤ] ℚ) := fun φ ↦ map_natCast φ
    have hrat_zero : ∀ {A : Type} [Ring A] (φ : A →+* (R ⊗[ℤ] ℚ)),
        φ 0 = 0 := fun φ ↦ map_zero φ
    have h0 := congrArg (liftHeckeRat red).toRingHom hdisc
    rw [hrat_zero, hrat_mul, hrat_sub, hrat_pow, hrat_mul, hrat_mul, hrat_nat,
      show (liftHeckeRat red).toRingHom (4 : primeToLevelEllHeckeAlgebraRat M ℓ) = 4 from
        hrat_nat (liftHeckeRat red).toRingHom 4] at h0
    change e_tilde * (A_tilde ^ 2 - 4 * liftHeckeRat red (diamondEllRat M ℓ hℓM_cop) *
      (ℓ : R ⊗[ℤ] ℚ)) = 0 at h0
    rw [hd_ell_lift] at h0
    have h4ℓ : (4 : R ⊗[ℤ] ℚ) * d_ell_rat * (ℓ : R ⊗[ℤ] ℚ) = (4 * (ℓ : ℚ)) • d_ell_rat := by
      have h4 : (4 : R ⊗[ℤ] ℚ) = (4 : ℚ) • (1 : R ⊗[ℤ] ℚ) := by
        rw [← Algebra.algebraMap_eq_smul_one, map_ofNat]
      have hL : (ℓ : R ⊗[ℤ] ℚ) = (ℓ : ℚ) • (1 : R ⊗[ℤ] ℚ) := by
        rw [← Algebra.algebraMap_eq_smul_one, map_natCast]
      rw [h4, hL, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, mul_comm (ℓ : ℚ) 4]
    rwa [h4ℓ] at h0
  have he_mem : e_tilde ∈ 𝒜 := hlift_mem e_f
  have hA_mem : A_tilde ∈ 𝒜 := hlift_mem A_ℓ
  have hF_mem : F_rat ∈ 𝒜 := Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have hd_mem : d_ell_rat ∈ 𝒜 := Algebra.subset_adjoin (Or.inl ⟨diamondEllInt M ℓ hℓM_cop, rfl⟩)
  obtain ⟨_, heven_s, _, hd_rat_pow⟩ := totientExponent_spec M ℓ hℓM_cop
  let s := totientExponent M
  have hd_tilde_pow : d_ell_rat ^ (s / 2) = 1 := by
    have hrat_pow : ∀ {A : Type} [Ring A] (φ : A →+* (R ⊗[ℤ] ℚ)) (x : A) (n : ℕ),
        φ (x ^ n) = φ x ^ n := fun φ ↦ map_pow φ
    have hrat_one : ∀ {A : Type} [Ring A] (φ : A →+* (R ⊗[ℤ] ℚ)),
        φ 1 = 1 := fun φ ↦ map_one φ
    rw [← hd_ell_lift]
    change (liftHeckeRat red).toRingHom (diamondEllRat M ℓ hℓM_cop) ^ (s / 2) = 1
    rw [← hrat_pow, hd_rat_pow, hrat_one]
  obtain ⟨hsq_zero, hlin_zero, hs_pow⟩ := frobenius_scalarization_of_comm_starSubalgebra
    (extendTraceRat d') hpos_rat 𝒜 h𝒜_comm h𝒜_star ℓ s heven_s e_tilde A_tilde F_rat T_ell_rat
    d_ell_rat he_mem hA_mem hF_mem hd_mem he_idem_rat hcut_rat hes_rat hdisc_rat hd_tilde_pow
  obtain ⟨N₁, E₁, hN₁_pos, he_val, he_tilde_E₁⟩ := liftHeckeRat_eq_tmul red e_f
  have hN₁0 : (N₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁_pos.ne'
  have hE₁_fM : E₁.1 (oldspaceEigenform f hNM) = (N₁ : ℂ) • oldspaceEigenform f hNM := by
    have hE₁_eq : E₁.1 = (N₁ : ℂ) • e_f.1 := by
      rw [show E₁.1 = (N₁ : ℚ) • e_f.1 by rw [he_val, smul_smul, mul_inv_cancel₀ hN₁0, one_smul],
        Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hE₁_eq, LinearMap.smul_apply, he_fix]
  have hF_rat_pow : ∀ m : ℕ, F_rat ^ m = (Frob_ℓ ^ m) ⊗ₜ[ℤ] (1 : ℚ) := fun m ↦ by
    induction m with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ m ih => rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← pow_succ]
  have hE₁_frob : red E₁ * Frob_ℓ ^ s = (ℓ ^ (s / 2) : ℕ) • red E₁ := by
    have hscale := congrArg (fun z : R ⊗[ℤ] ℚ ↦ (N₁ : ℚ) • z) hs_pow
    change e_tilde = _ at he_tilde_E₁
    rw [he_tilde_E₁, hF_rat_pow s, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      rat_smul_tmul_int, mul_inv_cancel₀ hN₁0, smul_smul, rat_smul_tmul_int,
      mul_right_comm (N₁ : ℚ) ((ℓ : ℚ) ^ (s / 2)) (N₁ : ℚ)⁻¹,
      mul_inv_cancel₀ hN₁0, one_mul, ← Nat.cast_pow] at hscale
    have hnsmul_tmul : ((ℓ ^ (s / 2) : ℕ) • red E₁) ⊗ₜ[ℤ] (1 : ℚ) =
        red E₁ ⊗ₜ[ℤ] ((ℓ ^ (s / 2) : ℕ) : ℚ) := by
      rw [← natCast_zsmul, TensorProduct.smul_tmul, zsmul_eq_mul, Int.cast_natCast,
        mul_one]
    exact hinj_R (hscale.trans hnsmul_tmul.symm)
  exact ⟨hsq_zero, hlin_zero, hs_pow, N₁, E₁, hN₁_pos, hE₁_fM, hE₁_frob⟩

/-- **Specialization to `CorrZero` on `ModCurveFunctionField M ℓ`** at `M := auxLevel N ℓ`
(`5 ≤ M`, `N ∣ M`, `¬ ℓ ∣ M`). -/
theorem modCurve_degenerate_frobenius_power {N ℓ : ℕ} [NeZero N] [hℓ : Fact ℓ.Prime]
    (hℓN : ¬ ℓ ∣ N) (f : Newform N 2)
    (hGal : ∀ σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ,
      ∃ f' : Newform N 2,
        (∀ u : (ZMod N)ˣ,
          (f'.χ u : ℂ) = (σ ⟨(f.χ u : ℂ),
            mem_algebraicClosure_iff'.mpr (f.χ.isIntegral_coe_apply u).tower_top⟩ : ℂ)) ∧
        ∀ n : ℕ, (qExpansion 1 f'.toCuspForm).coeff n =
          (σ ⟨(qExpansion 1 f.toCuspForm).coeff n,
            mem_algebraicClosure_iff'.mpr
              (f.isIntegral_qExpansion_coeff le_rfl n).tower_top⟩ : ℂ))
    (hdeg : (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 =
      4 * (f.χ (ZMod.unitOfCoprime ℓ
        ((hℓ.out.coprime_iff_not_dvd.mpr (auxLevel_spec N ℓ hℓ.out hℓN).2.2).coprime_dvd_right
          (auxLevel_spec N ℓ hℓ.out hℓN).2.1)) : ℂ) * (ℓ : ℂ))
    [IsDomain (ModCurveCoordRing (auxLevel N ℓ) ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ))
    [StarRing (CorrZero hF hex)]
    (d' : CorrZero hF hex →+ ℤ)
    (hd'_pos : ∀ ξ : CorrZero hF hex, ξ ≠ 0 → 0 < d' (star ξ * ξ))
    (redFull : HidaFamily.fullHeckeAlgebraInt (auxLevel N ℓ) 2 →+* CorrZero hF hex)
    (hstar_frob : star (frobCorr hF hex) = verschiebungCorr hF hex)
    (hstar_hecke : ∀ (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ auxLevel N ℓ * ℓ),
      star (restrictFullHeckeHom redFull ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩,
        heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ hq hqMℓ⟩) =
      restrictFullHeckeHom redFull ⟨diamondOpCusp 2
        (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr
          fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)))⁻¹,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ _⟩ *
      restrictFullHeckeHom redFull ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩,
        heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ hq hqMℓ⟩)
    (hstar_diamond : ∀ u : (ZMod (auxLevel N ℓ))ˣ,
      star (restrictFullHeckeHom redFull ⟨diamondOpCusp 2 u,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ u⟩) =
      restrictFullHeckeHom redFull ⟨diamondOpCusp 2 u⁻¹,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ u⁻¹⟩)
    (hcomm_hecke : ∀ (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ auxLevel N ℓ * ℓ),
      restrictFullHeckeHom redFull ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩,
        heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ hq hqMℓ⟩ *
          frobCorr hF hex =
      frobCorr hF hex *
        restrictFullHeckeHom redFull ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩,
          heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ hq hqMℓ⟩)
    (hcomm_diamond : ∀ u : (ZMod (auxLevel N ℓ))ˣ,
      restrictFullHeckeHom redFull ⟨diamondOpCusp 2 u,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ u⟩ * frobCorr hF hex =
      frobCorr hF hex * restrictFullHeckeHom redFull ⟨diamondOpCusp 2 u,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ u⟩)
    (hes : frobCorr hF hex ^ 2 -
      redFull ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 ℓ ⟨hℓ.out.ne_zero⟩,
        HidaFamily.heckeTCuspNat_mem_fullHeckeAlgebraInt (auxLevel N ℓ) 2 hℓ.out⟩ *
          frobCorr hF hex +
      restrictFullHeckeHom redFull
        (diamondEllInt (auxLevel N ℓ) ℓ
          (hℓ.out.coprime_iff_not_dvd.mpr (auxLevel_spec N ℓ hℓ.out hℓN).2.2)) *
          (ℓ : CorrZero hF hex) = 0) :
    let M := auxLevel N ℓ
    let hNM := (auxLevel_spec N ℓ hℓ.out hℓN).2.1
    let s := totientExponent M
    5 ≤ M ∧ 4 ≤ s ∧ Even s ∧ IsAffine (ModCurveBase M ℓ) ∧
      ∃ (N₁ : ℕ) (E₁ : primeToLevelEllHeckeAlgebraInt M ℓ),
        0 < N₁ ∧
        E₁.1 (oldspaceEigenform f hNM) = (N₁ : ℂ) • oldspaceEigenform f hNM ∧
        restrictFullHeckeHom redFull E₁ * frobCorr hF hex ^ s =
          (ℓ ^ (s / 2) : ℕ) • restrictFullHeckeHom redFull E₁ := by
  obtain ⟨h5, hNM, hℓM⟩ := auxLevel_spec N ℓ hℓ.out hℓN
  obtain ⟨haff, _⟩ := isAffine_and_smooth_modCurveBase (auxLevel N ℓ) ℓ (by omega) hℓM
  obtain ⟨h4s, hevens, _, _⟩ :=
    totientExponent_spec (auxLevel N ℓ) ℓ (hℓ.out.coprime_iff_not_dvd.mpr hℓM)
  obtain ⟨e_f, A_ℓ, he_idem, he_fix, he_ann, hcut⟩ :=
    exists_idempotent_and_heckeEll_cutout_rat hℓ.out hℓM f hNM hGal
  have hdisc := idempotent_mul_discriminant_eq_zero hℓ.out hℓM f hNM e_f A_ℓ he_fix he_ann hcut hdeg
  have hfrob_norm : star (frobCorr hF hex) * frobCorr hF hex = (ℓ : CorrZero hF hex) ∧
      frobCorr hF hex * star (frobCorr hF hex) = (ℓ : CorrZero hF hex) := by
    rw [hstar_frob]; exact verschiebungCorr_mul_frobCorr hF hex
  obtain ⟨_, _, _, N₁, E₁, hN₁, hE₁_f, hE₁_frob⟩ :=
    castelnuovo_frobenius_scalarization_and_integral_power hℓ.out hℓM f hNM e_f A_ℓ he_idem he_fix
      hcut hdisc d' hd'_pos redFull (frobCorr hF hex) hfrob_norm hstar_hecke hstar_diamond
      hcomm_hecke hcomm_diamond hes
  exact ⟨h5, h4s, hevens, haff, N₁, E₁, hN₁, hE₁_f, hE₁_frob⟩

end PrimeToLevelEllHecke

end PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
