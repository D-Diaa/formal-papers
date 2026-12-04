module

public import PaperLib.RingTheory.Ideal.FractionalIdeal.Canonical
public import PaperLib.RingTheory.LocalRing.AnalyticallyReduced
public import PaperLib.RingTheory.Trace.ModuleTrace
public import TauCeti.RingTheory.Conductor

import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Endomorphism Subalgebras, Lipman Blowup Overrings, and Blowup Conductors

Over a commutative ring $R$ with total ring of fractions $Q = (R^0)^{-1} R$, this module develops
the endomorphism subalgebra $(I :_Q I)$, Lipman's blowup overring filtration
$R^I = \bigcup_{n \ge 0} (I^n :_Q I^n)$, Lipman stability, Lipman's principal-reduction formula,
the birational overring conductor--trace identity $\mathrm{tr}_R(S) = \mathrm{co}(R, S)$, integral
ideal blowup conductors over Noetherian and one-dimensional analytically reduced local rings, and
concrete witnesses over $\mathbb{Q}\llbracket X \rrbracket$ and $\mathbb{Q}[X^2, X^3]$.

## Main declarations

- `PaperLib.FractionalIdeal.IsRegular.pow`, `PaperLib.FractionalIdeal.endSubalgebra`,
  `PaperLib.FractionalIdeal.endSubalgebraAlgEquivEnd`,
  `PaperLib.FractionalIdeal.endSubalgebra_le_integralClosure`
- `PaperLib.FractionalIdeal.colon_pow_self_mono`,
  `PaperLib.FractionalIdeal.monotone_endSubalgebra_pow`,
  `PaperLib.FractionalIdeal.lipmanBlowup`, `PaperLib.FractionalIdeal.IsLipmanStable`,
  `PaperLib.FractionalIdeal.exists_endSubalgebra_pow_eq_lipmanBlowup`,
  `PaperLib.FractionalIdeal.finite_lipmanBlowup`
- `PaperLib.FractionalIdeal.colon_pow_self_eq_of_pow_succ_eq_spanSingleton_mul`,
  `PaperLib.FractionalIdeal.lipmanBlowup_eq_of_pow_succ_eq_spanSingleton_mul`,
  `PaperLib.FractionalIdeal.lipmanBlowupLinearEquivPow`, `PaperLib.Module.traceIdeal_pow_le`
- `PaperLib.Subalgebra.coeIdeal_conductor_eq_colon`, `PaperLib.Subalgebra.traceIdeal_eq_conductor`,
  `PaperLib.Subalgebra.traceIdeal_eq_conductor_of_finite`
- `PaperLib.Ideal.endSubalgebra`, `PaperLib.Ideal.lipmanBlowup`, `PaperLib.Ideal.blowupConductor`,
  `PaperLib.Ideal.IsLipmanStable`, `PaperLib.Ideal.conductor_integralClosure_le_blowupConductor`,
  `PaperLib.Ideal.lipmanBlowupLinearEquivPow`,
  `PaperLib.Ideal.blowupConductor_eq_traceIdeal_pow_of_pow_succ_eq_span_singleton_mul`,
  `PaperLib.Ideal.blowupConductor_le_traceIdeal_of_pow_succ_eq_span_singleton_mul`
- `PaperLib.Ideal.lipmanBlowup_maximalIdeal_powerSeries_rat`,
  `PaperLib.Ideal.isLipmanStable_maximalIdeal_powerSeries_rat`,
  `PaperLib.Ideal.blowupConductor_maximalIdeal_powerSeries_rat`,
  `PaperLib.Ideal.exists_isLipmanStable_lipmanBlowup_ne_bot`
-/

public section

open scoped nonZeroDivisors

/-! ### 1. Endomorphism Subalgebra of a Regular Fractional Ideal -/

namespace PaperLib.FractionalIdeal

open _root_.FractionalIdeal

section EndSubalgebra

variable {R Q : Type*} [CommRing R] [CommRing Q] [Algebra R Q] [IsFractionRing R Q]

/-- Every natural-number power `I ^ n` of a regular fractional ideal `I` is regular. -/
theorem IsRegular.pow {I : FractionalIdeal R⁰ Q} (hI : IsRegular I) : ∀ n : ℕ, IsRegular (I ^ n)
  | 0 => by rw [pow_zero]; exact isRegular_one
  | n + 1 => by rw [pow_succ]; exact (hI.pow n).mul hI

/-- The endomorphism `R`-subalgebra `(I :_Q I)` of a regular fractional ideal `I` inside `Q`. -/
def endSubalgebra (I : FractionalIdeal R⁰ Q) (hI : IsRegular I) : Subalgebra R Q where
  carrier := (colon I I hI : Set Q)
  mul_mem' {a b} ha hb y hy := by rw [mul_assoc]; exact ha _ (hb _ hy)
  one_mem' y hy := by simpa only [one_mul] using hy
  add_mem' {a b} ha hb := (colon I I hI : Submodule R Q).add_mem ha hb
  zero_mem' := (colon I I hI : Submodule R Q).zero_mem
  algebraMap_mem' r y hy := by rw [← Algebra.smul_def]; exact (I : Submodule R Q).smul_mem r hy

theorem endSubalgebra_def (I : FractionalIdeal R⁰ Q) (hI : IsRegular I) :
    (endSubalgebra I hI : Set Q) = (colon I I hI : Set Q) := by rfl

@[simp, grind =] theorem coe_endSubalgebra (I : FractionalIdeal R⁰ Q) (hI : IsRegular I) :
    (endSubalgebra I hI : Set Q) = (colon I I hI : Set Q) := by rfl

@[simp, grind =] theorem endSubalgebra_toSubmodule (I : FractionalIdeal R⁰ Q) (hI : IsRegular I) :
    Subalgebra.toSubmodule (endSubalgebra I hI) = (colon I I hI : Submodule R Q) := by rfl

@[grind =] theorem mem_endSubalgebra_iff {I : FractionalIdeal R⁰ Q} {hI : IsRegular I}
    {x : Q} : x ∈ endSubalgebra I hI ↔ ∀ y ∈ I, x * y ∈ I := by rfl

/-- Congruence of `PaperLib.FractionalIdeal.endSubalgebra` along equality of fractional ideals. -/
theorem endSubalgebra_congr {I J : FractionalIdeal R⁰ Q} (hI : IsRegular I) (hJ : IsRegular J)
    (h : I = J) : endSubalgebra I hI = endSubalgebra J hJ := by subst h; rfl

/-- The endomorphism subalgebra of the unit fractional ideal `1` is `⊥` (`= R`). -/
@[simp, grind =] theorem endSubalgebra_one :
    endSubalgebra (1 : FractionalIdeal R⁰ Q) isRegular_one = ⊥ := by
  ext x
  change x ∈ colon (1 : FractionalIdeal R⁰ Q) 1 isRegular_one ↔ x ∈ (⊥ : Subalgebra R Q)
  rw [colon_one, mem_one_iff, Algebra.mem_bot, Set.mem_range]

/-- Scaling a regular fractional ideal by a unit of `Q` preserves its endomorphism subalgebra. -/
@[simp, grind =] theorem endSubalgebra_spanSingleton_mul (I : FractionalIdeal R⁰ Q)
    (hI : IsRegular I) (u : Qˣ) :
    endSubalgebra (spanSingleton R⁰ (u : Q) * I) (hI.spanSingleton_mul u) =
      endSubalgebra I hI := by
  apply Subalgebra.toSubmodule_injective
  rw [endSubalgebra_toSubmodule, endSubalgebra_toSubmodule, coeToSubmodule_ext_iff.symm,
    spanSingleton_mul_colon, colon_spanSingleton_mul, ← mul_assoc, ← map_mul, Units.mul_inv,
    map_one, one_mul]

/-- Every canonical fractional ideal `J` has trivial endomorphism subalgebra `⊥`. -/
theorem IsCanonical.endSubalgebra_eq_bot {J : FractionalIdeal R⁰ Q} (hJ : IsCanonical J) :
    endSubalgebra J hJ.isRegular = ⊥ := by
  ext x
  change x ∈ colon J J hJ.isRegular ↔ x ∈ (⊥ : Subalgebra R Q)
  rw [hJ.colon_self, mem_one_iff, Algebra.mem_bot, Set.mem_range]

/-- Canonical `R`-algebra isomorphism identifying `endSubalgebra I hI = (I :_Q I)` with the
endomorphism `R`-algebra `Module.End R ↥(I : Submodule R Q)` via left multiplication. -/
noncomputable def endSubalgebraAlgEquivEnd (I : FractionalIdeal R⁰ Q) (hI : IsRegular I) :
    endSubalgebra I hI ≃ₐ[R] Module.End R ↥(I : Submodule R Q) :=
  AlgEquiv.ofLinearEquiv
    ((Subalgebra.toSubmoduleEquiv (endSubalgebra I hI)).symm.trans (colonLinearEquivHom I I hI))
    (LinearMap.ext fun y ↦ Subtype.ext (one_mul (y : Q)))
    (fun a b ↦ LinearMap.ext fun y ↦ Subtype.ext (mul_assoc (a : Q) (b : Q) (y : Q)))

@[simp, grind =] theorem endSubalgebraAlgEquivEnd_apply (I : FractionalIdeal R⁰ Q)
    (hI : IsRegular I) (x : endSubalgebra I hI) (y : ↥(I : Submodule R Q)) :
    (endSubalgebraAlgEquivEnd I hI x y : Q) = (x : Q) * (y : Q) := by rfl

@[simp, grind =] theorem endSubalgebraAlgEquivEnd_symm_mul (I : FractionalIdeal R⁰ Q)
    (hI : IsRegular I) (φ : Module.End R ↥(I : Submodule R Q)) (y : ↥(I : Submodule R Q)) :
    (((endSubalgebraAlgEquivEnd I hI).symm φ : endSubalgebra I hI) : Q) * (y : Q) = (φ y : Q) :=
  colonLinearEquivHom_symm_mul I I hI φ y

/-- For any finitely generated regular fractional ideal `I`, `endSubalgebra I hI` lies in
`integralClosure R Q`. -/
theorem endSubalgebra_le_integralClosure_of_fg {I : FractionalIdeal R⁰ Q} (hI : IsRegular I)
    (hfg : (I : Submodule R Q).FG) : endSubalgebra I hI ≤ integralClosure R Q :=
  colon_self_le_integralClosure hI hfg

/-- Over a Noetherian ring `R`, `endSubalgebra I hI ≤ integralClosure R Q`. -/
theorem endSubalgebra_le_integralClosure [IsNoetherianRing R] {I : FractionalIdeal R⁰ Q}
    (hI : IsRegular I) : endSubalgebra I hI ≤ integralClosure R Q :=
  colon_self_le_integralClosure_of_isNoetherianRing hI

end EndSubalgebra

/-! ### 2. Ascending Endomorphism Filtration, Lipman Blowup Overring, and Stability -/

section LipmanBlowup

variable {R Q : Type*} [CommRing R] [CommRing Q] [Algebra R Q] [IsFractionRing R Q]

/-- Monotonicity `(I ^ m :_Q I ^ m) ≤ (I ^ n :_Q I ^ n)` for all `0 ≤ m ≤ n`. -/
theorem colon_pow_self_mono {I : FractionalIdeal R⁰ Q} (hI : IsRegular I) {m n : ℕ}
    (hmn : m ≤ n) : colon (I ^ m) (I ^ m) (hI.pow m) ≤ colon (I ^ n) (I ^ n) (hI.pow n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [le_colon_iff (hI.pow (m + k)), pow_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_colon_le (I ^ m) (I ^ m) (hI.pow m)) bot_le

/-- Monotonicity of `endSubalgebra (I ^ m) (hI.pow m)` in `m : ℕ`. -/
theorem endSubalgebra_pow_mono {I : FractionalIdeal R⁰ Q} (hI : IsRegular I) {m n : ℕ}
    (hmn : m ≤ n) : endSubalgebra (I ^ m) (hI.pow m) ≤ endSubalgebra (I ^ n) (hI.pow n) :=
  colon_pow_self_mono hI hmn

/-- The sequence `n ↦ endSubalgebra (I ^ n) (hI.pow n)` of endomorphism subalgebras is monotone. -/
theorem monotone_endSubalgebra_pow (I : FractionalIdeal R⁰ Q) (hI : IsRegular I) :
    Monotone (fun n : ℕ ↦ endSubalgebra (I ^ n) (hI.pow n)) :=
  fun _ _ hmn ↦ endSubalgebra_pow_mono hI hmn

/-- **Lipman's blowup subalgebra** `R^I = ⨆ n : ℕ, (I ^ n :_Q I ^ n)` of a regular fractional ideal
`I` inside `Q`. -/
def lipmanBlowup (I : FractionalIdeal R⁰ Q) (hI : IsRegular I) : Subalgebra R Q :=
  ⨆ n : ℕ, endSubalgebra (I ^ n) (hI.pow n)

theorem lipmanBlowup_def (I : FractionalIdeal R⁰ Q) (hI : IsRegular I) :
    lipmanBlowup I hI = ⨆ n : ℕ, endSubalgebra (I ^ n) (hI.pow n) := by rfl

/-- Congruence of `PaperLib.FractionalIdeal.lipmanBlowup` along equality of fractional ideals. -/
theorem lipmanBlowup_congr {I J : FractionalIdeal R⁰ Q} (hI : IsRegular I) (hJ : IsRegular J)
    (h : I = J) : lipmanBlowup I hI = lipmanBlowup J hJ := by subst h; rfl

@[grind =] theorem mem_lipmanBlowup_iff {I : FractionalIdeal R⁰ Q} {hI : IsRegular I}
    {x : Q} : x ∈ lipmanBlowup I hI ↔ ∃ n : ℕ, x ∈ colon (I ^ n) (I ^ n) (hI.pow n) := by
  refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦
    Algebra.mem_iSup_of_mem (S := fun k : ℕ ↦ endSubalgebra (I ^ k) (hI.pow k)) n hn⟩
  refine Algebra.iSup_induction (fun k : ℕ ↦ endSubalgebra (I ^ k) (hI.pow k))
    (motive := fun y ↦ ∃ n : ℕ, y ∈ colon (I ^ n) (I ^ n) (hI.pow n)) hx
    (fun n _ ha ↦ ⟨n, ha⟩) ?_ ?_ ?_
  · rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, (endSubalgebra (I ^ max m n) (hI.pow _)).add_mem
      (endSubalgebra_pow_mono hI (le_max_left m n) hm)
      (endSubalgebra_pow_mono hI (le_max_right m n) hn)⟩
  · rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, (endSubalgebra (I ^ max m n) (hI.pow _)).mul_mem
      (endSubalgebra_pow_mono hI (le_max_left m n) hm)
      (endSubalgebra_pow_mono hI (le_max_right m n) hn)⟩
  · exact fun r ↦ ⟨0, (endSubalgebra (I ^ 0) (hI.pow 0)).algebraMap_mem r⟩

/-- Underlying `R`-submodule of `lipmanBlowup I hI` as the supremum of `(I ^ n :_Q I ^ n)`. -/
theorem lipmanBlowup_toSubmodule (I : FractionalIdeal R⁰ Q) (hI : IsRegular I) :
    Subalgebra.toSubmodule (lipmanBlowup I hI) =
      ⨆ n : ℕ, (colon (I ^ n) (I ^ n) (hI.pow n) : Submodule R Q) := by
  ext x
  rw [Subalgebra.mem_toSubmodule, mem_lipmanBlowup_iff, Submodule.mem_iSup_of_directed]
  · rfl
  · exact Monotone.directed_le fun _ _ hmn ↦ colon_pow_self_mono hI hmn

/-- Each filtration stage `endSubalgebra (I ^ n)` is contained in `lipmanBlowup I hI`. -/
theorem endSubalgebra_pow_le_lipmanBlowup (I : FractionalIdeal R⁰ Q) (hI : IsRegular I) (n : ℕ) :
    endSubalgebra (I ^ n) (hI.pow n) ≤ lipmanBlowup I hI :=
  le_iSup (fun k : ℕ ↦ endSubalgebra (I ^ k) (hI.pow k)) n

/-- `endSubalgebra I hI` (`n = 1`) is contained in `lipmanBlowup I hI`. -/
theorem endSubalgebra_le_lipmanBlowup (I : FractionalIdeal R⁰ Q) (hI : IsRegular I) :
    endSubalgebra I hI ≤ lipmanBlowup I hI :=
  (endSubalgebra_congr hI (hI.pow 1) (pow_one I).symm).le.trans
    (endSubalgebra_pow_le_lipmanBlowup I hI 1)

/-- The Lipman blowup of the unit fractional ideal `1` is `⊥`. -/
@[simp, grind =] theorem lipmanBlowup_one :
    lipmanBlowup (1 : FractionalIdeal R⁰ Q) isRegular_one = ⊥ := by
  refine le_antisymm (iSup_le fun n ↦ ?_) bot_le
  rw [endSubalgebra_congr _ isRegular_one (one_pow n), endSubalgebra_one]

/-- Scaling a regular fractional ideal by a unit of `Q` preserves its Lipman blowup subalgebra. -/
@[simp, grind =] theorem lipmanBlowup_spanSingleton_mul (I : FractionalIdeal R⁰ Q)
    (hI : IsRegular I) (u : Qˣ) :
    lipmanBlowup (spanSingleton R⁰ (u : Q) * I) (hI.spanSingleton_mul u) = lipmanBlowup I hI := by
  simp only [lipmanBlowup_def]
  refine iSup_congr fun n ↦ ?_
  have hpow : (spanSingleton R⁰ (u : Q) * I) ^ n =
      spanSingleton R⁰ ((u ^ n : Qˣ) : Q) * I ^ n := by
    rw [mul_pow, ← map_pow, Units.val_pow_eq_pow_val]
  exact (endSubalgebra_congr _ ((hI.pow n).spanSingleton_mul (u ^ n)) hpow).trans
    (endSubalgebra_spanSingleton_mul (I ^ n) (hI.pow n) (u ^ n))

/-- Replacing `I` by any positive power `I ^ k` (`k ≠ 0`) leaves `lipmanBlowup` unchanged. -/
theorem lipmanBlowup_pow (I : FractionalIdeal R⁰ Q) (hI : IsRegular I) {k : ℕ} (hk : k ≠ 0) :
    lipmanBlowup (I ^ k) (hI.pow k) = lipmanBlowup I hI := by
  refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_le fun n ↦ ?_)
  · exact (endSubalgebra_congr _ (hI.pow (k * n)) (pow_mul I k n).symm).le.trans
      (endSubalgebra_pow_le_lipmanBlowup I hI (k * n))
  · have hle : n ≤ k * n := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hk)
    exact (endSubalgebra_pow_mono hI hle).trans
      ((endSubalgebra_congr _ ((hI.pow k).pow n) (pow_mul I k n)).le.trans
        (endSubalgebra_pow_le_lipmanBlowup (I ^ k) (hI.pow k) n))

/-- Over a Noetherian commutative ring `R`, `lipmanBlowup I hI` lies in `integralClosure R Q`. -/
theorem lipmanBlowup_le_integralClosure [IsNoetherianRing R] {I : FractionalIdeal R⁰ Q}
    (hI : IsRegular I) : lipmanBlowup I hI ≤ integralClosure R Q :=
  iSup_le fun n ↦ endSubalgebra_le_integralClosure (hI.pow n)

/-- Over an integrally closed Noetherian ring `R`, every regular fractional ideal has trivial
Lipman blowup subalgebra `⊥`. -/
theorem lipmanBlowup_eq_bot_of_isIntegrallyClosed [IsNoetherianRing R] [IsIntegrallyClosed R]
    {I : FractionalIdeal R⁰ Q} (hI : IsRegular I) : lipmanBlowup I hI = ⊥ :=
  le_bot_iff.mp ((lipmanBlowup_le_integralClosure hI).trans
    (IsIntegrallyClosed.integralClosure_eq_bot (R := R) (K := Q)).le)

/-- Over an integrally closed Noetherian ring `R`, every regular fractional ideal has trivial
endomorphism subalgebra `⊥`. -/
theorem endSubalgebra_eq_bot_of_isIntegrallyClosed [IsNoetherianRing R] [IsIntegrallyClosed R]
    {I : FractionalIdeal R⁰ Q} (hI : IsRegular I) : endSubalgebra I hI = ⊥ :=
  le_bot_iff.mp ((endSubalgebra_le_lipmanBlowup I hI).trans
    (lipmanBlowup_eq_bot_of_isIntegrallyClosed hI).le)

/-- A regular fractional ideal `I` is *Lipman stable* if `lipmanBlowup I hI = endSubalgebra I hI`.
-/
def IsLipmanStable (I : FractionalIdeal R⁰ Q) (hI : IsRegular I) : Prop :=
  lipmanBlowup I hI = endSubalgebra I hI

theorem isLipmanStable_def (I : FractionalIdeal R⁰ Q) (hI : IsRegular I) :
    IsLipmanStable I hI ↔ lipmanBlowup I hI = endSubalgebra I hI := by rfl

@[grind =] theorem isLipmanStable_iff {I : FractionalIdeal R⁰ Q} {hI : IsRegular I} :
    IsLipmanStable I hI ↔
      ∀ n : ℕ, endSubalgebra (I ^ n) (hI.pow n) ≤ endSubalgebra I hI := by
  rw [isLipmanStable_def, le_antisymm_iff, and_iff_left (endSubalgebra_le_lipmanBlowup I hI),
    lipmanBlowup_def, iSup_le_iff]

/-- The unit fractional ideal `1` is Lipman stable. -/
theorem isLipmanStable_one : IsLipmanStable (1 : FractionalIdeal R⁰ Q) isRegular_one := by
  rw [isLipmanStable_def, lipmanBlowup_one, endSubalgebra_one]

/-- Scaling by a unit of `Q` preserves and reflects Lipman stability. -/
theorem isLipmanStable_spanSingleton_mul_iff (I : FractionalIdeal R⁰ Q) (hI : IsRegular I)
    (u : Qˣ) : IsLipmanStable (spanSingleton R⁰ (u : Q) * I) (hI.spanSingleton_mul u) ↔
      IsLipmanStable I hI := by
  rw [isLipmanStable_def, isLipmanStable_def, lipmanBlowup_spanSingleton_mul,
    endSubalgebra_spanSingleton_mul]

/-- Any regular fractional ideal `I` with a principal positive power `I ^ k = u R` (`k ≠ 0`,
`u : Qˣ`) has `lipmanBlowup I hI = ⊥` and is Lipman stable. -/
theorem isLipmanStable_of_principal_power {I : FractionalIdeal R⁰ Q} (hI : IsRegular I) {k : ℕ}
    (hk : k ≠ 0) (u : Qˣ) (hpow : I ^ k = spanSingleton R⁰ (u : Q)) :
    IsLipmanStable I hI := by
  have hbu : lipmanBlowup I hI = ⊥ := by
    rw [← lipmanBlowup_pow I hI hk, lipmanBlowup_congr (hI.pow k)
      (isRegular_one.spanSingleton_mul u) (hpow.trans (mul_one _).symm),
      lipmanBlowup_spanSingleton_mul 1 isRegular_one u, lipmanBlowup_one]
  exact (isLipmanStable_def I hI).mpr
    (hbu.trans (le_bot_iff.mp (hbu ▸ endSubalgebra_le_lipmanBlowup I hI)).symm)

/-- **Noetherian stabilization of Lipman's filtration**: if `R` is Noetherian and
`integralClosure R Q` is module-finite over `R`, then `endSubalgebra (I ^ n)` stabilizes to
`lipmanBlowup I hI` for all `n ≫ 0`. -/
theorem exists_endSubalgebra_pow_eq_lipmanBlowup [IsNoetherianRing R]
    [Module.Finite R ↥(integralClosure R Q)] (I : FractionalIdeal R⁰ Q) (hI : IsRegular I) :
    ∃ N : ℕ, ∀ n ≥ N, endSubalgebra (I ^ n) (hI.pow n) = lipmanBlowup I hI := by
  let Rbar := integralClosure R Q
  have : IsNoetherian R ↥Rbar := isNoetherian_of_isNoetherianRing_of_finite R ↥Rbar
  let seq : ℕ →o Submodule R ↥Rbar :=
    { toFun := fun n ↦
        Submodule.comap Rbar.val.toLinearMap (endSubalgebra (I ^ n) (hI.pow n)).toSubmodule
      monotone' := fun _ _ hmn ↦
        Submodule.comap_mono (Subalgebra.toSubmodule.monotone (endSubalgebra_pow_mono hI hmn)) }
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance seq
  have heq : ∀ m ≥ N, endSubalgebra (I ^ m) (hI.pow m) = endSubalgebra (I ^ N) (hI.pow N) := by
    intro m hm
    apply Subalgebra.toSubmodule_injective
    have hmap (k : ℕ) : (seq k).map Rbar.val.toLinearMap =
        (endSubalgebra (I ^ k) (hI.pow k)).toSubmodule :=
      Submodule.map_comap_eq_self fun x hx ↦
        ⟨⟨x, endSubalgebra_le_integralClosure (hI.pow k) hx⟩, rfl⟩
    rw [← hmap m, ← hN m hm, hmap N]
  have htop : lipmanBlowup I hI = endSubalgebra (I ^ N) (hI.pow N) :=
    le_antisymm
      (iSup_le fun k ↦ (endSubalgebra_pow_mono hI (le_max_right N k)).trans
        (heq (max N k) (le_max_left N k)).le)
      (endSubalgebra_pow_le_lipmanBlowup I hI N)
  exact ⟨N, fun n hn ↦ (heq n hn).trans htop.symm⟩

/-- Over a Noetherian ring `R` with module-finite `integralClosure R Q`, `lipmanBlowup I hI` is a
finite `R`-module. -/
theorem finite_lipmanBlowup [IsNoetherianRing R] [Module.Finite R ↥(integralClosure R Q)]
    (I : FractionalIdeal R⁰ Q) (hI : IsRegular I) :
    Module.Finite R ↥(lipmanBlowup I hI) := by
  let Rbar := integralClosure R Q
  have : IsNoetherian R ↥Rbar := isNoetherian_of_isNoetherianRing_of_finite R ↥Rbar
  have hle : lipmanBlowup I hI ≤ Rbar := lipmanBlowup_le_integralClosure hI
  let ι := (Subalgebra.inclusion hle).toLinearMap
  have hι : Function.Injective ι := Subalgebra.inclusion_injective hle
  have : IsNoetherian R ↥(lipmanBlowup I hI) :=
    isNoetherian_of_linearEquiv (LinearEquiv.ofInjective ι hι).symm
  exact Module.IsNoetherian.finite R ↥(lipmanBlowup I hI)

end LipmanBlowup

/-! ### 3. Lipman's Principal-Reduction Formula -/

section PrincipalReduction

variable {R Q : Type*} [CommRing R] [CommRing Q] [Algebra R Q] [IsFractionRing R Q]

omit [IsFractionRing R Q] in
private lemma unit_pow_mem_pow {I : FractionalIdeal R⁰ Q} {u : Q} (hu : u ∈ I) :
    ∀ n : ℕ, u ^ n ∈ I ^ n
  | 0 => by rw [pow_zero, pow_zero]; exact one_mem_one R⁰
  | n + 1 => by rw [pow_succ, pow_succ]; exact mul_mem_mul (unit_pow_mem_pow hu n) hu

private lemma mem_spanSingleton_unit_mul_iff' {I : FractionalIdeal R⁰ Q} (u : Qˣ) {x : Q} :
    x ∈ spanSingleton R⁰ (u : Q) * I ↔ (↑u⁻¹ : Q) * x ∈ I := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by
    simpa [← mul_assoc] using mul_mem_mul (mem_spanSingleton_self R⁰ (u : Q)) hx⟩
  have hx' : x ∈ (spanSingleton R⁰ (u : Q) : Submodule R Q) * (I : Submodule R Q) := by
    rwa [← coeToSubmodule_mul]
  rw [coeToSubmodule_spanSingleton, Submodule.span_singleton_mul,
    Submodule.mem_smul_pointwise_iff_exists] at hx'
  obtain ⟨y, hyI, rfl⟩ := hx'
  simpa [smul_eq_mul, ← mul_assoc] using hyI

/-- If `I ^ (n + 1) = u R * I ^ n` for `u : Qˣ`, then `I ^ (n + k) = u ^ k R * I ^ n` for all
`k : ℕ`. -/
theorem pow_add_eq_spanSingleton_pow_mul {I : FractionalIdeal R⁰ Q} {u : Qˣ} {n : ℕ}
    (hred : I ^ (n + 1) = spanSingleton R⁰ (u : Q) * I ^ n) :
    ∀ k : ℕ, I ^ (n + k) = spanSingleton R⁰ ((u ^ k : Qˣ) : Q) * I ^ n
  | 0 => by simp
  | k + 1 => by
    calc I ^ (n + (k + 1)) = I ^ (n + k) * I := by rw [← add_assoc, pow_succ]
      _ = (spanSingleton R⁰ ((u ^ k : Qˣ) : Q) * I ^ n) * I := by
          rw [pow_add_eq_spanSingleton_pow_mul hred k]
      _ = spanSingleton R⁰ ((u ^ k : Qˣ) : Q) * I ^ (n + 1) := by rw [mul_assoc, ← pow_succ]
      _ = spanSingleton R⁰ ((u ^ k : Qˣ) : Q) * (spanSingleton R⁰ (u : Q) * I ^ n) := by rw [hred]
      _ = spanSingleton R⁰ ((u ^ (k + 1) : Qˣ) : Q) * I ^ n := by
          rw [← mul_assoc, ← map_mul, pow_succ, Units.val_mul]

/-- **Lipman's colon formula for a principal reduction**: if `(u : Q) ∈ I` (`u : Qˣ`) satisfies
`I ^ (n + 1) = u R * I ^ n`, then `(I ^ n :_Q I ^ n) = u⁻ⁿ R * I ^ n`. -/
theorem colon_pow_self_eq_of_pow_succ_eq_spanSingleton_mul {I : FractionalIdeal R⁰ Q}
    (hI : IsRegular I) {u : Qˣ} (huI : (u : Q) ∈ I) {n : ℕ}
    (hred : I ^ (n + 1) = spanSingleton R⁰ (u : Q) * I ^ n) :
    colon (I ^ n) (I ^ n) (hI.pow n) = spanSingleton R⁰ (↑(u ^ n)⁻¹ : Q) * I ^ n := by
  refine le_antisymm ?_ ?_
  · intro q hq
    rw [mem_spanSingleton_unit_mul_iff' (u ^ n)⁻¹, inv_inv, mul_comm]
    exact mem_colon_iff.mp hq ((u ^ n : Qˣ) : Q)
      (Units.val_pow_eq_pow_val u n ▸ unit_pow_mem_pow huI n)
  · rw [le_colon_iff (hI.pow n), mul_assoc, ← pow_add,
      pow_add_eq_spanSingleton_pow_mul hred n, ← mul_assoc, ← map_mul, Units.inv_mul, map_one,
      one_mul]

/-- If `I ^ (n + 1) = u R * I ^ n` (`u : Qˣ`), then
`endSubalgebra (I ^ m) = endSubalgebra (I ^ n)` for every `m ≥ n`. -/
theorem endSubalgebra_pow_eq_of_pow_succ_eq_spanSingleton_mul {I : FractionalIdeal R⁰ Q}
    (hI : IsRegular I) {u : Qˣ} {n m : ℕ}
    (hred : I ^ (n + 1) = spanSingleton R⁰ (u : Q) * I ^ n) (hnm : n ≤ m) :
    endSubalgebra (I ^ m) (hI.pow m) = endSubalgebra (I ^ n) (hI.pow n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  exact (endSubalgebra_congr _ ((hI.pow n).spanSingleton_mul (u ^ k))
    (pow_add_eq_spanSingleton_pow_mul hred k)).trans
    (endSubalgebra_spanSingleton_mul (I ^ n) (hI.pow n) (u ^ k))

/-- If `I ^ (n + 1) = u R * I ^ n` (`u : Qˣ`), then
`lipmanBlowup I hI = endSubalgebra (I ^ n) _`. -/
theorem lipmanBlowup_eq_of_pow_succ_eq_spanSingleton_mul {I : FractionalIdeal R⁰ Q}
    (hI : IsRegular I) {u : Qˣ} {n : ℕ}
    (hred : I ^ (n + 1) = spanSingleton R⁰ (u : Q) * I ^ n) :
    lipmanBlowup I hI = endSubalgebra (I ^ n) (hI.pow n) :=
  le_antisymm
    (iSup_le fun k ↦ (endSubalgebra_pow_mono hI (le_max_right n k)).trans
      (endSubalgebra_pow_eq_of_pow_succ_eq_spanSingleton_mul hI hred (le_max_left n k)).le)
    (endSubalgebra_pow_le_lipmanBlowup I hI n)

/-- **Lipman's blowup formula**: if `(u : Q) ∈ I` (`u : Qˣ`) satisfies `I ^ (n + 1) = u R * I ^ n`,
then `Subalgebra.toSubmodule (lipmanBlowup I hI) = u⁻ⁿ I ^ n`. -/
theorem lipmanBlowup_toSubmodule_of_pow_succ_eq_spanSingleton_mul {I : FractionalIdeal R⁰ Q}
    (hI : IsRegular I) {u : Qˣ} (huI : (u : Q) ∈ I) {n : ℕ}
    (hred : I ^ (n + 1) = spanSingleton R⁰ (u : Q) * I ^ n) :
    Subalgebra.toSubmodule (lipmanBlowup I hI) =
      ((spanSingleton R⁰ (↑(u ^ n)⁻¹ : Q) * I ^ n : FractionalIdeal R⁰ Q) : Submodule R Q) := by
  rw [lipmanBlowup_eq_of_pow_succ_eq_spanSingleton_mul hI hred, endSubalgebra_toSubmodule,
    colon_pow_self_eq_of_pow_succ_eq_spanSingleton_mul hI huI hred]

/-- Explicit `R`-linear isomorphism `↥(lipmanBlowup I hI) ≃ₗ[R] ↥((I : Submodule R Q) ^ n)` induced
by multiplication by `u ^ n` when `(u : Q) ∈ I` and `I ^ (n + 1) = u R * I ^ n`. -/
noncomputable def lipmanBlowupLinearEquivPow {I : FractionalIdeal R⁰ Q} (hI : IsRegular I)
    {u : Qˣ} (huI : (u : Q) ∈ I) {n : ℕ}
    (hred : I ^ (n + 1) = spanSingleton R⁰ (u : Q) * I ^ n) :
    ↥(lipmanBlowup I hI) ≃ₗ[R] ↥((I : Submodule R Q) ^ n) where
  toFun x := ⟨((u ^ n : Qˣ) : Q) * (x : Q), by
    have hsub := lipmanBlowup_toSubmodule_of_pow_succ_eq_spanSingleton_mul hI huI hred
    have hx : (x : Q) ∈ spanSingleton R⁰ (↑(u ^ n)⁻¹ : Q) * I ^ n :=
      mem_coeToSubmodule.mp (hsub ▸ x.2)
    rw [← coeToSubmodule_pow, mem_coeToSubmodule]
    simpa only [inv_inv] using (mem_spanSingleton_unit_mul_iff' (u ^ n)⁻¹).mp hx⟩
  invFun y := ⟨(↑(u ^ n)⁻¹ : Q) * (y : Q), by
    change (↑(u ^ n)⁻¹ : Q) * (y : Q) ∈ Subalgebra.toSubmodule (lipmanBlowup I hI)
    rw [lipmanBlowup_toSubmodule_of_pow_succ_eq_spanSingleton_mul hI huI hred]
    have hy : (y : Q) ∈ I ^ n := by rw [← mem_coeToSubmodule, coeToSubmodule_pow]; exact y.2
    exact mem_coeToSubmodule.mpr ((mem_spanSingleton_unit_mul_iff' (u ^ n)⁻¹).mpr (by
      rw [inv_inv, ← mul_assoc, Units.mul_inv, one_mul]; exact hy))⟩
  left_inv x := Subtype.ext (by
    change (↑(u ^ n)⁻¹ : Q) * (((u ^ n : Qˣ) : Q) * (x : Q)) = (x : Q)
    rw [← mul_assoc, Units.inv_mul, one_mul])
  right_inv y := Subtype.ext (by
    change ((u ^ n : Qˣ) : Q) * ((↑(u ^ n)⁻¹ : Q) * (y : Q)) = (y : Q)
    rw [← mul_assoc, Units.mul_inv, one_mul])
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' r x := Subtype.ext (by
    change ((u ^ n : Qˣ) : Q) * (r • (x : Q)) = r • (((u ^ n : Qˣ) : Q) * (x : Q))
    rw [mul_smul_comm])

@[simp, grind =] theorem lipmanBlowupLinearEquivPow_apply {I : FractionalIdeal R⁰ Q}
    (hI : IsRegular I) {u : Qˣ} (huI : (u : Q) ∈ I) {n : ℕ}
    (hred : I ^ (n + 1) = spanSingleton R⁰ (u : Q) * I ^ n) (x : ↥(lipmanBlowup I hI)) :
    (lipmanBlowupLinearEquivPow hI huI hred x : Q) = ((u ^ n : Qˣ) : Q) * (x : Q) := by rfl

/-- Reduction-number-one criterion: if `I ^ 2 = u R * I` (`u : Qˣ`), then `I` is Lipman stable. -/
theorem isLipmanStable_of_pow_two_eq_spanSingleton_mul {I : FractionalIdeal R⁰ Q}
    (hI : IsRegular I) {u : Qˣ} (hred : I ^ 2 = spanSingleton R⁰ (u : Q) * I) :
    IsLipmanStable I hI := by
  have hred' : I ^ (1 + 1) = spanSingleton R⁰ (u : Q) * I ^ 1 := by simpa only [pow_one] using hred
  exact (isLipmanStable_def I hI).mpr
    ((lipmanBlowup_eq_of_pow_succ_eq_spanSingleton_mul hI hred').trans
      (endSubalgebra_congr (hI.pow 1) hI (pow_one I)))

end PrincipalReduction

end PaperLib.FractionalIdeal

namespace PaperLib.Module

open _root_.Module

/-- Over any commutative ring `R`, `Module.traceIdeal R ↥(I ^ n) ≤ Module.traceIdeal R ↥I` for
every ideal `I` and every `n ≥ 1`. -/
theorem traceIdeal_pow_le {R : Type*} [CommRing R] (I : Ideal R) {n : ℕ} (hn : 1 ≤ n) :
    _root_.Module.traceIdeal R ↥(I ^ n) ≤ _root_.Module.traceIdeal R ↥I := by
  rw [_root_.Module.traceIdeal_le_iff]
  intro φ z
  have hpow : I ^ n = I * I ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  let S : Submodule R R := Submodule.map (I ^ n).subtype
    (Submodule.comap φ (_root_.Module.traceIdeal R ↥I))
  have hle : (I ^ n : Submodule R R) ≤ S := by
    rw [hpow, Ideal.mul_le]
    intro x hx y hy
    let ψ : ↥I →ₗ[R] R :=
      { toFun := fun a ↦ φ ⟨a.1 * y, hpow ▸ Ideal.mul_mem_mul a.2 hy⟩
        map_add' := fun a b ↦ by
          rw [← map_add]; exact congrArg φ (Subtype.ext (add_mul a.1 b.1 y))
        map_smul' := fun r a ↦ by
          rw [RingHom.id_apply, ← map_smul]
          exact congrArg φ (Subtype.ext (smul_mul_assoc r a.1 y)) }
    exact Submodule.mem_map.mpr ⟨⟨x * y, hpow ▸ Ideal.mul_mem_mul hx hy⟩,
      _root_.Module.apply_mem_traceIdeal ψ ⟨x, hx⟩, rfl⟩
  obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.mp (hle z.2)
  exact (Subtype.ext hwz : w = z) ▸ hw

end PaperLib.Module

/-! ### 4. Birational Overring Conductor–Trace Theorem -/

namespace PaperLib.Subalgebra

open _root_.Subalgebra

section BirationalConductor

/-- The conductor of the bottom `R`-subalgebra `⊥` of any commutative `R`-algebra `A` is `⊤`. -/
theorem conductor_bot {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] :
    TauCeti.Algebra.conductor R ↥(⊥ : Subalgebra R A) = ⊤ := by
  rw [TauCeti.Algebra.conductor_eq_top_iff]
  rintro ⟨x, hx⟩
  obtain ⟨r, rfl⟩ := Algebra.mem_bot.mp hx
  exact ⟨r, rfl⟩

/-- Antitonicity of `TauCeti.Algebra.conductor` with respect to subalgebra inclusion `S ≤ T`. -/
theorem conductor_antitone {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {S T : Subalgebra R A} (h : S ≤ T) :
    TauCeti.Algebra.conductor R ↥T ≤ TauCeti.Algebra.conductor R ↥S := by
  intro r hr
  rw [TauCeti.Algebra.mem_conductor_iff] at hr ⊢
  intro b
  obtain ⟨c, hc⟩ := hr ⟨b.1, h b.2⟩
  exact ⟨c, Subtype.ext (by
    simpa only [_root_.Subalgebra.coe_mul, _root_.Subalgebra.coe_algebraMap] using
      congrArg Subtype.val hc)⟩

variable {R Q : Type*} [CommRing R] [CommRing Q] [Algebra R Q]

/-- View an `R`-subalgebra `S` of `Q` with fractional underlying submodule as a fractional ideal. -/
def toFractionalIdeal (S : Subalgebra R Q)
    (hS : IsFractional R⁰ (_root_.Subalgebra.toSubmodule S)) : FractionalIdeal R⁰ Q :=
  ⟨_root_.Subalgebra.toSubmodule S, hS⟩

@[simp, grind =] theorem coe_toFractionalIdeal (S : Subalgebra R Q)
    (hS : IsFractional R⁰ (_root_.Subalgebra.toSubmodule S)) :
    ((toFractionalIdeal S hS : FractionalIdeal R⁰ Q) : Submodule R Q) =
      _root_.Subalgebra.toSubmodule S := by rfl

@[simp, grind =] theorem mem_toFractionalIdeal_iff (S : Subalgebra R Q)
    (hS : IsFractional R⁰ (_root_.Subalgebra.toSubmodule S)) {x : Q} :
    x ∈ toFractionalIdeal S hS ↔ x ∈ S := by rfl

variable [IsFractionRing R Q]

/-- Every module-finite `R`-subalgebra `S` of `Q` has fractional underlying `R`-submodule. -/
theorem isFractional_toSubmodule_of_finite (S : Subalgebra R Q) [_root_.Module.Finite R ↥S] :
    IsFractional R⁰ (_root_.Subalgebra.toSubmodule S) :=
  _root_.FractionalIdeal.isFractional_of_fg
    (_root_.Module.Finite.iff_fg.mp
      (_root_.Module.Finite.equiv (_root_.Subalgebra.toSubmoduleEquiv S).symm))

/-- Because `1 ∈ S`, `toFractionalIdeal S hS` is a regular fractional ideal. -/
theorem isRegular_toFractionalIdeal (S : Subalgebra R Q)
    (hS : IsFractional R⁰ (_root_.Subalgebra.toSubmodule S)) :
    PaperLib.FractionalIdeal.IsRegular (toFractionalIdeal S hS) :=
  PaperLib.FractionalIdeal.isRegular_iff_exists_isUnit.mpr
    ⟨1, (mem_toFractionalIdeal_iff S hS).mpr S.one_mem, isUnit_one⟩

/-- For any `R`-subalgebra `S` of `Q` whose underlying `R`-submodule is fractional, the fractional
ideal of `TauCeti.Algebra.conductor R ↥S` coincides with `(1 :_Q S)`. -/
theorem coeIdeal_conductor_eq_colon (S : Subalgebra R Q)
    (hS : IsFractional R⁰ (_root_.Subalgebra.toSubmodule S)) :
    ((TauCeti.Algebra.conductor R ↥S : Ideal R) : FractionalIdeal R⁰ Q) =
      PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q) (toFractionalIdeal S hS)
        (isRegular_toFractionalIdeal S hS) := by
  ext x
  rw [_root_.FractionalIdeal.mem_coeIdeal, PaperLib.FractionalIdeal.mem_colon_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, rfl⟩ y hy
    obtain ⟨c, hc⟩ := (TauCeti.Algebra.mem_conductor_iff.mp ha)
      ⟨y, (mem_toFractionalIdeal_iff S hS).mp hy⟩
    exact (_root_.FractionalIdeal.mem_one_iff R⁰).mpr
      ⟨c, by simpa only [_root_.Subalgebra.coe_mul, _root_.Subalgebra.coe_algebraMap] using
        congrArg Subtype.val hc⟩
  · intro hx
    obtain ⟨a, ha⟩ := (_root_.FractionalIdeal.mem_one_iff R⁰).mp
      (hx 1 ((mem_toFractionalIdeal_iff S hS).mpr S.one_mem))
    have hax : algebraMap R Q a = x := ha.trans (mul_one x)
    refine ⟨a, TauCeti.Algebra.mem_conductor_iff.mpr fun y ↦ ?_, hax⟩
    obtain ⟨c, hc⟩ := (_root_.FractionalIdeal.mem_one_iff R⁰).mp
      (hx y.1 ((mem_toFractionalIdeal_iff S hS).mpr y.2))
    refine ⟨c, Subtype.ext ?_⟩
    simpa only [_root_.Subalgebra.coe_mul, _root_.Subalgebra.coe_algebraMap, hax] using hc

/-- **Birational overring trace–conductor theorem** (Kobayashi–Takahashi): for every `R`-subalgebra
`S` of `Q` whose underlying `R`-submodule is fractional, `Module.traceIdeal R ↥S` equals the
conductor `TauCeti.Algebra.conductor R ↥S`. -/
theorem traceIdeal_eq_conductor (S : Subalgebra R Q)
    (hS : IsFractional R⁰ (_root_.Subalgebra.toSubmodule S)) :
    _root_.Module.traceIdeal R ↥S = TauCeti.Algebra.conductor R ↥S := by
  let SF : FractionalIdeal R⁰ Q := toFractionalIdeal S hS
  have hSF : PaperLib.FractionalIdeal.IsRegular SF := isRegular_toFractionalIdeal S hS
  let e1 : R ≃ₗ[R] ↥((1 : FractionalIdeal R⁰ Q) : Submodule R Q) :=
    LinearEquiv.ofBijective
      ({ toFun := fun r ↦ ⟨algebraMap R Q r, _root_.FractionalIdeal.coe_mem_one R⁰ r⟩
         map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
         map_smul' := fun r x ↦ Subtype.ext (by
           change algebraMap R Q (r * x) = r • algebraMap R Q x
           rw [map_mul, Algebra.smul_def]) } :
        R →ₗ[R] ↥((1 : FractionalIdeal R⁰ Q) : Submodule R Q))
      ⟨fun _ _ h ↦ IsFractionRing.injective R Q (congrArg Subtype.val h), fun y ↦ by
        obtain ⟨r, hr⟩ := (_root_.FractionalIdeal.mem_one_iff R⁰).mp y.2
        exact ⟨r, Subtype.ext hr⟩⟩
  let eHom := PaperLib.FractionalIdeal.colonLinearEquivHom (1 : FractionalIdeal R⁰ Q) SF hSF
  refine le_antisymm ?_ ?_
  · rw [_root_.Module.traceIdeal_le_iff]
    intro φ s
    let ψ : ↥(SF : Submodule R Q) →ₗ[R] ↥((1 : FractionalIdeal R⁰ Q) : Submodule R Q) :=
      (e1.toLinearMap.comp φ).comp (_root_.Subalgebra.toSubmoduleEquiv S).toLinearMap
    let q := eHom.symm ψ
    have hq_mul (y : ↥S) : (q : Q) * (y : Q) = algebraMap R Q (φ y) :=
      PaperLib.FractionalIdeal.colonLinearEquivHom_symm_mul 1 SF hSF ψ ⟨y.1, y.2⟩
    rw [TauCeti.Algebra.mem_conductor_iff]
    intro b
    refine ⟨φ (s * b), Subtype.ext ?_⟩
    calc (algebraMap R ↥S (φ (s * b)) : Q)
        = algebraMap R Q (φ (s * b)) := rfl
      _ = (q : Q) * ((s * b : ↥S) : Q) := (hq_mul (s * b)).symm
      _ = ((q : Q) * (s : Q)) * (b : Q) := by rw [_root_.Subalgebra.coe_mul, mul_assoc]
      _ = algebraMap R Q (φ s) * (b : Q) := by rw [hq_mul s]
      _ = ((algebraMap R ↥S (φ s) * b : ↥S) : Q) := rfl
  · intro r hr
    have hx : algebraMap R Q r ∈
        PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q) SF hSF := by
      rw [← coeIdeal_conductor_eq_colon S hS]
      exact _root_.FractionalIdeal.mem_coeIdeal_of_mem R⁰ hr
    let ψ := eHom ⟨algebraMap R Q r, hx⟩
    let φ : ↥S →ₗ[R] R :=
      (e1.symm.toLinearMap.comp ψ).comp (_root_.Subalgebra.toSubmoduleEquiv S).symm.toLinearMap
    have hφ1 : φ 1 = r := IsFractionRing.injective R Q <| by
      have h1 : (e1 (φ 1) : Q) = (ψ ⟨1, S.one_mem⟩ : Q) := by
        change (e1 (e1.symm (ψ ((_root_.Subalgebra.toSubmoduleEquiv S).symm 1))) : Q) = _
        rw [e1.apply_symm_apply]; rfl
      exact h1.trans (mul_one (algebraMap R Q r))
    exact hφ1 ▸ _root_.Module.apply_mem_traceIdeal φ 1

/-- Every module-finite `R`-subalgebra `S` of `Q` satisfies
`Module.traceIdeal R ↥S = TauCeti.Algebra.conductor R ↥S`. -/
theorem traceIdeal_eq_conductor_of_finite (S : Subalgebra R Q) [_root_.Module.Finite R ↥S] :
    _root_.Module.traceIdeal R ↥S = TauCeti.Algebra.conductor R ↥S :=
  traceIdeal_eq_conductor S (isFractional_toSubmodule_of_finite S)

end BirationalConductor

end PaperLib.Subalgebra

namespace PaperLib.FractionalIdeal

/-- Over a Noetherian ring `R` with module-finite `integralClosure R Q`, the trace ideal of
`lipmanBlowup I hI` equals `TauCeti.Algebra.conductor R ↥(lipmanBlowup I hI)`. -/
theorem traceIdeal_lipmanBlowup_eq_conductor {R Q : Type*} [CommRing R] [CommRing Q] [Algebra R Q]
    [IsFractionRing R Q] [IsNoetherianRing R] [_root_.Module.Finite R ↥(integralClosure R Q)]
    (I : FractionalIdeal R⁰ Q) (hI : IsRegular I) :
    _root_.Module.traceIdeal R ↥(lipmanBlowup I hI) =
      TauCeti.Algebra.conductor R ↥(lipmanBlowup I hI) := by
  have : _root_.Module.Finite R ↥(lipmanBlowup I hI) := finite_lipmanBlowup I hI
  exact PaperLib.Subalgebra.traceIdeal_eq_conductor_of_finite (lipmanBlowup I hI)

end PaperLib.FractionalIdeal

/-! ### 5. Integral-Ideal Blowup Overrings, Conductors, and Principal Reductions -/

namespace PaperLib.Ideal

open _root_.Ideal

section IntegralIdealBlowup

variable {R : Type*} [CommRing R]

/-- Every power `I ^ n` of a regular ideal `I : Ideal R` is regular in `FractionRing R`. -/
theorem isRegular_pow {I : Ideal R}
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R)))
    (n : ℕ) :
    PaperLib.FractionalIdeal.IsRegular
      ((I ^ n : Ideal R) : FractionalIdeal R⁰ (FractionRing R)) := by
  rw [_root_.FractionalIdeal.coeIdeal_pow]; exact hI.pow n

/-- Endomorphism `R`-subalgebra `(I :_Q I)` of a regular integral ideal `I : Ideal R`. -/
noncomputable def endSubalgebra (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R))) :
    Subalgebra R (FractionRing R) :=
  PaperLib.FractionalIdeal.endSubalgebra (I : FractionalIdeal R⁰ (FractionRing R)) hI

theorem endSubalgebra_def (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R))) :
    endSubalgebra I hI =
      PaperLib.FractionalIdeal.endSubalgebra (I : FractionalIdeal R⁰ (FractionRing R)) hI := by rfl

/-- Compatibility of `PaperLib.Ideal.endSubalgebra` with powers `I ^ n`. -/
theorem endSubalgebra_pow (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R))) (n : ℕ) :
    endSubalgebra (I ^ n) (isRegular_pow hI n) =
      PaperLib.FractionalIdeal.endSubalgebra
        ((I : FractionalIdeal R⁰ (FractionRing R)) ^ n) (hI.pow n) :=
  PaperLib.FractionalIdeal.endSubalgebra_congr _ _
    (_root_.FractionalIdeal.coeIdeal_pow R⁰ (FractionRing R) I n)

/-- Lipman blowup subalgebra `R^I` of a regular integral ideal `I : Ideal R` in `FractionRing R`. -/
noncomputable def lipmanBlowup (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R))) :
    Subalgebra R (FractionRing R) :=
  PaperLib.FractionalIdeal.lipmanBlowup (I : FractionalIdeal R⁰ (FractionRing R)) hI

theorem lipmanBlowup_def (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R))) :
    lipmanBlowup I hI =
      PaperLib.FractionalIdeal.lipmanBlowup (I : FractionalIdeal R⁰ (FractionRing R)) hI := by rfl

/-- The **blowup conductor** `b(I) = co(R, R^I)` of a regular integral ideal `I : Ideal R`. -/
noncomputable def blowupConductor (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R))) :
    Ideal R :=
  TauCeti.Algebra.conductor R ↥(lipmanBlowup I hI)

theorem blowupConductor_def (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R))) :
    blowupConductor I hI = TauCeti.Algebra.conductor R ↥(lipmanBlowup I hI) := by rfl

/-- Lipman stability `R^I = (I :_Q I)` for a regular integral ideal `I : Ideal R`. -/
def IsLipmanStable (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R))) : Prop :=
  PaperLib.FractionalIdeal.IsLipmanStable (I : FractionalIdeal R⁰ (FractionRing R)) hI

theorem isLipmanStable_def (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R))) :
    IsLipmanStable I hI ↔ lipmanBlowup I hI = endSubalgebra I hI := by rfl

@[grind =] theorem isLipmanStable_iff {I : Ideal R}
    {hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R))} :
    IsLipmanStable I hI ↔
      ∀ n : ℕ, endSubalgebra (I ^ n) (isRegular_pow hI n) ≤ endSubalgebra I hI :=
  (PaperLib.FractionalIdeal.isLipmanStable_iff (hI := hI)).trans
    (forall_congr' fun n ↦ by rw [endSubalgebra_pow I hI n, endSubalgebra_def I hI])

/-- `endSubalgebra I hI` lies inside `lipmanBlowup I hI`. -/
theorem endSubalgebra_le_lipmanBlowup (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R))) :
    endSubalgebra I hI ≤ lipmanBlowup I hI :=
  PaperLib.FractionalIdeal.endSubalgebra_le_lipmanBlowup _ hI

@[simp, grind =] theorem endSubalgebra_top
    (h : PaperLib.FractionalIdeal.IsRegular
      ((⊤ : Ideal R) : FractionalIdeal R⁰ (FractionRing R))) :
    endSubalgebra (⊤ : Ideal R) h = ⊥ :=
  (PaperLib.FractionalIdeal.endSubalgebra_congr h PaperLib.FractionalIdeal.isRegular_one
    (_root_.FractionalIdeal.coeIdeal_top R⁰)).trans PaperLib.FractionalIdeal.endSubalgebra_one

@[simp, grind =] theorem lipmanBlowup_top
    (h : PaperLib.FractionalIdeal.IsRegular
      ((⊤ : Ideal R) : FractionalIdeal R⁰ (FractionRing R))) :
    lipmanBlowup (⊤ : Ideal R) h = ⊥ :=
  (PaperLib.FractionalIdeal.lipmanBlowup_congr h PaperLib.FractionalIdeal.isRegular_one
    (_root_.FractionalIdeal.coeIdeal_top R⁰)).trans PaperLib.FractionalIdeal.lipmanBlowup_one

@[simp, grind =] theorem blowupConductor_top
    (h : PaperLib.FractionalIdeal.IsRegular
      ((⊤ : Ideal R) : FractionalIdeal R⁰ (FractionRing R))) :
    blowupConductor (⊤ : Ideal R) h = ⊤ := by
  rw [blowupConductor_def, lipmanBlowup_top, PaperLib.Subalgebra.conductor_bot]

/-- The unit ideal `⊤` is Lipman stable. -/
theorem isLipmanStable_top
    (h : PaperLib.FractionalIdeal.IsRegular
      ((⊤ : Ideal R) : FractionalIdeal R⁰ (FractionRing R))) :
    IsLipmanStable (⊤ : Ideal R) h := by
  rw [isLipmanStable_def, lipmanBlowup_top, endSubalgebra_top]

/-- Over a Noetherian ring `R`, `lipmanBlowup I hI ≤ integralClosure R (FractionRing R)`. -/
theorem lipmanBlowup_le_integralClosure [IsNoetherianRing R] (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R))) :
    lipmanBlowup I hI ≤ integralClosure R (FractionRing R) :=
  PaperLib.FractionalIdeal.lipmanBlowup_le_integralClosure hI

/-- Over a Noetherian ring `R`, `co(R, Rbar) ≤ blowupConductor I hI`. -/
theorem conductor_integralClosure_le_blowupConductor [IsNoetherianRing R] (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R))) :
    TauCeti.Algebra.conductor R ↥(integralClosure R (FractionRing R)) ≤ blowupConductor I hI :=
  PaperLib.Subalgebra.conductor_antitone (lipmanBlowup_le_integralClosure I hI)

/-- Stabilization of `endSubalgebra (I ^ n)` when `R` is Noetherian and `Rbar` is module-finite. -/
theorem exists_endSubalgebra_pow_eq_lipmanBlowup [IsNoetherianRing R]
    [_root_.Module.Finite R ↥(integralClosure R (FractionRing R))] (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R))) :
    ∃ N : ℕ, ∀ n ≥ N, endSubalgebra (I ^ n) (isRegular_pow hI n) = lipmanBlowup I hI := by
  obtain ⟨N, hN⟩ := PaperLib.FractionalIdeal.exists_endSubalgebra_pow_eq_lipmanBlowup
    (I : FractionalIdeal R⁰ (FractionRing R)) hI
  exact ⟨N, fun n hn ↦ (endSubalgebra_pow I hI n).trans (hN n hn)⟩

/-- Module-finiteness of `lipmanBlowup I hI` when `R` is Noetherian and `Rbar` is module-finite. -/
theorem finite_lipmanBlowup [IsNoetherianRing R]
    [_root_.Module.Finite R ↥(integralClosure R (FractionRing R))] (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R))) :
    _root_.Module.Finite R ↥(lipmanBlowup I hI) :=
  PaperLib.FractionalIdeal.finite_lipmanBlowup (I : FractionalIdeal R⁰ (FractionRing R)) hI

/-- `blowupConductor I hI = Module.traceIdeal R ↥(lipmanBlowup I hI)` when `R` is Noetherian and
`Rbar` is module-finite. -/
theorem blowupConductor_eq_traceIdeal_lipmanBlowup [IsNoetherianRing R]
    [_root_.Module.Finite R ↥(integralClosure R (FractionRing R))] (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R))) :
    blowupConductor I hI = _root_.Module.traceIdeal R ↥(lipmanBlowup I hI) :=
  (PaperLib.FractionalIdeal.traceIdeal_lipmanBlowup_eq_conductor
    (I : FractionalIdeal R⁰ (FractionRing R)) hI).symm

/-- Regularity of `blowupConductor I hI` when `R` is Noetherian and `Rbar` is module-finite. -/
theorem isRegular_blowupConductor [IsNoetherianRing R]
    [_root_.Module.Finite R ↥(integralClosure R (FractionRing R))] (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R))) :
    PaperLib.FractionalIdeal.IsRegular
      ((blowupConductor I hI : Ideal R) : FractionalIdeal R⁰ (FractionRing R)) :=
  (TauCeti.Algebra.isRegular_coeIdeal_conductor_integralClosure R).mono
    ((_root_.FractionalIdeal.coeIdeal_le_coeIdeal (FractionRing R)).mpr
      (conductor_integralClosure_le_blowupConductor I hI))

/-- Over an analytically reduced Noetherian local ring `R` of dimension at most `1`,
`lipmanBlowup I hI` is a finite `R`-module. -/
theorem finite_lipmanBlowup_of_isAnalyticallyReduced [IsNoetherianRing R] [IsLocalRing R]
    [Ring.KrullDimLE 1 R] (hred : IsLocalRing.IsAnalyticallyReduced R) (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R))) :
    _root_.Module.Finite R ↥(lipmanBlowup I hI) := by
  have := hred.finite_integralClosure
  exact finite_lipmanBlowup I hI

/-- Over an analytically reduced Noetherian local ring `R` of dimension at most `1`,
`endSubalgebra (I ^ n)` stabilizes to `lipmanBlowup I hI` for `n ≫ 0`. -/
theorem exists_endSubalgebra_pow_eq_lipmanBlowup_of_isAnalyticallyReduced [IsNoetherianRing R]
    [IsLocalRing R] [Ring.KrullDimLE 1 R] (hred : IsLocalRing.IsAnalyticallyReduced R)
    (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R))) :
    ∃ N : ℕ, ∀ n ≥ N, endSubalgebra (I ^ n) (isRegular_pow hI n) = lipmanBlowup I hI := by
  have := hred.finite_integralClosure
  exact exists_endSubalgebra_pow_eq_lipmanBlowup I hI

/-- Over an analytically reduced Noetherian local ring `R` of dimension at most `1`,
`blowupConductor I hI = Module.traceIdeal R ↥(lipmanBlowup I hI)`. -/
theorem blowupConductor_eq_traceIdeal_of_isAnalyticallyReduced [IsNoetherianRing R] [IsLocalRing R]
    [Ring.KrullDimLE 1 R] (hred : IsLocalRing.IsAnalyticallyReduced R) (I : Ideal R)
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R))) :
    blowupConductor I hI = _root_.Module.traceIdeal R ↥(lipmanBlowup I hI) := by
  have := hred.finite_integralClosure
  exact blowupConductor_eq_traceIdeal_lipmanBlowup I hI

end IntegralIdealBlowup

section IdealPrincipalReduction

variable {R : Type*} [CommRing R]

private lemma coeIdeal_pow_succ_eq_spanSingleton_mul {I : Ideal R} {a : R} (ha0 : a ∈ R⁰) {n : ℕ}
    (hred : I ^ (n + 1) = _root_.Ideal.span {a} * I ^ n) :
    (I : FractionalIdeal R⁰ (FractionRing R)) ^ (n + 1) =
      _root_.FractionalIdeal.spanSingleton R⁰
        (((IsLocalization.map_units (FractionRing R) ⟨a, ha0⟩).unit : FractionRing R)) *
        (I : FractionalIdeal R⁰ (FractionRing R)) ^ n := by
  rw [← _root_.FractionalIdeal.coeIdeal_pow, hred, _root_.FractionalIdeal.coeIdeal_mul,
    _root_.FractionalIdeal.coeIdeal_span_singleton, _root_.FractionalIdeal.coeIdeal_pow]
  rfl

/-- Explicit fractional-ideal formula `Subalgebra.toSubmodule (lipmanBlowup I hI) = a⁻ⁿ I ^ n`
when `a ∈ I ∩ R⁰` satisfies `I ^ (n + 1) = Ideal.span {a} * I ^ n`. -/
theorem lipmanBlowup_toSubmodule_of_pow_succ_eq_span_singleton_mul {I : Ideal R}
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R)))
    {a : R} (haI : a ∈ I) (ha0 : a ∈ R⁰) {n : ℕ}
    (hred : I ^ (n + 1) = _root_.Ideal.span {a} * I ^ n) :
    _root_.Subalgebra.toSubmodule (lipmanBlowup I hI) =
      ((_root_.FractionalIdeal.spanSingleton R⁰
          ((↑(((IsLocalization.map_units (FractionRing R) ⟨a, ha0⟩).unit) ^ n)⁻¹ :
            FractionRing R)) *
          ((I ^ n : Ideal R) : FractionalIdeal R⁰ (FractionRing R)) :
        FractionalIdeal R⁰ (FractionRing R)) : Submodule R (FractionRing R)) := by
  rw [_root_.FractionalIdeal.coeIdeal_pow]
  exact PaperLib.FractionalIdeal.lipmanBlowup_toSubmodule_of_pow_succ_eq_spanSingleton_mul hI
    (_root_.FractionalIdeal.mem_coeIdeal_of_mem R⁰ haI)
    (coeIdeal_pow_succ_eq_spanSingleton_mul ha0 hred)

/-- If `a ∈ I ∩ R⁰` satisfies `I ^ (n + 1) = Ideal.span {a} * I ^ n`, then
`endSubalgebra (I ^ m) = lipmanBlowup I hI` for all `m ≥ n`. -/
theorem endSubalgebra_pow_eq_lipmanBlowup_of_pow_succ_eq_span_singleton_mul {I : Ideal R}
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R)))
    {a : R} (ha0 : a ∈ R⁰) {n m : ℕ}
    (hred : I ^ (n + 1) = _root_.Ideal.span {a} * I ^ n) (hnm : n ≤ m) :
    endSubalgebra (I ^ m) (isRegular_pow hI m) = lipmanBlowup I hI := by
  have hredF := coeIdeal_pow_succ_eq_spanSingleton_mul ha0 hred
  exact (endSubalgebra_pow I hI m).trans
    ((PaperLib.FractionalIdeal.endSubalgebra_pow_eq_of_pow_succ_eq_spanSingleton_mul hI hredF
      hnm).trans
      (PaperLib.FractionalIdeal.lipmanBlowup_eq_of_pow_succ_eq_spanSingleton_mul hI hredF).symm)

/-- Explicit `R`-linear isomorphism `↥(lipmanBlowup I hI) ≃ₗ[R] ↥(I ^ n)` induced by multiplication
by `a ^ n` whenever `a ∈ I ∩ R⁰` satisfies `I ^ (n + 1) = Ideal.span {a} * I ^ n`. -/
noncomputable def lipmanBlowupLinearEquivPow {I : Ideal R}
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R)))
    {a : R} (haI : a ∈ I) (ha0 : a ∈ R⁰) {n : ℕ}
    (hred : I ^ (n + 1) = _root_.Ideal.span {a} * I ^ n) :
    ↥(lipmanBlowup I hI) ≃ₗ[R] ↥(I ^ n) := by
  let K := FractionRing R
  let J : FractionalIdeal R⁰ K := ((I ^ n : Ideal R) : FractionalIdeal R⁰ K)
  have hpow : (((I : FractionalIdeal R⁰ K) : Submodule R K) ^ n) = (J : Submodule R K) := by
    rw [← _root_.FractionalIdeal.coeToSubmodule_pow, ← _root_.FractionalIdeal.coeIdeal_pow R⁰ K I n]
  let e1 := PaperLib.FractionalIdeal.lipmanBlowupLinearEquivPow hI
    (u := (IsLocalization.map_units K ⟨a, ha0⟩).unit)
    (_root_.FractionalIdeal.mem_coeIdeal_of_mem R⁰ haI)
    (coeIdeal_pow_succ_eq_spanSingleton_mul ha0 hred)
  let e2 : ↥(J : Submodule R K) ≃ₗ[R] ↥(I ^ n) :=
    (LinearEquiv.ofBijective
      ({ toFun := fun x ↦ ⟨algebraMap R K x.1, _root_.FractionalIdeal.mem_coeIdeal_of_mem R⁰ x.2⟩
         map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
         map_smul' := fun r x ↦ Subtype.ext (by
           change algebraMap R K (r * x.1) = r • algebraMap R K x.1
           rw [map_mul, Algebra.smul_def]) } : ↥(I ^ n) →ₗ[R] ↥(J : Submodule R K))
      ⟨fun _ _ h ↦ Subtype.ext (IsFractionRing.injective R K (congrArg Subtype.val h)),
       fun y ↦ by
         obtain ⟨r, hr, hry⟩ := (_root_.FractionalIdeal.mem_coeIdeal R⁰).mp
           (_root_.FractionalIdeal.mem_coeToSubmodule.mp y.2)
         exact ⟨⟨r, hr⟩, Subtype.ext hry⟩⟩).symm
  exact (e1.trans (LinearEquiv.ofEq _ _ hpow)).trans e2

/-- Existence of an `R`-linear isomorphism `↥(lipmanBlowup I hI) ≃ₗ[R] ↥(I ^ n)` for any principal
reduction `I ^ (n + 1) = Ideal.span {a} * I ^ n` with `a ∈ I ∩ R⁰`. -/
theorem nonempty_linearEquiv_lipmanBlowup_pow {I : Ideal R}
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R)))
    {a : R} (haI : a ∈ I) (ha0 : a ∈ R⁰) {n : ℕ}
    (hred : I ^ (n + 1) = _root_.Ideal.span {a} * I ^ n) :
    Nonempty (↥(lipmanBlowup I hI) ≃ₗ[R] ↥(I ^ n)) :=
  ⟨lipmanBlowupLinearEquivPow hI haI ha0 hred⟩

/-- **Blowup-conductor trace identity for principal reductions**: if `a ∈ I ∩ R⁰` satisfies
`I ^ (n + 1) = Ideal.span {a} * I ^ n`, then `blowupConductor I hI = Module.traceIdeal R ↥(I ^ n)`.
-/
theorem blowupConductor_eq_traceIdeal_pow_of_pow_succ_eq_span_singleton_mul {I : Ideal R}
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R)))
    {a : R} (haI : a ∈ I) (ha0 : a ∈ R⁰) {n : ℕ}
    (hred : I ^ (n + 1) = _root_.Ideal.span {a} * I ^ n) :
    blowupConductor I hI = _root_.Module.traceIdeal R ↥(I ^ n) := by
  have hfrac : IsFractional R⁰ (_root_.Subalgebra.toSubmodule (lipmanBlowup I hI)) := by
    rw [lipmanBlowup_toSubmodule_of_pow_succ_eq_span_singleton_mul hI haI ha0 hred]
    exact _root_.FractionalIdeal.isFractional _
  rw [blowupConductor_def, ← PaperLib.Subalgebra.traceIdeal_eq_conductor (lipmanBlowup I hI) hfrac]
  exact _root_.Module.traceIdeal_congr (lipmanBlowupLinearEquivPow hI haI ha0 hred)

/-- **Blowup-conductor trace bound**: whenever `a ∈ I ∩ R⁰` satisfies
`I ^ (n + 1) = Ideal.span {a} * I ^ n`, `blowupConductor I hI ≤ Module.traceIdeal R ↥I`. -/
theorem blowupConductor_le_traceIdeal_of_pow_succ_eq_span_singleton_mul {I : Ideal R}
    (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R)))
    {a : R} (haI : a ∈ I) (ha0 : a ∈ R⁰) {n : ℕ}
    (hred : I ^ (n + 1) = _root_.Ideal.span {a} * I ^ n) :
    blowupConductor I hI ≤ _root_.Module.traceIdeal R ↥I := by
  rw [blowupConductor_eq_traceIdeal_pow_of_pow_succ_eq_span_singleton_mul hI haI ha0 hred]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hI_span : I = _root_.Ideal.span {a} := by
      simpa only [zero_add, pow_one, pow_zero, _root_.Ideal.one_eq_top, _root_.Ideal.mul_top] using
        hred
    have hsurj : ∃ f : ↥I →ₗ[R] R, Function.Surjective f := by
      let e : R ≃ₗ[R] ↥I := LinearEquiv.ofBijective
        ({ toFun := fun r ↦ ⟨r * a, hI_span ▸ _root_.Ideal.mem_span_singleton.mpr ⟨r, mul_comm r a⟩⟩
           map_add' := fun _ _ ↦ Subtype.ext (add_mul _ _ _)
           map_smul' := fun c r ↦ Subtype.ext (by
             change (c * r) * a = c * (r * a); rw [mul_assoc]) } : R →ₗ[R] ↥I)
        ⟨fun r₁ r₂ h ↦ sub_eq_zero.mp <| mem_nonZeroDivisors_iff_right.mp ha0 (r₁ - r₂)
          (by rw [sub_mul, sub_eq_zero]; exact congrArg Subtype.val h),
         fun ⟨y, hy⟩ ↦ by
           obtain ⟨r, rfl⟩ := _root_.Ideal.mem_span_singleton.mp (hI_span ▸ hy)
           exact ⟨r, Subtype.ext (mul_comm r a)⟩⟩
      exact ⟨e.symm.toLinearMap, e.symm.surjective⟩
    rw [_root_.Module.traceIdeal_of_surjective_to_ring hsurj]
    exact le_top
  · exact PaperLib.Module.traceIdeal_pow_le I hn

end IdealPrincipalReduction

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Over `PowerSeries ℚ`, the Lipman blowup subalgebra of the maximal ideal is `⊥`. -/
theorem lipmanBlowup_maximalIdeal_powerSeries_rat :
    lipmanBlowup (IsLocalRing.maximalIdeal (PowerSeries ℚ))
      PaperLib.FractionalIdeal.isRegular_maximalIdeal_powerSeries_rat = ⊥ :=
  PaperLib.FractionalIdeal.lipmanBlowup_eq_bot_of_isIntegrallyClosed
    PaperLib.FractionalIdeal.isRegular_maximalIdeal_powerSeries_rat

/-- Over `PowerSeries ℚ`, the maximal ideal is Lipman stable. -/
theorem isLipmanStable_maximalIdeal_powerSeries_rat :
    IsLipmanStable (IsLocalRing.maximalIdeal (PowerSeries ℚ))
      PaperLib.FractionalIdeal.isRegular_maximalIdeal_powerSeries_rat := by
  rw [isLipmanStable_def, lipmanBlowup_maximalIdeal_powerSeries_rat, endSubalgebra_def,
    PaperLib.FractionalIdeal.endSubalgebra_eq_bot_of_isIntegrallyClosed]

/-- Over `PowerSeries ℚ`, the blowup conductor of the maximal ideal is `⊤`. -/
theorem blowupConductor_maximalIdeal_powerSeries_rat :
    blowupConductor (IsLocalRing.maximalIdeal (PowerSeries ℚ))
      PaperLib.FractionalIdeal.isRegular_maximalIdeal_powerSeries_rat = ⊤ := by
  rw [blowupConductor_def, lipmanBlowup_maximalIdeal_powerSeries_rat,
    PaperLib.Subalgebra.conductor_bot]

private def cuspidalSubalgebra : Subalgebra ℚ (Polynomial ℚ) where
  carrier := {p : Polynomial ℚ | p.coeff 1 = 0}
  mul_mem' {a b} ha hb := by
    change (a * b).coeff 1 = 0
    have ha' : a.coeff 1 = 0 := ha; have hb' : b.coeff 1 = 0 := hb
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero]
    simp [ha', hb']
  one_mem' := by change (1 : Polynomial ℚ).coeff 1 = 0; rw [Polynomial.coeff_one]; simp
  add_mem' {a b} ha hb := by
    change (a + b).coeff 1 = 0
    have ha' : a.coeff 1 = 0 := ha; have hb' : b.coeff 1 = 0 := hb
    simp [ha', hb']
  zero_mem' := by change (0 : Polynomial ℚ).coeff 1 = 0; simp
  algebraMap_mem' c := by change (algebraMap ℚ (Polynomial ℚ) c).coeff 1 = 0; simp

private lemma x_sq_mul_mem_cuspidalSubalgebra (f : Polynomial ℚ) :
    Polynomial.X ^ 2 * f ∈ cuspidalSubalgebra := by
  change (Polynomial.X ^ 2 * f).coeff 1 = 0
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero]
  simp

/-- Non-degenerate singular witness on the cuspidal cubic ring `R = ℚ[X², X³]`: the origin ideal
`I = (X², X³)` is regular and Lipman stable (`I² = X² I`), yet `lipmanBlowup I hI ≠ ⊥` and
`⊥ < blowupConductor I hI < ⊤`. -/
theorem exists_isLipmanStable_lipmanBlowup_ne_bot :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (I : Ideal R)
      (hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R))),
      IsLipmanStable I hI ∧ lipmanBlowup I hI ≠ ⊥ ∧
        blowupConductor I hI ≠ ⊥ ∧ blowupConductor I hI ≠ ⊤ := by
  let R := ↥cuspidalSubalgebra
  let I : Ideal R :=
    RingHom.ker ((Polynomial.evalRingHom 0).comp cuspidalSubalgebra.val.toRingHom)
  have mem_I_iff (r : R) : r ∈ I ↔ Polynomial.X ^ 2 ∣ r.1 := by
    rw [RingHom.mem_ker, RingHom.comp_apply, Polynomial.coe_evalRingHom,
      ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.X_pow_dvd_iff]
    refine ⟨fun h0 d hd ↦ ?_, fun hd ↦ hd 0 (by omega)⟩
    interval_cases d
    · exact h0
    · exact r.2
  let x2 : R := ⟨Polynomial.X ^ 2, by simpa only [mul_one] using x_sq_mul_mem_cuspidalSubalgebra 1⟩
  let x3 : R := ⟨Polynomial.X ^ 3, by
    simpa only [pow_succ] using x_sq_mul_mem_cuspidalSubalgebra Polynomial.X⟩
  have hx2_I : x2 ∈ I := (mem_I_iff x2).mpr dvd_rfl
  have hx2_ne : x2 ≠ 0 := fun h ↦ pow_ne_zero 2 Polynomial.X_ne_zero (congrArg Subtype.val h)
  have hx2_nzd : x2 ∈ R⁰ := mem_nonZeroDivisors_of_ne_zero hx2_ne
  have hI : PaperLib.FractionalIdeal.IsRegular (I : FractionalIdeal R⁰ (FractionRing R)) :=
    (PaperLib.FractionalIdeal.isRegular_coeIdeal_iff I).mpr ⟨x2, hx2_nzd, hx2_I⟩
  have hred : I ^ (1 + 1) = _root_.Ideal.span {x2} * I ^ 1 := by
    change I ^ 2 = _root_.Ideal.span {x2} * I ^ 1
    rw [pow_two, pow_one]
    refine le_antisymm (_root_.Ideal.mul_le.mpr ?_)
      (_root_.Ideal.mul_mono_left (_root_.Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx2_I)))
    intro a ha b hb
    obtain ⟨f, hf⟩ := (mem_I_iff a).mp ha
    obtain ⟨g, hg⟩ := (mem_I_iff b).mp hb
    let c : R := ⟨Polynomial.X ^ 2 * (f * g), x_sq_mul_mem_cuspidalSubalgebra (f * g)⟩
    have hcI : c ∈ I := (mem_I_iff c).mpr ⟨f * g, rfl⟩
    have hab : a * b = x2 * c := Subtype.ext (by
      change a.1 * b.1 = Polynomial.X ^ 2 * (Polynomial.X ^ 2 * (f * g))
      rw [hf, hg]; ring)
    exact hab ▸ _root_.Ideal.mul_mem_mul (_root_.Ideal.mem_span_singleton_self x2) hcI
  have hstab : IsLipmanStable I hI :=
    PaperLib.FractionalIdeal.isLipmanStable_of_pow_two_eq_spanSingleton_mul hI
      (by simpa only [pow_one] using coeIdeal_pow_succ_eq_spanSingleton_mul hx2_nzd hred)
  let q : FractionRing R := IsLocalization.mk' (FractionRing R) x3 ⟨x2, hx2_nzd⟩
  have hq_spec : algebraMap R (FractionRing R) x2 * q = algebraMap R (FractionRing R) x3 :=
    IsLocalization.mk'_spec' (FractionRing R) x3 ⟨x2, hx2_nzd⟩
  have hq_mem : q ∈ lipmanBlowup I hI := by
    apply endSubalgebra_le_lipmanBlowup I hI
    rw [endSubalgebra_def, PaperLib.FractionalIdeal.mem_endSubalgebra_iff]
    intro y hy
    obtain ⟨a, haI, rfl⟩ := (_root_.FractionalIdeal.mem_coeIdeal R⁰).mp hy
    obtain ⟨f, hf⟩ := (mem_I_iff a).mp haI
    let b : R := ⟨Polynomial.X ^ 2 * (Polynomial.X * f),
      x_sq_mul_mem_cuspidalSubalgebra (Polynomial.X * f)⟩
    have hbI : b ∈ I := (mem_I_iff b).mpr ⟨Polynomial.X * f, rfl⟩
    have heq : x3 * a = x2 * b := Subtype.ext (by
      change Polynomial.X ^ 3 * a.1 = Polynomial.X ^ 2 * (Polynomial.X ^ 2 * (Polynomial.X * f))
      rw [hf]; ring)
    have hq_eq : q * algebraMap R (FractionRing R) a = algebraMap R (FractionRing R) b := by
      refine (IsLocalization.map_units (FractionRing R) ⟨x2, hx2_nzd⟩).mul_left_cancel ?_
      change algebraMap R (FractionRing R) x2 * (q * algebraMap R (FractionRing R) a) =
        algebraMap R (FractionRing R) x2 * algebraMap R (FractionRing R) b
      rw [← mul_assoc, hq_spec, ← map_mul, heq, map_mul]
    exact hq_eq ▸ _root_.FractionalIdeal.mem_coeIdeal_of_mem R⁰ hbI
  have hq_not_bot : q ∉ (⊥ : Subalgebra R (FractionRing R)) := by
    rw [Algebra.mem_bot, Set.mem_range]
    rintro ⟨r, hr⟩
    have hmul : algebraMap R (FractionRing R) (x2 * r) = algebraMap R (FractionRing R) x3 := by
      rw [map_mul, hr, hq_spec]
    have hval : (x2 * r).1 = x3.1 :=
      congrArg Subtype.val (IsFractionRing.injective R (FractionRing R) hmul)
    have hxr : Polynomial.X ^ 2 * r.1 = Polynomial.X ^ 2 * Polynomial.X := by
      change (x2 * r).1 = _; rw [hval]; change Polynomial.X ^ 3 = _; ring
    have hrX : r.1 = Polynomial.X :=
      mul_left_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero) hxr
    have hc1 : r.1.coeff 1 = 0 := r.2
    rw [hrX, Polynomial.coeff_X_one] at hc1
    exact one_ne_zero hc1
  have hbu_ne : lipmanBlowup I hI ≠ ⊥ := fun hbot ↦ hq_not_bot (hbot ▸ hq_mem)
  have hcond_ne_bot : blowupConductor I hI ≠ ⊥ := by
    rw [blowupConductor_eq_traceIdeal_pow_of_pow_succ_eq_span_singleton_mul hI hx2_I hx2_nzd hred,
      pow_one]
    intro hbot
    exact hx2_ne (_root_.Ideal.mem_bot.mp (hbot ▸ _root_.Ideal.le_traceIdeal I hx2_I))
  have hcond_ne_top : blowupConductor I hI ≠ ⊤ := by
    intro htop
    rw [blowupConductor_def, TauCeti.Algebra.conductor_eq_top_iff] at htop
    obtain ⟨r, hr⟩ := htop ⟨q, hq_mem⟩
    exact hq_not_bot (Algebra.mem_bot.mpr ⟨r, congrArg Subtype.val hr⟩)
  exact ⟨R, inferInstance, inferInstance, I, hI, hstab, hbu_ne, hcond_ne_bot, hcond_ne_top⟩

end Witnesses

end PaperLib.Ideal
