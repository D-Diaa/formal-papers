module

public import PaperLib.RingTheory.MvPolynomial.TriangularChain.Basic
public import TauCeti.Algebra.MvPolynomial.Equiv

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import PaperLib.RingTheory.Nullstellensatz.Rabinowitsch

/-!
# Regular Chains, Quasi-Component Nonemptiness, and Variable Lifting

This module builds the theory of regular chains and their quasi-components over ordered
multivariate polynomial rings `MvPolynomial (Fin n) R` (`X 0 < X 1 < ⋯ < X (n - 1)`),
extending `PaperLib.RingTheory.MvPolynomial.TriangularChain.Basic`,
`PaperLib.RingTheory.Nullstellensatz.Rabinowitsch`, and `TauCeti.Algebra.MvPolynomial.Equiv`.

## Main declarations

* `PaperLib.MvPolynomial.belowMvar`, `PaperLib.MvPolynomial.mem_belowMvar_iff`,
  `PaperLib.MvPolynomial.vars_belowMvar_lt`,
  `PaperLib.MvPolynomial.IsTriangularSet.belowMvar_eq_erase`: lower-variable slice of a polynomial
  family strictly below a given variable `v : Fin n`.
* `PaperLib.MvPolynomial.IsRegularChain`, `PaperLib.MvPolynomial.isRegularChain_empty`,
  `PaperLib.MvPolynomial.IsRegularChain.belowMvar`,
  `PaperLib.MvPolynomial.IsRegularChain.erase_max`,
  `PaperLib.MvPolynomial.IsRegularChain.insert_gt`,
  `PaperLib.MvPolynomial.isRegularChain_iff_erase_max`,
  `PaperLib.MvPolynomial.satIdeal_mono_of_subset`: regular chains and inductive characterization by
  erasing or inserting the maximum-variable element.
* `PaperLib.MvPolynomial.vars_rename_of_injective`,
  `PaperLib.MvPolynomial.finSuccEquiv'_eq_map_splitVarEquiv`,
  `PaperLib.MvPolynomial.varResultant_eq_rename_succAbove_finSuccEquiv'`,
  `PaperLib.MvPolynomial.mem_satIdeal_image_rename_succAbove_iff`,
  `PaperLib.MvPolynomial.IsRegularChain.rename_succAbove`,
  `PaperLib.MvPolynomial.IsRegularChain.rename_castSucc`: coordinate splitting along
  `Fin.succAbove v` via `MvPolynomial.finSuccEquiv'`, compatibility with `splitVarEquiv` and
  `varResultant`, and stability of regular chains under variable lifting.
* `PaperLib.MvPolynomial.mem_satIdeal_of_mem_satIdeal_insert_of_degVar_lt`,
  `PaperLib.MvPolynomial.exists_pseudo_div_eq_mul_add`,
  `PaperLib.MvPolynomial.isRegularMod_insert_of_rename_succAbove`,
  `PaperLib.MvPolynomial.IsRegularChain.isRegularMod_erase_max_iff`,
  `PaperLib.MvPolynomial.IsRegularChain.isRegularMod_filter_downward_iff`,
  `PaperLib.MvPolynomial.IsRegularChain.isRegularMod_belowMvar_iff`: degree-drop saturation and
  lifting of regularity across regular chains.
* `PaperLib.MvPolynomial.IsRegularChain.satIdeal_ne_top`,
  `PaperLib.MvPolynomial.notMem_satIdeal_of_vars_disjoint_mvar`,
  `PaperLib.MvPolynomial.vanishingIdeal_quasiComponent_eq_radical_satIdeal`,
  `PaperLib.MvPolynomial.IsRegularChain.quasiComponent_nonempty`: properness of saturated ideals,
  avoidance of non-main-variable polynomials, Nullstellensatz characterization of quasi-components,
  and nonemptiness of quasi-components over algebraically closed extensions.
* `PaperLib.MvPolynomial.mainVar_and_init_mul_X_pow_sub_C`,
  `PaperLib.MvPolynomial.isRegularMod_of_mul_sub_one_mem`,
  `PaperLib.MvPolynomial.isUnit_C_of_ne_zero`, `PaperLib.MvPolynomial.isRegularMod_of_isUnit`,
  `PaperLib.MvPolynomial.isRegularChain_witness_fin_three_rat`,
  `PaperLib.MvPolynomial.not_isRegularChain_witness_fin_three_rat`: algebraic regularity helpers
  and concrete positive and negative `Fin 3` witnesses over `ℚ`.
-/

public section

noncomputable section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Lower-variable slice and regular chains -/

section BelowMvarAndRegularChain

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- The subset of polynomials in `T` whose main variable exists and is strictly less than `v`. -/
def belowMvar (T : Finset (MvPolynomial (Fin n) R)) (v : Fin n) :
    Finset (MvPolynomial (Fin n) R) :=
  T.filter fun s ↦ ∃ w < v, mainVar s = some w

/-- Definitional formula for `PaperLib.MvPolynomial.belowMvar`. -/
theorem belowMvar_def (T : Finset (MvPolynomial (Fin n) R)) (v : Fin n) :
    belowMvar T v = T.filter fun s ↦ ∃ w < v, mainVar s = some w := by
  rfl

/-- Membership characterization for `PaperLib.MvPolynomial.belowMvar`. -/
@[grind =]
theorem mem_belowMvar_iff {T : Finset (MvPolynomial (Fin n) R)} {v : Fin n}
    {s : MvPolynomial (Fin n) R} :
    s ∈ belowMvar T v ↔ s ∈ T ∧ ∃ w < v, mainVar s = some w := by
  rw [belowMvar_def, Finset.mem_filter]

/-- `belowMvar` of the empty finset is empty. -/
@[simp, grind =]
theorem belowMvar_empty (v : Fin n) :
    belowMvar (∅ : Finset (MvPolynomial (Fin n) R)) v = ∅ := by
  ext s; simp [mem_belowMvar_iff]

/-- Every element of `belowMvar T v` belongs to `T`. -/
theorem belowMvar_subset (T : Finset (MvPolynomial (Fin n) R)) (v : Fin n) :
    belowMvar T v ⊆ T :=
  Finset.filter_subset _ T

/-- Taking `belowMvar` at `w ≤ v` inside `belowMvar T v` coincides with `belowMvar T w`. -/
theorem belowMvar_belowMvar_of_le (T : Finset (MvPolynomial (Fin n) R)) {w v : Fin n}
    (hwv : w ≤ v) : belowMvar (belowMvar T v) w = belowMvar T w := by
  ext s
  simp only [mem_belowMvar_iff]
  exact ⟨fun ⟨⟨h, _⟩, hw⟩ ↦ ⟨h, hw⟩,
    fun ⟨h, u, hu, hms⟩ ↦ ⟨⟨h, u, lt_of_lt_of_le hu hwv, hms⟩, u, hu, hms⟩⟩

/-- Every variable appearing in any member of `belowMvar T v` is strictly less than `v`. -/
theorem vars_belowMvar_lt {T : Finset (MvPolynomial (Fin n) R)} {v : Fin n}
    {s : MvPolynomial (Fin n) R} (hs : s ∈ belowMvar T v) {j : Fin n} (hj : j ∈ s.vars) :
    j < v := by
  obtain ⟨_, w, hwv, hms⟩ := mem_belowMvar_iff.mp hs
  exact lt_of_le_of_lt (le_of_mem_vars_of_mainVar_eq_some hms hj) hwv

/-- For a triangular set `T` and an element `tMax ∈ T` of maximum main variable `v`,
`belowMvar T v` coincides with `T.erase tMax`. -/
theorem IsTriangularSet.belowMvar_eq_erase [DecidableEq (MvPolynomial (Fin n) R)]
    {T : Finset (MvPolynomial (Fin n) R)} (hT : IsTriangularSet T)
    {tMax : MvPolynomial (Fin n) R} (htMax : tMax ∈ T) {v : Fin n} (hv : mainVar tMax = some v)
    (hmax : ∀ t ∈ T, ∀ w : Fin n, mainVar t = some w → w ≤ v) :
    belowMvar T v = T.erase tMax := by
  ext s
  simp only [mem_belowMvar_iff, Finset.mem_erase]
  constructor
  · rintro ⟨hsT, w, hwv, hms⟩
    refine ⟨?_, hsT⟩
    rintro rfl
    rw [hv] at hms
    exact ne_of_lt hwv (Option.some.inj hms).symm
  · rintro ⟨hne, hsT⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((isTriangularSet_iff.mp hT).1 s hsT)
    refine ⟨hsT, w, lt_of_le_of_ne (hmax s hsT w hw) fun heq ↦ ?_, hw⟩
    exact hne ((isTriangularSet_iff.mp hT).2 hsT htMax (by rw [hw, heq, hv]))

/-- Inserting an element `t` whose main variable is `v` into a set `T` leaves `belowMvar _ v`
unchanged if all members of `T` have main variable strictly below `v`. -/
theorem belowMvar_insert_of_gt [DecidableEq (MvPolynomial (Fin n) R)]
    {T : Finset (MvPolynomial (Fin n) R)} {t : MvPolynomial (Fin n) R} {v : Fin n}
    (ht : mainVar t = some v) (hT : ∀ s ∈ T, ∃ w < v, mainVar s = some w) :
    belowMvar (insert t T) v = T := by
  ext s
  simp only [mem_belowMvar_iff, Finset.mem_insert]
  refine ⟨?_, fun hsT ↦ ⟨Or.inr hsT, hT s hsT⟩⟩
  rintro ⟨rfl | hsT, w, hwv, hms⟩
  · rw [ht] at hms; exact absurd (Option.some.inj hms).symm (ne_of_lt hwv)
  · exact hsT

/-- A finite set `T ⊆ MvPolynomial (Fin n) R` is a *regular chain* if `T` is a triangular set
and the initial of every `t ∈ T` (with main variable `v`) is regular modulo the saturated ideal
`satIdeal (belowMvar T v)`. -/
def IsRegularChain (T : Finset (MvPolynomial (Fin n) R)) : Prop :=
  IsTriangularSet T ∧
    ∀ t ∈ T, ∀ v : Fin n, mainVar t = some v → IsRegularMod (init t) (satIdeal (belowMvar T v))

/-- Definitional equality for `PaperLib.MvPolynomial.IsRegularChain`. -/
theorem isRegularChain_def (T : Finset (MvPolynomial (Fin n) R)) :
    IsRegularChain T =
      (IsTriangularSet T ∧
        ∀ t ∈ T, ∀ v : Fin n, mainVar t = some v →
          IsRegularMod (init t) (satIdeal (belowMvar T v))) := by
  rfl

/-- Logical characterization of `PaperLib.MvPolynomial.IsRegularChain`. -/
theorem isRegularChain_iff {T : Finset (MvPolynomial (Fin n) R)} :
    IsRegularChain T ↔
      IsTriangularSet T ∧
        ∀ t ∈ T, ∀ v : Fin n, mainVar t = some v →
          IsRegularMod (init t) (satIdeal (belowMvar T v)) := by
  exact Iff.rfl

/-- The empty set is a regular chain. -/
@[simp]
theorem isRegularChain_empty : IsRegularChain (∅ : Finset (MvPolynomial (Fin n) R)) :=
  ⟨isTriangularSet_empty, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩

/-- Every regular chain is a triangular set. -/
theorem IsRegularChain.isTriangularSet {T : Finset (MvPolynomial (Fin n) R)}
    (hT : IsRegularChain T) : IsTriangularSet T :=
  hT.1

/-- Taking the lower-variable slice `belowMvar T v` of a regular chain yields a regular chain. -/
theorem IsRegularChain.belowMvar {T : Finset (MvPolynomial (Fin n) R)} (hT : IsRegularChain T)
    (v : Fin n) : IsRegularChain (MvPolynomial.belowMvar T v) := by
  refine ⟨hT.isTriangularSet.subset (belowMvar_subset T v), fun t ht w htw ↦ ?_⟩
  obtain ⟨htT, u, huv, htu⟩ := mem_belowMvar_iff.mp ht
  rw [belowMvar_belowMvar_of_le T (le_of_lt ((Option.some.inj (htw.symm.trans htu)) ▸ huv))]
  exact hT.2 t htT w htw

/-- Erasing the element of maximum main variable from a regular chain yields a regular chain. -/
theorem IsRegularChain.erase_max [DecidableEq (MvPolynomial (Fin n) R)]
    {T : Finset (MvPolynomial (Fin n) R)} (hT : IsRegularChain T)
    {tMax : MvPolynomial (Fin n) R} (htMax : tMax ∈ T) {v : Fin n} (hv : mainVar tMax = some v)
    (hmax : ∀ t ∈ T, ∀ w : Fin n, mainVar t = some w → w ≤ v) :
    IsRegularChain (T.erase tMax) := by
  rw [← hT.isTriangularSet.belowMvar_eq_erase htMax hv hmax]
  exact hT.belowMvar v

/-- Inserting a polynomial `t` of main variable `v` strictly above all main variables of a regular
chain `T` yields a regular chain whenever `init t` is regular modulo `satIdeal T`. -/
theorem IsRegularChain.insert_gt [DecidableEq (MvPolynomial (Fin n) R)]
    {T : Finset (MvPolynomial (Fin n) R)} (hT : IsRegularChain T)
    {t : MvPolynomial (Fin n) R} {v : Fin n} (ht : mainVar t = some v)
    (hgt : ∀ s ∈ T, ∀ w : Fin n, mainVar s = some w → w < v)
    (hreg : IsRegularMod (init t) (satIdeal T)) :
    IsRegularChain (insert t T) := by
  have hT_below : ∀ s ∈ T, ∃ w < v, mainVar s = some w := fun s hs ↦ by
    obtain ⟨w, hw⟩ :=
      Option.isSome_iff_exists.mp ((isTriangularSet_iff.mp hT.isTriangularSet).1 s hs)
    exact ⟨w, hgt s hs w hw, hw⟩
  have hbelow_v : MvPolynomial.belowMvar (insert t T) v = T := belowMvar_insert_of_gt ht hT_below
  refine ⟨isTriangularSet_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hsT
    · simp [ht]
    · exact (isTriangularSet_iff.mp hT.isTriangularSet).1 s hsT
  · intro s₁ hs₁ s₂ hs₂ hm
    rcases Finset.mem_insert.mp hs₁ with rfl | hs₁T <;>
      rcases Finset.mem_insert.mp hs₂ with rfl | hs₂T
    · rfl
    · obtain ⟨w, hwv, hsw⟩ := hT_below s₂ hs₂T
      rw [ht, hsw] at hm; exact absurd (Option.some.inj hm).symm (ne_of_lt hwv)
    · obtain ⟨w, hwv, hsw⟩ := hT_below s₁ hs₁T
      rw [hsw, ht] at hm; exact absurd (Option.some.inj hm) (ne_of_lt hwv)
    · exact (isTriangularSet_iff.mp hT.isTriangularSet).2 hs₁T hs₂T hm
  · intro s hs w hsw
    rcases Finset.mem_insert.mp hs with rfl | hsT
    · obtain rfl : v = w := Option.some.inj (ht.symm.trans hsw)
      rwa [hbelow_v]
    · have hwv : w < v := hgt s hsT w hsw
      have hbelow_w : MvPolynomial.belowMvar (insert t T) w = MvPolynomial.belowMvar T w := by
        ext u
        simp only [mem_belowMvar_iff, Finset.mem_insert]
        refine ⟨?_, fun ⟨huT, h⟩ ↦ ⟨Or.inr huT, h⟩⟩
        rintro ⟨rfl | huT, x, hxw, hux⟩
        · rw [ht] at hux; exact absurd ((Option.some.inj hux).symm ▸ hxw) (not_lt_of_gt hwv)
        · exact ⟨huT, x, hxw, hux⟩
      rw [hbelow_w]; exact hT.2 s hsT w hsw

/-- Inductive characterization of `IsRegularChain T` at a maximum-variable element `tMax ∈ T`:
given `IsTriangularSet T`, `T` is a regular chain iff `T.erase tMax` is a regular chain and
`init tMax` is regular modulo `satIdeal (T.erase tMax)`. -/
theorem isRegularChain_iff_erase_max [DecidableEq (MvPolynomial (Fin n) R)]
    {T : Finset (MvPolynomial (Fin n) R)} (hT : IsTriangularSet T)
    {tMax : MvPolynomial (Fin n) R} (htMax : tMax ∈ T) {v : Fin n} (hv : mainVar tMax = some v)
    (hmax : ∀ t ∈ T, ∀ w : Fin n, mainVar t = some w → w ≤ v) :
    IsRegularChain T ↔
      IsRegularChain (T.erase tMax) ∧ IsRegularMod (init tMax) (satIdeal (T.erase tMax)) := by
  have hbelow : belowMvar T v = T.erase tMax := hT.belowMvar_eq_erase htMax hv hmax
  refine ⟨fun hRC ↦ ⟨hRC.erase_max htMax hv hmax, hbelow ▸ hRC.2 tMax htMax v hv⟩, ?_⟩
  rintro ⟨hRC_erase, hreg⟩
  have hgt : ∀ s ∈ T.erase tMax, ∀ w : Fin n, mainVar s = some w → w < v := by
    intro s hs w hsw
    obtain ⟨_, u, huv, hsu⟩ := mem_belowMvar_iff.mp (hbelow ▸ hs)
    exact (Option.some.inj (hsw.symm.trans hsu)) ▸ huv
  simpa only [Finset.insert_erase htMax] using hRC_erase.insert_gt hv hgt hreg

/-- Monotonicity of `satIdeal` with respect to finset inclusion. -/
theorem satIdeal_mono_of_subset {S T : Finset (MvPolynomial (Fin n) R)} (hST : S ⊆ T) :
    satIdeal S ≤ satIdeal T := by
  classical
  intro p hp
  obtain ⟨m, hm⟩ := mem_satIdeal_iff.mp hp
  have hprod : initProd T = (∏ t ∈ T \ S, init t) * initProd S := by
    rw [initProd_def, initProd_def, ← Finset.prod_sdiff hST]
  refine mem_satIdeal_iff.mpr ⟨m, ?_⟩
  rw [hprod, mul_pow, mul_assoc]
  exact Ideal.mul_mem_left _ _ (Ideal.span_mono hST hm)

end BelowMvarAndRegularChain

/-! ### 2. Compatibility of `finSuccEquiv'` and variable lifting -/

section VariableLifting

variable {R : Type*} [CommSemiring R] {m : ℕ}

/-- Renaming variables along an injective map transforms `vars` by `Finset.image`. -/
theorem vars_rename_of_injective {σ τ : Type*} [DecidableEq τ] {f : σ → τ}
    (hf : Function.Injective f) (p : MvPolynomial σ R) : (rename f p).vars = p.vars.image f := by
  classical
  ext j
  rw [Finset.mem_image]
  refine ⟨fun hj ↦ mem_vars_rename f p hj, ?_⟩
  rintro ⟨i, hi, rfl⟩
  obtain ⟨d, hd, hid⟩ := (mem_vars_iff_mem_support i).mp hi
  refine (mem_vars_iff_mem_support (f i)).mpr ⟨d.mapDomain f, ?_, ?_⟩
  · rw [mem_support_iff, coeff_rename_mapDomain _ hf]
    exact mem_support_iff.mp hd
  · rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply_of_injective hf]
    exact Finsupp.mem_support_iff.mp hid

/-- Compatibility between `splitVarEquiv R v` and `finSuccEquiv' R v` via `finSuccAboveEquiv v`. -/
theorem finSuccEquiv'_eq_map_splitVarEquiv (v : Fin (m + 1)) (p : MvPolynomial (Fin (m + 1)) R) :
    finSuccEquiv' R v p =
      (splitVarEquiv R v p).map (rename (finSuccAboveEquiv v).symm).toRingHom := by
  let φ : MvPolynomial {j : Fin (m + 1) // j ≠ v} R →+* MvPolynomial (Fin m) R :=
    (rename (finSuccAboveEquiv v).symm).toRingHom
  let Ψ : Polynomial (MvPolynomial {j : Fin (m + 1) // j ≠ v} R) →ₐ[R]
      Polynomial (MvPolynomial (Fin m) R) :=
    { Polynomial.mapRingHom φ with
      commutes' := fun r ↦ by
        change Polynomial.map φ (Polynomial.C (C r)) = Polynomial.C (C r)
        simp [φ] }
  change finSuccEquiv' R v p = Ψ (splitVarEquiv R v p)
  have heq : (finSuccEquiv' R v).toAlgHom = Ψ.comp (splitVarEquiv R v).toAlgHom := by
    apply _root_.MvPolynomial.algHom_ext
    intro j
    refine Fin.succAboveCases v ?_ ?_ j
    · simp [Ψ, φ]
    · intro i
      have hne : v.succAbove i ≠ v := v.succAbove_ne i
      have hsub : (⟨v.succAbove i, hne⟩ : {j : Fin (m + 1) // j ≠ v}) = finSuccAboveEquiv v i := by
        rfl
      simp [Ψ, φ, hne, hsub]
  exact DFunLike.congr_fun heq p

/-- Inverse compatibility between `finSuccEquiv' R v` and `splitVarEquiv R v`. -/
theorem map_finSuccEquiv'_eq_splitVarEquiv (v : Fin (m + 1)) (p : MvPolynomial (Fin (m + 1)) R) :
    (finSuccEquiv' R v p).map (rename (finSuccAboveEquiv v)).toRingHom = splitVarEquiv R v p := by
  rw [finSuccEquiv'_eq_map_splitVarEquiv, Polynomial.map_map]
  have hcomp :
      ((rename (R := R) (finSuccAboveEquiv v)).toRingHom).comp
        (rename (R := R) (finSuccAboveEquiv v).symm).toRingHom = RingHom.id _ := by
    ext j <;> simp
  rw [hcomp, Polynomial.map_id]

/-- The degree of `finSuccEquiv' R v p` equals `degVar v p`. -/
theorem natDegree_finSuccEquiv' (v : Fin (m + 1)) (p : MvPolynomial (Fin (m + 1)) R) :
    (finSuccEquiv' R v p).natDegree = degVar v p := by
  rw [finSuccEquiv'_eq_map_splitVarEquiv,
    Polynomial.natDegree_map_eq_of_injective
      (rename_injective _ (finSuccAboveEquiv v).symm.injective),
    degVar_def]

/-- Lifting the leading coefficient of `finSuccEquiv' R v p` along `rename (Fin.succAbove v)`
recovers `init p` whenever `mainVar p = some v`. -/
theorem rename_succAbove_leadingCoeff_finSuccEquiv' {v : Fin (m + 1)}
    {p : MvPolynomial (Fin (m + 1)) R} (hp : mainVar p = some v) :
    rename (Fin.succAbove v) (finSuccEquiv' R v p).leadingCoeff = init p := by
  have hinj : Function.Injective (rename (R := R) (finSuccAboveEquiv v).symm).toRingHom :=
    rename_injective _ (finSuccAboveEquiv v).symm.injective
  have hlead : (finSuccEquiv' R v p).leadingCoeff =
      rename (finSuccAboveEquiv v).symm (splitVarEquiv R v p).leadingCoeff := by
    rw [finSuccEquiv'_eq_map_splitVarEquiv,
      Polynomial.leadingCoeff_map_of_injective hinj (splitVarEquiv R v p)]
    rfl
  rw [hlead, rename_rename]
  have hcomp : (Fin.succAbove v ∘ (finSuccAboveEquiv v).symm :
      {j : Fin (m + 1) // j ≠ v} → Fin (m + 1)) = Subtype.val := by
    funext x
    change (finSuccAboveEquiv v ((finSuccAboveEquiv v).symm x)).1 = x.1
    rw [(finSuccAboveEquiv v).apply_symm_apply x]
  rw [hcomp, init_eq_of_mainVar_eq_some hp]

/-- Computing `varResultant` via `finSuccEquiv'` and `rename (Fin.succAbove v)`. -/
theorem varResultant_eq_rename_succAbove_finSuccEquiv' {A : Type*} [CommRing A]
    (v : Fin (m + 1)) (p q : MvPolynomial (Fin (m + 1)) A) :
    varResultant v p q =
      rename (Fin.succAbove v) ((finSuccEquiv' A v p).resultant (finSuccEquiv' A v q)) := by
  let φ : MvPolynomial (Fin m) A →+* MvPolynomial {j : Fin (m + 1) // j ≠ v} A :=
    (rename (finSuccAboveEquiv v)).toRingHom
  have hinj : Function.Injective φ := rename_injective _ (finSuccAboveEquiv v).injective
  rw [varResultant_def, ← map_finSuccEquiv'_eq_splitVarEquiv v p,
    ← map_finSuccEquiv'_eq_splitVarEquiv v q,
    Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.resultant_map_map]
  change rename Subtype.val (rename (finSuccAboveEquiv v) _) = _
  rw [rename_rename]
  rfl

/-- A strictly monotone variable map `f : Fin m → Fin n` transports `mainVar` covariantly. -/
theorem mainVar_rename_of_strictMono {n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    (p : MvPolynomial (Fin m) R) : mainVar (rename f p) = (mainVar p).map f := by
  rcases h : mainVar p with _ | w
  · rw [Option.map_none, mainVar_eq_none_iff, vars_rename_of_injective hf.injective,
      mainVar_eq_none_iff.mp h, Finset.image_empty]
  · rw [Option.map_some, mainVar_eq_some_iff, vars_rename_of_injective hf.injective]
    refine ⟨Finset.mem_image_of_mem f (mainVar_mem_vars_of_mainVar_eq_some h), fun j hj ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact hf.monotone (le_of_mem_vars_of_mainVar_eq_some h hi)

/-- A strictly monotone variable map `f : Fin m → Fin n` commutes with `init`. -/
theorem init_rename_of_strictMono {n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    (p : MvPolynomial (Fin m) R) : init (rename f p) = rename f (init p) := by
  rcases h : mainVar p with _ | w
  · have hren : mainVar (rename f p) = none := by
      rw [mainVar_rename_of_strictMono hf p, h, Option.map_none]
    rw [init_eq_of_mainVar_eq_none h, init_eq_of_mainVar_eq_none hren]
  · have hren : mainVar (rename f p) = some (f w) := by
      rw [mainVar_rename_of_strictMono hf p, h, Option.map_some]
    rw [init_eq_of_mainVar_eq_some h, init_eq_of_mainVar_eq_some hren, rename_rename]
    let g : {j : Fin m // j ≠ w} → {k : Fin n // k ≠ f w} :=
      fun j ↦ ⟨f j.1, fun heq ↦ j.2 (hf.injective heq)⟩
    have hg_inj : Function.Injective g := fun _ _ hab ↦
      Subtype.ext (hf.injective (congrArg Subtype.val hab))
    have hsplit : splitVarEquiv R (f w) (rename f p) =
        (splitVarEquiv R w p).map (rename g).toRingHom := by
      let Φ : MvPolynomial (Fin m) R →ₐ[R] Polynomial (MvPolynomial {k : Fin n // k ≠ f w} R) :=
        (splitVarEquiv R (f w)).toAlgHom.comp (rename f)
      let Ψ : MvPolynomial (Fin m) R →ₐ[R] Polynomial (MvPolynomial {k : Fin n // k ≠ f w} R) :=
        { (Polynomial.mapRingHom (rename g).toRingHom).comp (splitVarEquiv R w).toRingHom with
          commutes' := fun r ↦ by simp }
      change Φ p = Ψ p
      have halg : Φ = Ψ := by
        apply _root_.MvPolynomial.algHom_ext
        intro j
        rcases eq_or_ne j w with rfl | hj
        · simp [Φ, Ψ]
        · have hfj : f j ≠ f w := fun hfw ↦ hj (hf.injective hfw)
          have hsub : (⟨f j, hfj⟩ : {k : Fin n // k ≠ f w}) = g ⟨j, hj⟩ := rfl
          simp [Φ, Ψ, hj, hfj, hsub]
      exact DFunLike.congr_fun halg p
    have hinj : Function.Injective (rename (R := R) g).toRingHom :=
      rename_injective g hg_inj
    rw [hsplit, Polynomial.leadingCoeff_map_of_injective hinj (splitVarEquiv R w p)]
    change rename Subtype.val (rename g _) = _
    rw [rename_rename]
    rfl

private lemma pderiv_rename_of_injective {n : ℕ} {f : Fin m → Fin n}
    (hf : Function.Injective f) (w : Fin m) (p : MvPolynomial (Fin m) R) :
    pderiv (f w) (rename f p) = rename f (pderiv w p) := by
  induction p using _root_.MvPolynomial.induction_on with
  | C r => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a j ha =>
    simp only [map_mul, rename_X, pderiv_mul, pderiv_X, ha]
    rcases eq_or_ne j w with rfl | hj
    · simp
    · have hfj : f j ≠ f w := fun hfw ↦ hj (hf hfw)
      simp [hj, hfj]

/-- A strictly monotone variable map `f : Fin m → Fin n` commutes with `mainDeriv`. -/
theorem mainDeriv_rename_of_strictMono {n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    (p : MvPolynomial (Fin m) R) : mainDeriv (rename f p) = rename f (mainDeriv p) := by
  rcases h : mainVar p with _ | w
  · have hren : mainVar (rename f p) = none := by
      rw [mainVar_rename_of_strictMono hf p, h, Option.map_none]
    rw [mainDeriv_eq_zero_of_mainVar_eq_none h, mainDeriv_eq_zero_of_mainVar_eq_none hren, map_zero]
  · have hren : mainVar (rename f p) = some (f w) := by
      rw [mainVar_rename_of_strictMono hf p, h, Option.map_some]
    rw [mainDeriv_eq_pderiv_of_mainVar_eq_some h, mainDeriv_eq_pderiv_of_mainVar_eq_some hren]
    exact pderiv_rename_of_injective hf.injective w p

/-- A strictly monotone variable map `f : Fin m → Fin n` commutes with `initProd` on images. -/
theorem initProd_image_rename_of_strictMono {n : ℕ} [DecidableEq (MvPolynomial (Fin n) R)]
    {f : Fin m → Fin n} (hf : StrictMono f) (T₀ : Finset (MvPolynomial (Fin m) R)) :
    initProd (T₀.image (rename f)) = rename f (initProd T₀) := by
  rw [initProd_def, initProd_def,
    Finset.prod_image (fun a _ b _ hab ↦ rename_injective f hf.injective hab),
    map_prod]
  refine Finset.prod_congr rfl fun t _ ↦ init_rename_of_strictMono hf t

/-- Any polynomial `p : MvPolynomial (Fin (m + 1)) R` not involving variable `v` lies in the
image of `rename (Fin.succAbove v)`. -/
theorem exists_eq_rename_succAbove_of_notMem_vars {v : Fin (m + 1)}
    {p : MvPolynomial (Fin (m + 1)) R} (hv : v ∉ p.vars) :
    ∃ p₀ : MvPolynomial (Fin m) R, rename (Fin.succAbove v) p₀ = p := by
  refine ⟨(finSuccEquiv' R v p).coeff 0, ?_⟩
  have hdeg0 : (finSuccEquiv' R v p).natDegree = 0 := by
    rw [natDegree_finSuccEquiv', degVar_eq_zero_iff_notMem_vars]
    exact hv
  have hpC : finSuccEquiv' R v p = Polynomial.C ((finSuccEquiv' R v p).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  apply (finSuccEquiv' R v).injective
  rw [finSuccEquiv'_rename_succAbove, ← hpC]

/-- Any finset `T` in `MvPolynomial (Fin (m + 1)) R` whose members avoid `v` is the image under
`rename (Fin.succAbove v)` of a finset `T₀` in `MvPolynomial (Fin m) R`. -/
theorem exists_finset_image_rename_succAbove [DecidableEq (MvPolynomial (Fin (m + 1)) R)]
    {v : Fin (m + 1)} {T : Finset (MvPolynomial (Fin (m + 1)) R)}
    (hv : ∀ s ∈ T, v ∉ s.vars) :
    ∃ T₀ : Finset (MvPolynomial (Fin m) R), T = T₀.image (rename (Fin.succAbove v)) := by
  classical
  have hmem : ∀ s : {s // s ∈ T}, ∃ s₀ : MvPolynomial (Fin m) R,
      rename (Fin.succAbove v) s₀ = s.1 :=
    fun s ↦ exists_eq_rename_succAbove_of_notMem_vars (hv s.1 s.2)
  choose g hg using hmem
  refine ⟨T.attach.image g, ?_⟩
  ext s
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun hs ↦ ⟨g ⟨s, hs⟩, ⟨s, hs, rfl⟩, hg ⟨s, hs⟩⟩,
    fun ⟨_, ⟨t, ht, rfl⟩, h⟩ ↦ h ▸ (hg ⟨t, ht⟩).symm ▸ ht⟩

/-- Characterization of membership in `satIdeal (T₀.image (rename (Fin.succAbove v)))`: a
polynomial `p` lies in the lifted saturated ideal iff every coefficient of `finSuccEquiv' R v p`
lies in `satIdeal T₀`. -/
theorem mem_satIdeal_image_rename_succAbove_iff [DecidableEq (MvPolynomial (Fin (m + 1)) R)]
    {v : Fin (m + 1)} {T₀ : Finset (MvPolynomial (Fin m) R)}
    {p : MvPolynomial (Fin (m + 1)) R} :
    p ∈ satIdeal (T₀.image (rename (Fin.succAbove v))) ↔
      ∀ i : ℕ, (finSuccEquiv' R v p).coeff i ∈ satIdeal T₀ := by
  classical
  let f : Fin m → Fin (m + 1) := Fin.succAbove v
  let φ := finSuccEquiv' R v
  have hspan_iff : ∀ q : MvPolynomial (Fin (m + 1)) R,
      q ∈ Ideal.span ((T₀.image (rename f) : Finset _) : Set _) ↔
        ∀ i : ℕ, (φ q).coeff i ∈ Ideal.span (T₀ : Set _) := by
    intro q
    have hmap : (Ideal.span ((T₀.image (rename f) : Finset _) : Set _)).map φ.toRingHom =
        (Ideal.span (T₀ : Set _)).map Polynomial.C := by
      rw [Ideal.map_span]
      have himg : φ.toRingHom '' ((T₀.image (rename f) : Finset _) : Set _) =
          Polynomial.C '' (T₀ : Set _) := by
        ext x
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, h⟩ ↦ ⟨t, ht, h ▸ (finSuccEquiv'_rename_succAbove v t).symm⟩,
          fun ⟨t, ht, h⟩ ↦ ⟨rename f t, ⟨t, ht, rfl⟩, h ▸ finSuccEquiv'_rename_succAbove v t⟩⟩
      rw [himg, ← Ideal.map_span]
    have hmem_map : q ∈ Ideal.span ((T₀.image (rename f) : Finset _) : Set _) ↔
        φ q ∈ (Ideal.span (T₀ : Set _)).map Polynomial.C := by
      rw [← hmap]
      exact ⟨fun hq ↦ Ideal.mem_map_of_mem _ hq, fun hq ↦ by
        obtain ⟨q', hq', hqq'⟩ := (Ideal.mem_map_iff_of_surjective φ.toRingHom φ.surjective).mp hq
        exact (φ.injective hqq') ▸ hq'⟩
    rw [hmem_map, Ideal.mem_map_C_iff]
  constructor
  · intro hp i
    obtain ⟨k, hk⟩ := mem_satIdeal_iff.mp hp
    rw [initProd_image_rename_of_strictMono (Fin.strictMono_succAbove v), ← map_pow] at hk
    have hcoeff := (hspan_iff _).mp hk i
    rw [map_mul, finSuccEquiv'_rename_succAbove, Polynomial.coeff_C_mul] at hcoeff
    exact mem_satIdeal_iff.mpr ⟨k, hcoeff⟩
  · intro hcoeff
    have hex : ∀ i : (finSuccEquiv' R v p).support,
        ∃ k : ℕ, initProd T₀ ^ k * (φ p).coeff i.1 ∈ Ideal.span (T₀ : Set _) :=
      fun i ↦ mem_satIdeal_iff.mp (hcoeff i.1)
    choose k hk using hex
    let K : ℕ := (φ p).support.attach.sup k
    refine mem_satIdeal_iff.mpr ⟨K, ?_⟩
    rw [initProd_image_rename_of_strictMono (Fin.strictMono_succAbove v), ← map_pow]
    refine (hspan_iff _).mpr fun i ↦ ?_
    rw [map_mul, finSuccEquiv'_rename_succAbove, Polynomial.coeff_C_mul]
    by_cases his : i ∈ (φ p).support
    · let idx : (φ p).support := ⟨i, his⟩
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (Finset.mem_attach _ idx))
      rw [show K = k idx + d from hd, pow_add, mul_comm (initProd T₀ ^ k idx), mul_assoc]
      exact Ideal.mul_mem_left _ _ (hk idx)
    · rw [Polynomial.notMem_support_iff.mp his, mul_zero]
      exact Ideal.zero_mem _

/-- Membership of a lifted polynomial `rename (Fin.succAbove v) q` in
`satIdeal (T₀.image (rename (Fin.succAbove v)))` reduces to `q ∈ satIdeal T₀`. -/
theorem rename_succAbove_mem_satIdeal_iff [DecidableEq (MvPolynomial (Fin (m + 1)) R)]
    {v : Fin (m + 1)} {T₀ : Finset (MvPolynomial (Fin m) R)} {q : MvPolynomial (Fin m) R} :
    rename (Fin.succAbove v) q ∈ satIdeal (T₀.image (rename (Fin.succAbove v))) ↔
      q ∈ satIdeal T₀ := by
  rw [mem_satIdeal_image_rename_succAbove_iff, finSuccEquiv'_rename_succAbove]
  refine ⟨fun h ↦ by simpa using h 0, fun h i ↦ ?_⟩
  rcases i with _ | i
  · simpa using h
  · simp

/-- Lifting along `Fin.succAbove v` preserves and reflects `IsRegularMod` modulo `satIdeal`. -/
theorem isRegularMod_rename_succAbove_iff [DecidableEq (MvPolynomial (Fin (m + 1)) R)]
    {v : Fin (m + 1)} {T₀ : Finset (MvPolynomial (Fin m) R)} {r : MvPolynomial (Fin m) R} :
    IsRegularMod (rename (Fin.succAbove v) r) (satIdeal (T₀.image (rename (Fin.succAbove v)))) ↔
      IsRegularMod r (satIdeal T₀) := by
  rw [isRegularMod_iff, isRegularMod_iff, rename_succAbove_mem_satIdeal_iff]
  refine and_congr_right fun _ ↦ ⟨fun h q hq ↦ ?_, fun h p hp ↦ ?_⟩
  · have hmul : rename (Fin.succAbove v) r * rename (Fin.succAbove v) q ∈
        satIdeal (T₀.image (rename (Fin.succAbove v))) := by
      rw [← map_mul, rename_succAbove_mem_satIdeal_iff]
      exact hq
    exact rename_succAbove_mem_satIdeal_iff.mp (h _ hmul)
  · rw [mem_satIdeal_image_rename_succAbove_iff] at hp ⊢
    intro i
    have hi := hp i
    rw [map_mul, finSuccEquiv'_rename_succAbove, Polynomial.coeff_C_mul] at hi
    exact h _ hi

/-- Lifting a polynomial family along `Fin.succAbove v` preserves and reflects `IsRegularChain`. -/
theorem isRegularChain_image_rename_succAbove_iff [DecidableEq (MvPolynomial (Fin (m + 1)) R)]
    {v : Fin (m + 1)} {T₀ : Finset (MvPolynomial (Fin m) R)} :
    IsRegularChain (T₀.image (rename (Fin.succAbove v))) ↔ IsRegularChain T₀ := by
  let f : Fin m → Fin (m + 1) := Fin.succAbove v
  have hf : StrictMono f := Fin.strictMono_succAbove v
  have hbelow_eq : ∀ w : Fin m,
      belowMvar (T₀.image (rename f)) (f w) = (belowMvar T₀ w).image (rename f) := by
    intro w
    ext s
    simp only [mem_belowMvar_iff, Finset.mem_image]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, u, huf, hmt⟩
      rw [mainVar_rename_of_strictMono hf t] at hmt
      obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.mp hmt
      exact ⟨t, ⟨ht, w', hf.lt_iff_lt.mp huf, hw'⟩, rfl⟩
    · rintro ⟨t, ⟨ht, w', hw', htw⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, f w', hf hw',
        by rw [mainVar_rename_of_strictMono hf t, htw, Option.map_some]⟩
  constructor
  · intro hRC
    refine ⟨isTriangularSet_iff.mpr ⟨fun t ht ↦ ?_, fun t₁ ht₁ t₂ ht₂ hm ↦ ?_⟩,
      fun t ht w htw ↦ ?_⟩
    · have hs :=
        (isTriangularSet_iff.mp hRC.isTriangularSet).1 (rename f t) (Finset.mem_image_of_mem _ ht)
      rwa [mainVar_rename_of_strictMono hf t, Option.isSome_map] at hs
    · have hm' : mainVar (rename f t₁) = mainVar (rename f t₂) := by
        rw [mainVar_rename_of_strictMono hf t₁, mainVar_rename_of_strictMono hf t₂, hm]
      exact rename_injective f hf.injective
        ((isTriangularSet_iff.mp hRC.isTriangularSet).2 (Finset.mem_image_of_mem _ ht₁)
          (Finset.mem_image_of_mem _ ht₂) hm')
    · have hreg := hRC.2 (rename f t) (Finset.mem_image_of_mem _ ht) (f w)
        (by rw [mainVar_rename_of_strictMono hf t, htw, Option.map_some])
      rw [init_rename_of_strictMono hf t, hbelow_eq w] at hreg
      exact isRegularMod_rename_succAbove_iff.mp hreg
  · intro hRC
    refine ⟨isTriangularSet_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      rw [mainVar_rename_of_strictMono hf t, Option.isSome_map]
      exact (isTriangularSet_iff.mp hRC.isTriangularSet).1 t ht
    · intro s₁ hs₁ s₂ hs₂ hm
      obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hs₁
      obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hs₂
      rw [mainVar_rename_of_strictMono hf t₁, mainVar_rename_of_strictMono hf t₂] at hm
      have hmt : mainVar t₁ = mainVar t₂ := by
        rcases h1 : mainVar t₁ with _ | w₁ <;> rcases h2 : mainVar t₂ with _ | w₂
        · rfl
        · simp [h1, h2] at hm
        · simp [h1, h2] at hm
        · simp only [h1, h2, Option.map_some, Option.some.injEq] at hm
          rw [hf.injective hm]
      rw [(isTriangularSet_iff.mp hRC.isTriangularSet).2 ht₁ ht₂ hmt]
    · intro s hs u hsu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      rw [mainVar_rename_of_strictMono hf t] at hsu
      obtain ⟨w, htw, rfl⟩ := Option.map_eq_some_iff.mp hsu
      rw [init_rename_of_strictMono hf t, hbelow_eq w]
      exact isRegularMod_rename_succAbove_iff.mpr (hRC.2 t ht w htw)

/-- Lifting a regular chain along `Fin.succAbove v` yields a regular chain. -/
theorem IsRegularChain.rename_succAbove [DecidableEq (MvPolynomial (Fin (m + 1)) R)]
    {T₀ : Finset (MvPolynomial (Fin m) R)} (hT₀ : IsRegularChain T₀) (v : Fin (m + 1)) :
    IsRegularChain (T₀.image (rename (Fin.succAbove v))) :=
  isRegularChain_image_rename_succAbove_iff.mpr hT₀

/-- Lifting a regular chain along `Fin.castSucc : Fin m → Fin (m + 1)` yields a regular chain. -/
theorem IsRegularChain.rename_castSucc [DecidableEq (MvPolynomial (Fin (m + 1)) R)]
    {T₀ : Finset (MvPolynomial (Fin m) R)} (hT₀ : IsRegularChain T₀) :
    IsRegularChain (T₀.image (rename Fin.castSucc)) := by
  simpa only [Fin.succAbove_last] using hT₀.rename_succAbove (Fin.last m)

end VariableLifting

/-! ### 3. Saturation degree drop, nonemptiness of quasi-components, and Nullstellensatz -/

section QuasiComponentAndAvoidance

/-- If `w` lies in `satIdeal (insert tMax (T₀.image (rename (Fin.succAbove v))))`, where
`mainVar tMax = some v` and `init tMax` is regular modulo `satIdeal (T₀.image (rename (Fin.succAbove
v)))`, and the degree of `w` in `v` is strictly less than `degVar v tMax`, then `w` already lies in
`satIdeal (T₀.image (rename (Fin.succAbove v)))`. -/
theorem mem_satIdeal_of_mem_satIdeal_insert_of_degVar_lt {R : Type*} [CommRing R] {m : ℕ}
    [DecidableEq (MvPolynomial (Fin (m + 1)) R)] {v : Fin (m + 1)}
    {T₀ : Finset (MvPolynomial (Fin m) R)} {tMax w : MvPolynomial (Fin (m + 1)) R}
    (htMax : mainVar tMax = some v)
    (hreg : IsRegularMod (init tMax) (satIdeal (T₀.image (rename (Fin.succAbove v)))))
    (hw_mem : w ∈ satIdeal (insert tMax (T₀.image (rename (Fin.succAbove v)))))
    (hw_deg : (finSuccEquiv' R v w).natDegree < degVar v tMax) :
    w ∈ satIdeal (T₀.image (rename (Fin.succAbove v))) := by
  classical
  let T' : Finset (MvPolynomial (Fin (m + 1)) R) := T₀.image (rename (Fin.succAbove v))
  have htMax_notMem : tMax ∉ T' := by
    intro hmem
    obtain ⟨s₀, -, hs₀⟩ := Finset.mem_image.mp hmem
    have hvm := mainVar_mem_vars_of_mainVar_eq_some htMax
    rw [← hs₀, vars_rename_of_injective Fin.succAbove_right_injective] at hvm
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hvm
    exact Fin.succAbove_ne v j hj
  let c₀ : MvPolynomial (Fin m) R := (finSuccEquiv' R v tMax).leadingCoeff
  have hc₀_ren : rename (Fin.succAbove v) c₀ = init tMax :=
    rename_succAbove_leadingCoeff_finSuccEquiv' htMax
  have hc₀_reg : IsRegularMod c₀ (satIdeal T₀) := by
    rw [← isRegularMod_rename_succAbove_iff (v := v), hc₀_ren]; exact hreg
  have hprod_reg : IsRegularMod (c₀ * initProd T₀) (satIdeal T₀) :=
    isRegularMod_mul_iff.mpr ⟨hc₀_reg, isRegularMod_initProd_satIdeal hc₀_reg.ne_top⟩
  obtain ⟨k, hk⟩ := mem_satIdeal_iff.mp hw_mem
  have hinit_eq : initProd (insert tMax T') = rename (Fin.succAbove v) (c₀ * initProd T₀) := by
    rw [initProd_def, Finset.prod_insert htMax_notMem, ← initProd_def,
      initProd_image_rename_of_strictMono (Fin.strictMono_succAbove v), ← hc₀_ren, map_mul]
  rw [hinit_eq, ← map_pow] at hk
  have hspan_split : Ideal.span ((insert tMax T' : Finset _) : Set _) =
      Ideal.span {tMax} ⊔ Ideal.span (T' : Set _) := by
    rw [Finset.coe_insert, Set.insert_eq, Ideal.span_union]
  rw [hspan_split, Submodule.mem_sup] at hk
  obtain ⟨u, hu, b, hb, hub⟩ := hk
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hu
  rw [ha, mul_comm tMax a] at hub
  let F := finSuccEquiv' R v tMax
  let A := finSuccEquiv' R v a
  let B := finSuccEquiv' R v b
  let W := finSuccEquiv' R v w
  have heq : Polynomial.C ((c₀ * initProd T₀) ^ k) * W = A * F + B := by
    simpa [F, A, B, W, map_add, map_mul] using (congrArg (finSuccEquiv' R v) hub).symm
  have hB_mem : ∀ i : ℕ, B.coeff i ∈ satIdeal T₀ :=
    mem_satIdeal_image_rename_succAbove_iff.mp (span_le_satIdeal T' hb)
  have hA_mem : ∀ i : ℕ, A.coeff i ∈ satIdeal T₀ := by
    by_contra hnot
    push Not at hnot
    have hsupp_ne : (A.support.filter fun i ↦ A.coeff i ∉ satIdeal T₀).Nonempty := by
      obtain ⟨i₀, hi₀⟩ := hnot
      exact ⟨i₀, Finset.mem_filter.mpr
        ⟨Polynomial.mem_support_iff.mpr fun h0 ↦ hi₀ (h0 ▸ Ideal.zero_mem _), hi₀⟩⟩
    let j := (A.support.filter fun i ↦ A.coeff i ∉ satIdeal T₀).max' hsupp_ne
    have hj_mem : A.coeff j ∉ satIdeal T₀ := (Finset.mem_filter.mp (Finset.max'_mem _ hsupp_ne)).2
    have hj_max : ∀ p : ℕ, j < p → A.coeff p ∈ satIdeal T₀ := by
      intro p hjp
      by_contra hp
      have hp_mem : p ∈ A.support.filter fun i ↦ A.coeff i ∉ satIdeal T₀ :=
        Finset.mem_filter.mpr
          ⟨Polynomial.mem_support_iff.mpr fun h0 ↦ hp (h0 ▸ Ideal.zero_mem _), hp⟩
      exact absurd hjp (not_lt_of_ge (Finset.le_max' _ p hp_mem))
    let d := F.natDegree
    have hdeg_lhs : (Polynomial.C ((c₀ * initProd T₀) ^ k) * W).coeff (j + d) = 0 := by
      rw [Polynomial.coeff_C_mul]
      have hlt : W.natDegree < j + d := by
        have h1 : W.natDegree < d := by
          change (finSuccEquiv' R v w).natDegree < (finSuccEquiv' R v tMax).natDegree
          simpa only [natDegree_finSuccEquiv'] using hw_deg
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    have hsub_mem : (A * F).coeff (j + d) - A.coeff j * c₀ ∈ satIdeal T₀ := by
      rw [Polynomial.coeff_mul]
      have hj_diag : (j, d) ∈ Finset.antidiagonal (j + d) := Finset.mem_antidiagonal.mpr rfl
      rw [← Finset.sum_erase_add _ _ hj_diag,
        show A.coeff j * F.coeff d = A.coeff j * c₀ from rfl, add_sub_cancel_right]
      refine Ideal.sum_mem _ fun pq hpq ↦ ?_
      have hne : pq ≠ (j, d) := (Finset.mem_erase.mp hpq).1
      have hadd : pq.1 + pq.2 = j + d := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hpq).2
      rcases lt_or_ge d pq.2 with hq | hq
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hq, mul_zero]; exact Ideal.zero_mem _
      · have hp_gt : j < pq.1 := by
          rcases eq_or_lt_of_le hq with hqd | hqd
          · exfalso; apply hne; ext <;> omega
          · omega
        exact Ideal.mul_mem_right _ _ (hj_max pq.1 hp_gt)
    have hcoeff_eq : (A * F).coeff (j + d) + B.coeff (j + d) = 0 := by
      have h := congrArg (fun P ↦ P.coeff (j + d)) heq
      rw [hdeg_lhs, Polynomial.coeff_add] at h
      exact h.symm
    have hid : A.coeff j * c₀ = -((A * F).coeff (j + d) - A.coeff j * c₀) - B.coeff (j + d) := by
      linear_combination hcoeff_eq
    have hmul_mem : A.coeff j * c₀ ∈ satIdeal T₀ :=
      hid ▸ Ideal.sub_mem _ (neg_mem hsub_mem) (hB_mem (j + d))
    exact hj_mem (hc₀_reg.mem_of_mul_mem (by rwa [mul_comm]))
  have hprod_mul_mem : ∀ i : ℕ, (c₀ * initProd T₀) ^ k * W.coeff i ∈ satIdeal T₀ := by
    intro i
    have h := congrArg (fun P ↦ P.coeff i) heq
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_mul] at h
    rw [h]
    exact Ideal.add_mem _ (Ideal.sum_mem _ fun pq _ ↦ Ideal.mul_mem_right _ _ (hA_mem pq.1))
      (hB_mem i)
  rw [mem_satIdeal_image_rename_succAbove_iff]
  intro i
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa using hprod_mul_mem i
  · exact ((isRegularMod_pow_iff hk0).mpr hprod_reg).mem_of_mul_mem (hprod_mul_mem i)

/-- Every regular chain over a nontrivial commutative ring has a proper saturated ideal. -/
theorem IsRegularChain.satIdeal_ne_top {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    {T : Finset (MvPolynomial (Fin n) R)} (hT : IsRegularChain T) : satIdeal T ≠ ⊤ := by
  classical
  by_cases hne : T.Nonempty
  · obtain ⟨tMax, htMax, v, hv, hmax⟩ := hT.isTriangularSet.exists_max_mvar hne
    cases n with
    | zero => exact Fin.elim0 v
    | succ m =>
      have hv_notMem : ∀ s ∈ T.erase tMax, v ∉ s.vars := fun s hs hvs ↦ by
        rw [← hT.isTriangularSet.belowMvar_eq_erase htMax hv hmax] at hs
        exact ne_of_lt (vars_belowMvar_lt hs hvs) rfl
      obtain ⟨T₀, hT₀⟩ := exists_finset_image_rename_succAbove hv_notMem
      have hreg : IsRegularMod (init tMax) (satIdeal (T₀.image (rename (Fin.succAbove v)))) := by
        rw [← hT₀, ← hT.isTriangularSet.belowMvar_eq_erase htMax hv hmax]
        exact hT.2 tMax htMax v hv
      intro htop
      have h1 : (1 : MvPolynomial (Fin (m + 1)) R) ∈
          satIdeal (insert tMax (T₀.image (rename (Fin.succAbove v)))) := by
        rw [← hT₀, Finset.insert_erase htMax, htop]; exact Submodule.mem_top
      have h1' := mem_satIdeal_of_mem_satIdeal_insert_of_degVar_lt hv hreg h1 (by
        simp only [map_one, Polynomial.natDegree_one]
        exact degVar_pos_of_mainVar_eq_some hv)
      exact hreg.ne_top ((Ideal.eq_top_iff_one _).mpr h1')
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, satIdeal_empty]
    exact bot_ne_top

private lemma notMem_satIdeal_of_vars_disjoint_mvar_aux {R : Type*} [CommRing R] :
    ∀ (c n : ℕ) (T : Finset (MvPolynomial (Fin n) R)) (f : MvPolynomial (Fin n) R),
      T.card ≤ c → IsRegularChain T → f ≠ 0 →
      (∀ t ∈ T, ∀ v : Fin n, mainVar t = some v → v ∉ f.vars) → f ∉ satIdeal T := by
  intro c
  induction c with
  | zero =>
    intro n T f hcard _ hf0 _
    obtain rfl : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    simpa [satIdeal_empty] using hf0
  | succ c ih =>
    intro n T f hcard hRC hf0 hdisj
    classical
    by_cases hne : T.Nonempty
    · obtain ⟨tMax, htMax, v, hv, hmax⟩ := hRC.isTriangularSet.exists_max_mvar hne
      cases n with
      | zero => exact Fin.elim0 v
      | succ m =>
        obtain ⟨f₀, hf₀⟩ := exists_eq_rename_succAbove_of_notMem_vars (hdisj tMax htMax v hv)
        have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ hf0 (by rw [← hf₀, h0, map_zero])
        have hv_notMem : ∀ s ∈ T.erase tMax, v ∉ s.vars := fun s hs hvs ↦ by
          rw [← hRC.isTriangularSet.belowMvar_eq_erase htMax hv hmax] at hs
          exact ne_of_lt (vars_belowMvar_lt hs hvs) rfl
        obtain ⟨T₀, hT₀⟩ := exists_finset_image_rename_succAbove hv_notMem
        have hRC₀ : IsRegularChain T₀ := isRegularChain_image_rename_succAbove_iff.mp
          (by rw [← hT₀]; exact hRC.erase_max htMax hv hmax)
        have hcard₀ : T₀.card ≤ c := by
          have hcard_eq : (T₀.image (rename (Fin.succAbove v))).card = T₀.card :=
            Finset.card_image_of_injective _ (rename_injective _ Fin.succAbove_right_injective)
          have hlt := Finset.card_erase_lt_of_mem htMax
          rw [hT₀, hcard_eq] at hlt
          omega
        have hdisj₀ : ∀ t₀ ∈ T₀, ∀ w : Fin m, mainVar t₀ = some w → w ∉ f₀.vars := by
          intro t₀ ht₀ w htw hw_f
          have ht_mem : rename (Fin.succAbove v) t₀ ∈ T :=
            Finset.erase_subset _ _ (hT₀ ▸ Finset.mem_image_of_mem _ ht₀)
          have hm_ren : mainVar (rename (Fin.succAbove v) t₀) = some (v.succAbove w) := by
            rw [mainVar_rename_of_strictMono (Fin.strictMono_succAbove v) t₀, htw, Option.map_some]
          apply hdisj _ ht_mem (v.succAbove w) hm_ren
          rw [← hf₀, vars_rename_of_injective (R := R) Fin.succAbove_right_injective]
          exact Finset.mem_image_of_mem _ hw_f
        have hf₀_notMem := ih m T₀ f₀ hcard₀ hRC₀ hf₀_ne hdisj₀
        intro hf_mem
        have hreg : IsRegularMod (init tMax)
            (satIdeal (T₀.image (rename (Fin.succAbove v)))) := by
          rw [← hT₀, ← hRC.isTriangularSet.belowMvar_eq_erase htMax hv hmax]
          exact hRC.2 tMax htMax v hv
        have hf_drop := mem_satIdeal_of_mem_satIdeal_insert_of_degVar_lt hv hreg
          (by rwa [← hT₀, Finset.insert_erase htMax]) (by
            rw [← hf₀, finSuccEquiv'_rename_succAbove, Polynomial.natDegree_C]
            exact degVar_pos_of_mainVar_eq_some hv)
        rw [← hf₀, rename_succAbove_mem_satIdeal_iff] at hf_drop
        exact hf₀_notMem hf_drop
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, satIdeal_empty]
      simpa using hf0

/-- Over a commutative ring, no nonzero polynomial whose variables are disjoint from all main
variables of a regular chain `T` can lie in `satIdeal T`. -/
theorem notMem_satIdeal_of_vars_disjoint_mvar {R : Type*} [CommRing R] {n : ℕ}
    {T : Finset (MvPolynomial (Fin n) R)} (hT : IsRegularChain T)
    {f : MvPolynomial (Fin n) R} (hf0 : f ≠ 0)
    (hdisj : ∀ t ∈ T, ∀ v : Fin n, mainVar t = some v → v ∉ f.vars) : f ∉ satIdeal T :=
  notMem_satIdeal_of_vars_disjoint_mvar_aux T.card n T f le_rfl hT hf0 hdisj

/-- **Nullstellensatz for quasi-components**: over an algebraically closed extension `K / k`, the
vanishing ideal of `quasiComponent K T` equals the radical of `satIdeal T`. -/
theorem vanishingIdeal_quasiComponent_eq_radical_satIdeal {k K : Type*} [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] {n : ℕ} (T : Finset (MvPolynomial (Fin n) k)) :
    vanishingIdeal k (quasiComponent K T) = (satIdeal T).radical := by
  refine le_antisymm ?_ ?_
  · intro f hf
    have hzero : zeroLocus K (rabinowitschIdeal (Ideal.span (T : Set _)) (initProd T * f)) = ∅ := by
      rw [zeroLocus_rabinowitschIdeal_eq_empty_iff_mem_vanishingIdeal, mem_vanishingIdeal_iff]
      intro x hx
      rw [map_mul, mul_eq_zero]
      by_cases hinit : aeval x (initProd T) = 0
      · exact Or.inl hinit
      · exact Or.inr ((mem_vanishingIdeal_iff.mp hf) x
          (mem_quasiComponent_iff.mpr ⟨fun t ht ↦ hx t (Ideal.subset_span ht), hinit⟩))
    have htop := (zeroLocus_eq_empty_iff (K := K)).mp hzero
    obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp (rabinowitschIdeal_eq_top_iff_mem_radical.mp htop)
    rw [mul_pow] at hm
    exact Ideal.mem_radical_iff.mpr ⟨m, mem_satIdeal_iff.mpr ⟨m, hm⟩⟩
  · exact (radical_le_vanishingIdeal_zeroLocus (satIdeal T)).trans
      (vanishingIdeal_anti_mono (quasiComponent_subset_zeroLocus_satIdeal T))

private lemma quasiComponent_nonempty_aux {k K : Type*} [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] {n : ℕ} :
    ∀ (c : ℕ) (T : Finset (MvPolynomial (Fin n) k)),
      T.card ≤ c → IsRegularChain T → (quasiComponent K T).Nonempty := by
  intro c
  induction c with
  | zero =>
    intro T hcard _
    obtain rfl : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    rw [quasiComponent_empty]
    exact ⟨0, Set.mem_univ _⟩
  | succ c ih =>
    intro T hcard hRC
    classical
    by_cases hne : T.Nonempty
    · obtain ⟨tMax, htMax, v, hv, hmax⟩ := hRC.isTriangularSet.exists_max_mvar hne
      set T' := T.erase tMax
      have hcard' : T'.card ≤ c := by
        have hlt : T'.card < T.card := Finset.card_erase_lt_of_mem htMax
        omega
      have hRC' : IsRegularChain T' := hRC.erase_max htMax hv hmax
      have hne' : (quasiComponent K T').Nonempty := ih T' hcard' hRC'
      have hreg : IsRegularMod (init tMax) (satIdeal T') := by
        rw [show T' = belowMvar T v from
          (hRC.isTriangularSet.belowMvar_eq_erase htMax hv hmax).symm]
        exact hRC.2 tMax htMax v hv
      have hnotMem_van : init tMax ∉ vanishingIdeal k (quasiComponent K T') := by
        rw [vanishingIdeal_quasiComponent_eq_radical_satIdeal T']
        rintro ⟨m, hm⟩
        rcases eq_or_ne m 0 with rfl | hm0
        · rw [pow_zero] at hm; exact hreg.ne_top ((Ideal.eq_top_iff_one _).mpr hm)
        · exact ((isRegularMod_pow_iff hm0).mpr hreg).notMem hm
      obtain ⟨x, hxT', hx_init⟩ : ∃ x ∈ quasiComponent K T', aeval x (init tMax) ≠ 0 := by
        by_contra hcon; push Not at hcon
        exact hnotMem_van (mem_vanishingIdeal_iff.mpr hcon)
      let φ : MvPolynomial {j : Fin n // j ≠ v} k →+* K :=
        (aeval (R := k) (x ∘ Subtype.val)).toRingHom
      let P : Polynomial K := (splitVarEquiv k v tMax).map φ
      have hdeg_pos : 0 < P.natDegree := by
        have hl : φ (splitVarEquiv k v tMax).leadingCoeff ≠ 0 := by
          simpa only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, init_eq_of_mainVar_eq_some hv,
            aeval_rename] using hx_init
        rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ hl, ← degVar_def]
        exact degVar_pos_of_mainVar_eq_some hv
      obtain ⟨yv, hyv⟩ := IsAlgClosed.exists_root P
        (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg_pos))
      let x' : Fin n → K := Function.update x v yv
      have haeval_eq : ∀ p : MvPolynomial (Fin n) k, v ∉ p.vars → aeval x' p = aeval x p := by
        intro p hpv
        exact eval₂Hom_congr' rfl
          (fun j hj _ ↦ Function.update_of_ne (fun h ↦ hpv (by subst h; exact hj)) yv x) rfl
      have hv_T' : ∀ s ∈ T', v ∉ s.vars := fun s hs hvs ↦ by
        have hs_b : s ∈ belowMvar T v := by
          rwa [hRC.isTriangularSet.belowMvar_eq_erase htMax hv hmax]
        exact ne_of_lt (vars_belowMvar_lt hs_b hvs) rfl
      refine ⟨x', mem_quasiComponent_iff.mpr ⟨fun s hs ↦ ?_, ?_⟩⟩
      · rcases eq_or_ne s tMax with rfl | hne_t
        · simpa only [x', aeval_update_eq_eval_splitVarEquiv] using hyv.eq_zero
        · have hs' : s ∈ T' := Finset.mem_erase.mpr ⟨hne_t, hs⟩
          rw [haeval_eq s (hv_T' s hs')]
          exact (mem_quasiComponent_iff.mp hxT').1 s hs'
      · have hinit_prod : initProd T = init tMax * initProd T' := by
          rw [initProd_def, ← Finset.insert_erase htMax,
            Finset.prod_insert (Finset.notMem_erase tMax T), ← initProd_def]
        have hv_init_tMax : v ∉ (init tMax).vars := fun hv' ↦
          ne_of_lt (vars_init_subset hv v hv') rfl
        have hv_initProd : v ∉ (initProd T').vars := by
          rw [initProd_def]
          intro hv'
          obtain ⟨s, hs', hvs⟩ := Finset.mem_biUnion.mp (vars_prod _ hv')
          obtain ⟨w, hsw⟩ :=
            Option.isSome_iff_exists.mp ((isTriangularSet_iff.mp hRC'.isTriangularSet).1 s hs')
          have hs_b : s ∈ belowMvar T v := by
            rwa [hRC.isTriangularSet.belowMvar_eq_erase htMax hv hmax]
          obtain ⟨_, u, huv, hsu⟩ := mem_belowMvar_iff.mp hs_b
          have hwv : w < v := (Option.some.inj (hsw.symm.trans hsu)) ▸ huv
          exact ne_of_lt (lt_trans (vars_init_subset hsw v hvs) hwv) rfl
        rw [hinit_prod, map_mul, haeval_eq _ hv_init_tMax, haeval_eq _ hv_initProd]
        exact mul_ne_zero hx_init (mem_quasiComponent_iff.mp hxT').2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, quasiComponent_empty]
      exact ⟨0, Set.mem_univ _⟩

/-- **Nonemptiness of quasi-components**: over any algebraically closed extension `K` of a field
`k`, the quasi-component `quasiComponent K T` of any regular chain `T` is nonempty. -/
theorem IsRegularChain.quasiComponent_nonempty {k K : Type*} [Field k] [Field K] [Algebra k K]
    [IsAlgClosed K] {n : ℕ} {T : Finset (MvPolynomial (Fin n) k)} (hT : IsRegularChain T) :
    (quasiComponent K T).Nonempty :=
  quasiComponent_nonempty_aux T.card T le_rfl hT

private lemma exists_pseudo_div_eq_mul_add_aux {A : Type*} [CommRing A]
    (Q F : Polynomial A) (hF : 0 < F.natDegree) :
    ∀ d : ℕ, Q.natDegree ≤ d →
      ∃ (k : ℕ) (U Rem : Polynomial A),
        Rem.natDegree < F.natDegree ∧
          Polynomial.C (F.leadingCoeff ^ k) * Q = U * F + Rem := by
  intro d
  induction d generalizing Q with
  | zero =>
    intro hQ
    exact ⟨0, 0, Q, lt_of_le_of_lt hQ hF, by simp⟩
  | succ d ih =>
    intro hQ
    by_cases hlt : Q.natDegree < F.natDegree
    · exact ⟨0, 0, Q, hlt, by simp⟩
    · have hle : F.natDegree ≤ Q.natDegree := not_lt.mp hlt
      let Q' := Polynomial.C F.leadingCoeff * Q -
        Polynomial.C Q.leadingCoeff * Polynomial.X ^ (Q.natDegree - F.natDegree) * F
      have hdeg_lt : Q'.natDegree ≤ d := by
        by_cases hQ'0 : Q' = 0
        · simp [hQ'0]
        · have hdeg_strict : Q'.natDegree < Q.natDegree := by
            have hQ0 : Q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hle; omega
            refine (Polynomial.natDegree_lt_iff_degree_lt hQ'0).mpr ?_
            have h1 : (Polynomial.C F.leadingCoeff * Q).degree ≤ (Q.natDegree : WithBot ℕ) :=
              (Polynomial.degree_mul_le _ _).trans
                (by simpa using add_le_add Polynomial.degree_C_le Polynomial.degree_le_natDegree)
            have h2 : (Polynomial.C Q.leadingCoeff * Polynomial.X ^ (Q.natDegree - F.natDegree) *
                F).degree ≤ (Q.natDegree : WithBot ℕ) := by
              refine (Polynomial.degree_mul_le _ _).trans ?_
              refine (add_le_add (Polynomial.degree_C_mul_X_pow_le _ _)
                Polynomial.degree_le_natDegree).trans ?_
              norm_cast; omega
            have hcoeff0 : Q'.coeff Q.natDegree = 0 := by
              simp only [Q', Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc,
                Polynomial.coeff_X_pow_mul']
              have hle' : Q.natDegree - F.natDegree ≤ Q.natDegree := Nat.sub_le _ _
              simp only [hle', ↓reduceIte,
                show Q.natDegree - (Q.natDegree - F.natDegree) = F.natDegree by omega,
                Polynomial.coeff_natDegree]
              ring
            exact lt_of_le_of_ne ((Polynomial.degree_sub_le _ _).trans (max_le h1 h2)) fun heq ↦
              hQ'0 (Polynomial.leadingCoeff_eq_zero.mp (by
                rw [Polynomial.leadingCoeff, Polynomial.natDegree_eq_of_degree_eq_some heq]
                exact hcoeff0))
          omega
      obtain ⟨k, U, Rem, hRem, hdiv⟩ := ih Q' hdeg_lt
      refine ⟨k + 1,
        U + Polynomial.C (F.leadingCoeff ^ k) * Polynomial.C Q.leadingCoeff *
          Polynomial.X ^ (Q.natDegree - F.natDegree),
        Rem, hRem, ?_⟩
      calc
        Polynomial.C (F.leadingCoeff ^ (k + 1)) * Q
          = Polynomial.C (F.leadingCoeff ^ k) * (Polynomial.C F.leadingCoeff * Q) := by
            rw [pow_succ, map_mul, mul_assoc]
        _ = Polynomial.C (F.leadingCoeff ^ k) *
              (Q' + Polynomial.C Q.leadingCoeff * Polynomial.X ^ (Q.natDegree - F.natDegree) *
                F) := by
            simp only [Q', sub_add_cancel]
        _ = Polynomial.C (F.leadingCoeff ^ k) * Q' +
              Polynomial.C (F.leadingCoeff ^ k) * Polynomial.C Q.leadingCoeff *
                Polynomial.X ^ (Q.natDegree - F.natDegree) * F := by ring
        _ = _ := by rw [hdiv]; ring

/-- Pseudo-division in `Polynomial A` over any commutative ring `A`: for `0 < F.natDegree`,
some power of `F.leadingCoeff` times `Q` reduces modulo `F` to a remainder of degree strictly
less than `F.natDegree`. -/
theorem exists_pseudo_div_eq_mul_add {A : Type*} [CommRing A]
    (Q F : Polynomial A) (hF : 0 < F.natDegree) :
    ∃ (k : ℕ) (U Rem : Polynomial A),
      Rem.natDegree < F.natDegree ∧
        Polynomial.C (F.leadingCoeff ^ k) * Q = U * F + Rem :=
  exists_pseudo_div_eq_mul_add_aux Q F hF Q.natDegree le_rfl

/-- Lifting regularity of `r₀` modulo `satIdeal T₀` into `satIdeal (insert tMax (T₀.image
(rename (Fin.succAbove v))))` when `mainVar tMax = some v` and `insert tMax ...` is a regular
chain. -/
theorem isRegularMod_insert_of_rename_succAbove {R : Type*} [CommRing R] [Nontrivial R]
    {m : ℕ} [DecidableEq (MvPolynomial (Fin (m + 1)) R)] {v : Fin (m + 1)}
    {T₀ : Finset (MvPolynomial (Fin m) R)} {tMax : MvPolynomial (Fin (m + 1)) R}
    (htMax : mainVar tMax = some v)
    (hT_ins : IsRegularChain (insert tMax (T₀.image (rename (Fin.succAbove v)))))
    (hreg_T' : IsRegularMod (init tMax) (satIdeal (T₀.image (rename (Fin.succAbove v)))))
    {r₀ : MvPolynomial (Fin m) R} (hr₀ : IsRegularMod r₀ (satIdeal T₀)) :
    IsRegularMod (rename (Fin.succAbove v) r₀)
      (satIdeal (insert tMax (T₀.image (rename (Fin.succAbove v))))) := by
  let T' : Finset (MvPolynomial (Fin (m + 1)) R) := T₀.image (rename (Fin.succAbove v))
  let T : Finset (MvPolynomial (Fin (m + 1)) R) := insert tMax T'
  let r := rename (Fin.succAbove v) r₀
  have hinit_reg : IsRegularMod (init tMax) (satIdeal T) :=
    isRegularMod_init_of_mem_satIdeal hT_ins.satIdeal_ne_top (Finset.mem_insert_self tMax T')
  have hdeg_pos : 0 < (finSuccEquiv' R v tMax).natDegree := by
    rw [natDegree_finSuccEquiv']; exact degVar_pos_of_mainVar_eq_some htMax
  refine isRegularMod_iff.mpr ⟨fun hrmem ↦ ?_, fun q hqmul ↦ ?_⟩
  · have hdrop := mem_satIdeal_of_mem_satIdeal_insert_of_degVar_lt htMax hreg_T' hrmem (by
      rw [finSuccEquiv'_rename_succAbove, Polynomial.natDegree_C]
      exact degVar_pos_of_mainVar_eq_some htMax)
    exact hr₀.notMem (rename_succAbove_mem_satIdeal_iff.mp hdrop)
  · obtain ⟨k, U, Rem, hRem_deg, hdiv⟩ :=
      exists_pseudo_div_eq_mul_add (finSuccEquiv' R v q) (finSuccEquiv' R v tMax) hdeg_pos
    let u := (finSuccEquiv' R v).symm U
    let rem := (finSuccEquiv' R v).symm Rem
    have hdiv_mv : init tMax ^ k * q = u * tMax + rem := by
      apply (finSuccEquiv' R v).injective
      have hc₀ : rename (Fin.succAbove v) (finSuccEquiv' R v tMax).leadingCoeff = init tMax :=
        rename_succAbove_leadingCoeff_finSuccEquiv' htMax
      rw [map_add, map_mul, map_mul, map_pow, AlgEquiv.apply_symm_apply,
        AlgEquiv.apply_symm_apply, ← hc₀, finSuccEquiv'_rename_succAbove, ← map_pow]
      exact hdiv
    have hrem_mul : r * rem ∈ satIdeal T := by
      have h1 : r * (u * tMax) ∈ satIdeal T :=
        Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
          (span_le_satIdeal T (Ideal.subset_span (Finset.mem_insert_self tMax T'))))
      have h2 : r * (init tMax ^ k * q) ∈ satIdeal T := by
        rw [mul_left_comm]; exact Ideal.mul_mem_left _ _ hqmul
      rw [show r * rem = r * (init tMax ^ k * q) - r * (u * tMax) by rw [hdiv_mv, mul_add]; ring]
      exact Ideal.sub_mem _ h2 h1
    have hrem_deg' : (finSuccEquiv' R v (r * rem)).natDegree < degVar v tMax := by
      rw [map_mul, finSuccEquiv'_rename_succAbove]
      refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
      simpa only [rem, AlgEquiv.apply_symm_apply, natDegree_finSuccEquiv'] using hRem_deg
    have hrem_T' :=
      mem_satIdeal_of_mem_satIdeal_insert_of_degVar_lt htMax hreg_T' hrem_mul hrem_deg'
    rw [mem_satIdeal_image_rename_succAbove_iff] at hrem_T'
    have hrem_mem_T' : rem ∈ satIdeal T' := by
      rw [mem_satIdeal_image_rename_succAbove_iff]
      intro i
      have hi := hrem_T' i
      change (finSuccEquiv' R v (r * (finSuccEquiv' R v).symm Rem)).coeff i ∈ satIdeal T₀ at hi
      rw [map_mul, finSuccEquiv'_rename_succAbove, AlgEquiv.apply_symm_apply,
        Polynomial.coeff_C_mul] at hi
      simpa only [rem, AlgEquiv.apply_symm_apply] using hr₀.mem_of_mul_mem hi
    have hq_pow : init tMax ^ k * q ∈ satIdeal T := by
      rw [hdiv_mv]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _
          (span_le_satIdeal T (Ideal.subset_span (Finset.mem_insert_self tMax T'))))
        (satIdeal_mono_of_subset (Finset.subset_insert tMax T') hrem_mem_T')
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa using hq_pow
    · exact ((isRegularMod_pow_iff hk0).mpr hinit_reg).mem_of_mul_mem hq_pow

/-- For a regular chain `T` with maximum-variable element `tMax` (`mainVar tMax = some v`) and a
polynomial `r` not involving `v`, `r` is regular modulo `satIdeal (T.erase tMax)` iff it is
regular modulo `satIdeal T`. -/
theorem IsRegularChain.isRegularMod_erase_max_iff {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} [DecidableEq (MvPolynomial (Fin n) R)]
    {T : Finset (MvPolynomial (Fin n) R)} (hT : IsRegularChain T)
    {tMax : MvPolynomial (Fin n) R} (htMax : tMax ∈ T) {v : Fin n} (hv : mainVar tMax = some v)
    (hmax : ∀ t ∈ T, ∀ w : Fin n, mainVar t = some w → w ≤ v)
    {r : MvPolynomial (Fin n) R} (hrv : v ∉ r.vars) :
    IsRegularMod r (satIdeal (T.erase tMax)) ↔ IsRegularMod r (satIdeal T) := by
  classical
  cases n with
  | zero => exact Fin.elim0 v
  | succ m =>
    have hv_notMem : ∀ s ∈ T.erase tMax, v ∉ s.vars := fun s hs hvs ↦ by
      rw [← hT.isTriangularSet.belowMvar_eq_erase htMax hv hmax] at hs
      exact ne_of_lt (vars_belowMvar_lt hs hvs) rfl
    obtain ⟨T₀, hT₀⟩ := exists_finset_image_rename_succAbove hv_notMem
    obtain ⟨r₀, hr₀⟩ := exists_eq_rename_succAbove_of_notMem_vars hrv
    have hreg_T' : IsRegularMod (init tMax) (satIdeal (T₀.image (rename (Fin.succAbove v)))) := by
      rw [← hT₀, ← hT.isTriangularSet.belowMvar_eq_erase htMax hv hmax]
      exact hT.2 tMax htMax v hv
    have hT_ins : IsRegularChain (insert tMax (T₀.image (rename (Fin.succAbove v)))) := by
      rwa [← hT₀, Finset.insert_erase htMax]
    constructor
    · intro hr_erase
      rw [hT₀, ← hr₀, isRegularMod_rename_succAbove_iff] at hr_erase
      have hres := isRegularMod_insert_of_rename_succAbove hv hT_ins hreg_T' hr_erase
      rwa [hr₀, ← hT₀, Finset.insert_erase htMax] at hres
    · intro hr_T
      rw [hT₀, ← hr₀, isRegularMod_rename_succAbove_iff, isRegularMod_iff]
      refine ⟨fun hrm ↦ hr_T.notMem ?_, fun q₀ hq₀ ↦ ?_⟩
      · rw [← hr₀]
        exact satIdeal_mono_of_subset (Finset.erase_subset tMax T)
          (by rwa [hT₀, rename_succAbove_mem_satIdeal_iff])
      · have hmul_T : r * rename (Fin.succAbove v) q₀ ∈ satIdeal T :=
          satIdeal_mono_of_subset (Finset.erase_subset tMax T)
            (by rwa [hT₀, ← hr₀, ← map_mul, rename_succAbove_mem_satIdeal_iff])
        have hq_T : rename (Fin.succAbove v) q₀ ∈
            satIdeal (insert tMax (T₀.image (rename (Fin.succAbove v)))) := by
          rw [← hT₀, Finset.insert_erase htMax]
          exact hr_T.mem_of_mul_mem hmul_T
        have hdrop := mem_satIdeal_of_mem_satIdeal_insert_of_degVar_lt hv hreg_T' hq_T (by
          rw [finSuccEquiv'_rename_succAbove, Polynomial.natDegree_C]
          exact degVar_pos_of_mainVar_eq_some hv)
        exact rename_succAbove_mem_satIdeal_iff.mp hdrop

private lemma isRegularMod_filter_downward_iff_aux {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (hP : ∀ a b : Fin n, a ≤ b → P b → P a) :
    ∀ (c : ℕ) (T : Finset (MvPolynomial (Fin n) R)) (r : MvPolynomial (Fin n) R),
      T.card ≤ c → IsRegularChain T →
      (∀ t ∈ T, ∀ w : Fin n, mainVar t = some w → ¬ P w → w ∉ r.vars) →
      (IsRegularMod r (satIdeal (T.filter fun s ↦ ∃ w, P w ∧ mainVar s = some w)) ↔
        IsRegularMod r (satIdeal T)) := by
  intro c
  induction c with
  | zero =>
    intro T r hcard _ _
    obtain rfl : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    simp
  | succ c ih =>
    intro T r hcard hRC hr
    classical
    by_cases hne : T.Nonempty
    · obtain ⟨tMax, htMax, wMax, hwMax, hmax⟩ := hRC.isTriangularSet.exists_max_mvar hne
      by_cases hPw : P wMax
      · have hfilt : (T.filter fun s ↦ ∃ w, P w ∧ mainVar s = some w) = T := by
          ext s
          simp only [Finset.mem_filter]
          refine ⟨fun h ↦ h.1, fun hs ↦ ?_⟩
          obtain ⟨w, hsw⟩ :=
            Option.isSome_iff_exists.mp ((isTriangularSet_iff.mp hRC.isTriangularSet).1 s hs)
          exact ⟨hs, w, hP w wMax (hmax s hs w hsw) hPw, hsw⟩
        rw [hfilt]
      · have hw_notMem : wMax ∉ r.vars := hr tMax htMax wMax hwMax hPw
        have hfilt_erase : ((T.erase tMax).filter fun s ↦ ∃ w, P w ∧ mainVar s = some w) =
            (T.filter fun s ↦ ∃ w, P w ∧ mainVar s = some w) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_erase]
          refine ⟨fun ⟨⟨_, hs⟩, h⟩ ↦ ⟨hs, h⟩, fun ⟨hs, w, hPw', hsw⟩ ↦ ⟨⟨?_, hs⟩, w, hPw', hsw⟩⟩
          rintro rfl; rw [hwMax] at hsw; exact hPw ((Option.some.inj hsw) ▸ hPw')
        have hcard' : (T.erase tMax).card ≤ c := by
          have hlt := Finset.card_erase_lt_of_mem htMax; omega
        have hih := ih (T.erase tMax) r hcard' (hRC.erase_max htMax hwMax hmax)
          (fun t ht ↦ hr t (Finset.erase_subset _ _ ht))
        rw [hfilt_erase] at hih
        exact hih.trans (hRC.isRegularMod_erase_max_iff htMax hwMax hmax hw_notMem)
    · obtain rfl : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp

/-- For a regular chain `T` and any downward-closed predicate `P : Fin n → Prop`, regularity of `r`
modulo the filtered slice `T.filter (fun s ↦ ∃ w, P w ∧ mainVar s = some w)` is equivalent to
regularity modulo `satIdeal T` whenever `r` avoids all main variables of `T` failing `P`. -/
theorem IsRegularChain.isRegularMod_filter_downward_iff {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (hP : ∀ a b : Fin n, a ≤ b → P b → P a)
    {T : Finset (MvPolynomial (Fin n) R)} (hT : IsRegularChain T)
    {r : MvPolynomial (Fin n) R}
    (hr : ∀ t ∈ T, ∀ w : Fin n, mainVar t = some w → ¬ P w → w ∉ r.vars) :
    IsRegularMod r (satIdeal (T.filter fun s ↦ ∃ w, P w ∧ mainVar s = some w)) ↔
      IsRegularMod r (satIdeal T) :=
  isRegularMod_filter_downward_iff_aux P hP T.card T r le_rfl hT hr

/-- For a regular chain `T`, regularity of `r` modulo `satIdeal (belowMvar T v)` is equivalent to
regularity modulo `satIdeal T` whenever `r` avoids all main variables of `T` that are `≥ v`. -/
theorem IsRegularChain.isRegularMod_belowMvar_iff {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    {T : Finset (MvPolynomial (Fin n) R)} (hT : IsRegularChain T) (v : Fin n)
    {r : MvPolynomial (Fin n) R}
    (hr : ∀ t ∈ T, ∀ w : Fin n, mainVar t = some w → v ≤ w → w ∉ r.vars) :
    IsRegularMod r (satIdeal (MvPolynomial.belowMvar T v)) ↔ IsRegularMod r (satIdeal T) := by
  classical
  have hfilt : MvPolynomial.belowMvar T v = T.filter fun s ↦ ∃ w, w < v ∧ mainVar s = some w := by
    ext s
    simp only [mem_belowMvar_iff, Finset.mem_filter]
  rw [hfilt]
  exact hT.isRegularMod_filter_downward_iff (· < v) (fun _ _ hab hbv ↦ lt_of_le_of_lt hab hbv)
    (fun t ht w htw hnot ↦ hr t ht w htw (not_lt.mp hnot))

end QuasiComponentAndAvoidance

/-! ### 4. Algebraic regularity helpers and concrete `Fin 3` witnesses -/

section ConcreteWitnesses

/-- Main variable and initial of `c * X v ^ d - C a` (`1 ≤ d`, `c ≠ 0`, all variables of `c`
strictly below `v`). -/
theorem mainVar_and_init_mul_X_pow_sub_C {R : Type*} [CommRing R] {n : ℕ} {v : Fin n}
    {c : MvPolynomial (Fin n) R} (hc0 : c ≠ 0) (hcv : ∀ j ∈ c.vars, j < v)
    {d : ℕ} (hd : 1 ≤ d) (a : R) :
    mainVar (c * X v ^ d - C a) = some v ∧ init (c * X v ^ d - C a) = c := by
  have hnt : Nontrivial R :=
    ⟨⟨0, 1, fun h01 ↦ hc0 (by rw [← one_mul c, ← C_1, ← h01, C_0, zero_mul])⟩⟩
  have hv_c : v ∉ c.vars := fun h ↦ ne_of_lt (hcv v h) rfl
  have hc_deg0 : (splitVarEquiv R v c).natDegree = 0 := by
    rw [← degVar_def, degVar_eq_zero_iff_notMem_vars]; exact hv_c
  have hc_eq : splitVarEquiv R v c = Polynomial.C ((splitVarEquiv R v c).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hc_deg0
  let c₀ : MvPolynomial {j : Fin n // j ≠ v} R := (splitVarEquiv R v c).coeff 0
  have hc_ren : rename Subtype.val c₀ = c := by
    rw [← splitVarEquiv_symm_C R v, ← hc_eq, AlgEquiv.symm_apply_apply]
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hc0 (by rw [← hc_ren, h0, map_zero])
  have hsplit : splitVarEquiv R v (c * X v ^ d - C a) =
      Polynomial.C c₀ * Polynomial.X ^ d - Polynomial.C (C a) := by
    simp only [map_sub, map_mul, map_pow, splitVarEquiv_X_self, splitVarEquiv_C]
    rw [← hc_eq]
  have hlt : (Polynomial.C (-(C a : MvPolynomial {j : Fin n // j ≠ v} R))).degree <
      (Polynomial.C c₀ * Polynomial.X ^ d).degree := by
    refine lt_of_le_of_lt Polynomial.degree_C_le ?_
    rw [Polynomial.degree_C_mul_X_pow d hc₀_ne]
    exact Nat.cast_pos.mpr hd
  have hnat_deg : (splitVarEquiv R v (c * X v ^ d - C a)).natDegree = d := by
    rw [hsplit, sub_eq_add_neg, ← Polynomial.C_neg,
      Polynomial.natDegree_add_eq_left_of_degree_lt hlt,
      Polynomial.natDegree_C_mul_X_pow d c₀ hc₀_ne]
  have hv_mem : v ∈ (c * X v ^ d - C a).vars := by
    by_contra hv_not
    exact Nat.ne_of_gt hd
      (by rw [← hnat_deg, ← degVar_def]; exact degVar_eq_zero_iff_notMem_vars.mpr hv_not)
  have hle_vars : ∀ j ∈ (c * X v ^ d - C a).vars, j ≤ v := by
    intro j hj
    rw [sub_eq_add_neg, ← map_neg] at hj
    rcases Finset.mem_union.mp (vars_add_subset _ _ hj) with hj1 | hj2
    · rcases Finset.mem_union.mp (vars_mul _ _ hj1) with hjc | hjX
      · exact (hcv j hjc).le
      · exact le_of_eq (Finset.mem_singleton.mp (vars_X.subset (vars_pow (X v) d hjX)))
    · simp only [vars_C, Finset.notMem_empty] at hj2
  have hmvar : mainVar (c * X v ^ d - C a) = some v := mainVar_eq_some_iff.mpr ⟨hv_mem, hle_vars⟩
  refine ⟨hmvar, ?_⟩
  rw [init_eq_of_mainVar_eq_some hmvar, hsplit, sub_eq_add_neg, ← Polynomial.C_neg,
    add_comm (Polynomial.C c₀ * Polynomial.X ^ d),
    Polynomial.leadingCoeff_add_of_degree_lt hlt, Polynomial.leadingCoeff_C_mul_X_pow, hc_ren]

/-- If `r * s - 1 ∈ I` for a proper ideal `I`, then `r` is regular modulo `I`. -/
theorem isRegularMod_of_mul_sub_one_mem {R : Type*} [CommRing R] {σ : Type*}
    {I : Ideal (MvPolynomial σ R)} (hI : I ≠ ⊤) {r s : MvPolynomial σ R}
    (hinv : r * s - 1 ∈ I) : IsRegularMod r I := by
  refine isRegularMod_iff.mpr ⟨fun hr ↦ hI ?_, fun q hq ↦ ?_⟩
  · rw [Ideal.eq_top_iff_one, show (1 : MvPolynomial σ R) = r * s - (r * s - 1) by ring]
    exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hr) hinv
  · rw [show q = s * (r * q) - q * (r * s - 1) by ring]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hq) (Ideal.mul_mem_left _ _ hinv)

/-- Over a field `k`, any nonzero constant polynomial `C a` is a unit in `MvPolynomial (Fin n) k`.
-/
theorem isUnit_C_of_ne_zero {k : Type*} [Field k] {n : ℕ} {a : k} (ha : a ≠ 0) :
    IsUnit (C a : MvPolynomial (Fin n) k) :=
  ⟨⟨C a, C a⁻¹, by rw [← map_mul, mul_inv_cancel₀ ha, map_one],
    by rw [← map_mul, inv_mul_cancel₀ ha, map_one]⟩, rfl⟩

/-- Any unit `u` is regular modulo every proper ideal `I ≠ ⊤`. -/
theorem isRegularMod_of_isUnit {R : Type*} [CommRing R] {σ : Type*}
    {I : Ideal (MvPolynomial σ R)} (hI : I ≠ ⊤) {u : MvPolynomial σ R} (hu : IsUnit u) :
    IsRegularMod u I := by
  obtain ⟨u, rfl⟩ := hu
  refine isRegularMod_iff.mpr ⟨fun hu_mem ↦ hI ((Ideal.eq_top_iff_one I).mpr ?_), fun q hq ↦ ?_⟩
  · simpa using Ideal.mul_mem_left I (↑u⁻¹ : MvPolynomial σ R) hu_mem
  · simpa using Ideal.mul_mem_left I (↑u⁻¹ : MvPolynomial σ R) hq

/-- Positive witness in `MvPolynomial (Fin 3) ℚ`:
`T₁ = {X 0 ^ 2 - 2, 2 * X 1 ^ 2 - 3, X 0 * X 2 - 1}` is a regular chain. -/
theorem isRegularChain_witness_fin_three_rat :
    IsRegularChain
      ({(X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) ^ 2 - 2,
        2 * X (1 : Fin 3) ^ 2 - 3,
        X (0 : Fin 3) * X (2 : Fin 3) - 1} : Finset (MvPolynomial (Fin 3) ℚ)) := by
  let p₀ : MvPolynomial (Fin 3) ℚ := X 0 ^ 2 - 2
  let p₁ : MvPolynomial (Fin 3) ℚ := 2 * X 1 ^ 2 - 3
  let p₂ : MvPolynomial (Fin 3) ℚ := X 0 * X 2 - 1
  have h2 : (2 : MvPolynomial (Fin 3) ℚ) = C 2 := by
    rw [← Nat.cast_ofNat (R := ℚ), map_natCast, Nat.cast_ofNat]
  have h3 : (3 : MvPolynomial (Fin 3) ℚ) = C 3 := by
    rw [← Nat.cast_ofNat (R := ℚ), map_natCast, Nat.cast_ofNat]
  have hp₀ : mainVar p₀ = some 0 ∧ init p₀ = 1 := by
    rw [show p₀ = 1 * X 0 ^ 2 - C 2 by change X 0 ^ 2 - 2 = _; rw [one_mul, h2]]
    exact mainVar_and_init_mul_X_pow_sub_C one_ne_zero (fun _ h ↦ by simp at h) (by omega) 2
  have hp₁ : mainVar p₁ = some 1 ∧ init p₁ = C 2 := by
    rw [show p₁ = C 2 * X 1 ^ 2 - C 3 by change 2 * X 1 ^ 2 - 3 = _; rw [h2, h3]]
    exact mainVar_and_init_mul_X_pow_sub_C (C_ne_zero.mpr (by norm_num))
      (fun _ h ↦ by simp at h) (by omega) 3
  have hp₂ : mainVar p₂ = some 2 ∧ init p₂ = X 0 := by
    rw [show p₂ = X 0 * X 2 ^ 1 - C 1 by simp [p₂]]
    exact mainVar_and_init_mul_X_pow_sub_C (X_ne_zero 0)
      (fun j hj ↦ by simp only [vars_X, Finset.mem_singleton] at hj; rw [hj]; decide) le_rfl 1
  have hrc₀ : IsRegularChain ({p₀} : Finset (MvPolynomial (Fin 3) ℚ)) := by
    simpa using isRegularChain_empty.insert_gt hp₀.1 (fun _ h ↦ absurd h (Finset.notMem_empty _))
      (by rw [hp₀.2, satIdeal_empty, isRegularMod_one_iff]; exact bot_ne_top)
  have hrc₁ : IsRegularChain ({p₀, p₁} : Finset (MvPolynomial (Fin 3) ℚ)) := by
    have hgt : ∀ s ∈ ({p₀} : Finset (MvPolynomial (Fin 3) ℚ)), ∀ w : Fin 3,
        mainVar s = some w → w < 1 := fun s hs w hsw ↦ by
      rw [Finset.mem_singleton.mp hs, hp₀.1] at hsw; rw [← Option.some.inj hsw]; decide
    have h1 := hrc₀.insert_gt hp₁.1 hgt (by
      rw [hp₁.2]
      exact isRegularMod_of_isUnit hrc₀.satIdeal_ne_top (isUnit_C_of_ne_zero (by norm_num)))
    rwa [Finset.pair_comm] at h1
  have hgt₂ : ∀ s ∈ ({p₀, p₁} : Finset (MvPolynomial (Fin 3) ℚ)), ∀ w : Fin 3,
      mainVar s = some w → w < 2 := fun s hs w hsw ↦ by
    rcases Finset.mem_insert.mp hs with rfl | hs1
    · rw [hp₀.1] at hsw; rw [← Option.some.inj hsw]; decide
    · rw [Finset.mem_singleton.mp hs1, hp₁.1] at hsw; rw [← Option.some.inj hsw]; decide
  have hreg₂ : IsRegularMod (init p₂)
      (satIdeal ({p₀, p₁} : Finset (MvPolynomial (Fin 3) ℚ))) := by
    rw [hp₂.2]
    refine isRegularMod_of_mul_sub_one_mem hrc₁.satIdeal_ne_top (s := C (2⁻¹ : ℚ) * X 0) ?_
    have hp₀_sat : p₀ ∈ satIdeal ({p₀, p₁} : Finset (MvPolynomial (Fin 3) ℚ)) :=
      span_le_satIdeal _ (Ideal.subset_span (Finset.mem_insert_self p₀ {p₁}))
    have heq : X (0 : Fin 3) * (C (2⁻¹ : ℚ) * X 0) - 1 = C (2⁻¹ : ℚ) * p₀ := by
      calc
        X (0 : Fin 3) * (C (2⁻¹ : ℚ) * X 0) - 1
          = C (2⁻¹ : ℚ) * X 0 ^ 2 - C (2⁻¹ : ℚ) * C 2 := by
              rw [← map_mul, inv_mul_cancel₀ (by norm_num), map_one]; ring
        _ = C (2⁻¹ : ℚ) * p₀ := by rw [← mul_sub, ← h2]
    rw [heq]; exact Ideal.mul_mem_left _ _ hp₀_sat
  have hset : insert p₂ ({p₀, p₁} : Finset (MvPolynomial (Fin 3) ℚ)) = {p₀, p₁, p₂} :=
    Finset.ext fun x ↦ by simp [or_comm, or_left_comm]
  exact hset ▸ hrc₁.insert_gt hp₂.1 hgt₂ hreg₂

/-- Negative non-regular chain witness in `MvPolynomial (Fin 3) ℚ`:
`{X 0 ^ 2 - 1, (X 0 - 1) * X 1 - 1}` is not a regular chain. -/
theorem not_isRegularChain_witness_fin_three_rat :
    ¬ IsRegularChain
      ({(X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) ^ 2 - 1,
        (X (0 : Fin 3) - 1) * X (1 : Fin 3) - 1} : Finset (MvPolynomial (Fin 3) ℚ)) := by
  let q₀ : MvPolynomial (Fin 3) ℚ := X 0 ^ 2 - 1
  let q₁ : MvPolynomial (Fin 3) ℚ := (X 0 - 1) * X 1 - 1
  let T₂ : Finset (MvPolynomial (Fin 3) ℚ) := {q₀, q₁}
  intro hrc
  have hq₀ : mainVar q₀ = some 0 ∧ init q₀ = 1 := by
    rw [show q₀ = 1 * X 0 ^ 2 - C 1 by simp [q₀]]
    exact mainVar_and_init_mul_X_pow_sub_C one_ne_zero (fun _ h ↦ by simp at h) (by omega) 1
  have hc_ne : (X (0 : Fin 3) - 1 : MvPolynomial (Fin 3) ℚ) ≠ 0 := fun h0 ↦ by
    have h := congrArg (eval (0 : Fin 3 → ℚ)) h0; simp at h
  have hq₁ : mainVar q₁ = some 1 ∧ init q₁ = X 0 - 1 := by
    rw [show q₁ = (X 0 - 1) * X 1 ^ 1 - C 1 by simp [q₁]]
    refine mainVar_and_init_mul_X_pow_sub_C hc_ne (fun j hj ↦ ?_) le_rfl 1
    rw [sub_eq_add_neg, ← C_1, ← map_neg] at hj
    rcases Finset.mem_union.mp (vars_add_subset _ _ hj) with hj1 | hj2
    · rw [Finset.mem_singleton.mp (vars_X.subset hj1)]; decide
    · simp only [vars_C, Finset.notMem_empty] at hj2
  have hbelow : belowMvar T₂ 1 = {q₀} := by
    ext s
    simp only [mem_belowMvar_iff, T₂, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ by subst h; exact ⟨Or.inl rfl, 0, by decide, hq₀.1⟩⟩
    rintro ⟨rfl | rfl, w, hw1, hsw⟩
    · rfl
    · rw [hq₁.1] at hsw; exact absurd ((Option.some.inj hsw).symm ▸ hw1) (lt_irrefl 1)
  have hreg : IsRegularMod (X 0 - 1) (satIdeal ({q₀} : Finset (MvPolynomial (Fin 3) ℚ))) := by
    have h2 := hrc.2 q₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self q₁)) 1 hq₁.1
    rwa [hq₁.2, hbelow] at h2
  have hmul : (X (0 : Fin 3) - 1) * (X 0 + 1) ∈
      satIdeal ({q₀} : Finset (MvPolynomial (Fin 3) ℚ)) := by
    rw [show (X (0 : Fin 3) - 1) * (X 0 + 1) = q₀ by simp only [q₀]; ring]
    exact span_le_satIdeal _ (Ideal.subset_span (Finset.mem_singleton_self q₀))
  obtain ⟨m, hm⟩ := mem_satIdeal_iff.mp (hreg.mem_of_mul_mem hmul)
  have hprod : initProd ({q₀} : Finset (MvPolynomial (Fin 3) ℚ)) = 1 := by
    rw [initProd_def, Finset.prod_singleton, hq₀.2]
  rw [hprod, one_pow, one_mul, Finset.coe_singleton, Ideal.mem_span_singleton] at hm
  obtain ⟨a, ha⟩ := hm
  have hev := congrArg (eval (fun _ : Fin 3 ↦ (1 : ℚ))) ha
  simp [q₀] at hev

end ConcreteWitnesses

end PaperLib.MvPolynomial

end
