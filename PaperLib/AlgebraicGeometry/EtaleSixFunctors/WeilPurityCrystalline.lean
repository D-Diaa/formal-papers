module

public import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.CartierIsomorphism.Isomorphism
public import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.PoincareLemma
public import PaperLib.AlgebraicGeometry.PerverseSheaves.GrothendieckLefschetz
public import PaperLib.AlgebraicGeometry.Prismatization.CartierWittDivisor
public import PaperLib.AlgebraicGeometry.Sites.Syntomic
public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.Kloosterman.Defs
public import PaperLib.RingTheory.Dagger.MonskyWashnitzerCohomology
public import PaperLib.RingTheory.WittVector.Truncated
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Countable
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Deligne Weil II Weight Filtrations, Katz–Messing, Kloosterman Bounds, and Crystalline/Syntomic

Building on `PaperLib.AlgebraicGeometry.PerverseSheaves` (`FrobeniusWeight`, `WeilPurity`,
`WeilConjectures`, `GrothendieckLefschetz`), `PaperLib.NumberTheory.Kloosterman.Defs`,
`PaperLib.AlgebraicGeometry.LogCrystallineCohomology`, `PaperLib.AlgebraicGeometry.Sites`,
`PaperLib.RingTheory.Dagger.MonskyWashnitzerCohomology`, and
`PaperLib.RingTheory.WittVector.Truncated`, this module develops:

1. **Deligne Weil II mixed weight filtrations, morphism strictness, and uniqueness
   (`Module.End.IsIotaWeightFiltration`)**:
   increasing Frobenius-invariant submodule filtrations `W : ℤ →o Submodule E V` whose `m`-th
   graded subquotients `weightSubquotient W m` carry `ι`-punctually pure induced endomorphisms of
   weight `m`, single-step pure filtrations (`pureStepFiltration`), interval eigenvalue bounds on
   filtration pieces (`HasIotaWeightsLE`) and quotients (`HasIotaWeightsGE`), automatic
   preservation of weight filtrations under any Frobenius-intertwining linear map, Deligne's
   uniqueness theorem (`eq_of_isIotaWeightFiltration`), and a concrete mixed weight `{0, 2}`
   witness on `ℂ × ℂ`.
2. **Pure Frobenius stalk trace/determinant bounds and Kloosterman sheaf bridge**:
   bounding `‖ι (LinearMap.trace E V F)‖ ≤ finrank E V * q^(d * w / 2)` for `HasIotaWeightsLE` and
   `‖ι (LinearMap.det F)‖ = q^(finrank E V * d * w / 2)` for `IsIotaPunctuallyPure` over
   algebraically closed fields, rank-`2` weight-`1` Kloosterman stalk trace bound `2 * √q`, and
   exact second-moment comparison with `AddChar.kloostermanSum`.
3. **Katz–Messing `ℓ`-independence of characteristic polynomials and Betti numbers**:
   deducing as `@[megatheorem_corollary]` theorems from Dwork zeta rationality
   (`dwork_hasseWeilZeta_rational`) and the existing allowlisted pillars
   (`grothendieck_lefschetz_trace_formula` and `deligne_weil_purity_smooth_proper`) that
   `(geometricFrobeniusEnd a ℓ i.1).charpoly.reverse` equals `(P i).map (Int.castRingHom _)` for an
   `ℓ`-independent integral polynomial tuple `P`, identifying
   `finrank H^i(X_{k̄}, Q̄_ℓ) = (P i).natDegree`, and proving `ℓ`-independence of all `ℓ`-adic Betti
   numbers across all primes `ℓ₁, ℓ₂` invertible in `k`.
4. **Witt–Nygaard filtrations, Fontaine–Messing/BMS syntomic cohomology, and crystalline/rigid
   comparisons**:
   the Nygaard filtration `WittVector.nygaardSubmodule` on `WittVector.frobenius`-semilinear
   `𝕎 R`-modules, unit-crystal identification `nygaardSubmodule = Ideal.span {p^i}` over perfect
   rings, the syntomic fixed subgroup `WittVector.syntomicFixedAddSubgroup` and divided-Frobenius
   operator `WittVector.syntomicDiff`, exact Artin–Schreier–Witt fixed locus (`r = 0`) vs vanishing
   (`1 ≤ r`) on `𝕎 (ZMod p)`, and the `p`-adic Monsky–Washnitzer to divided-power crystalline
   degree-`0` comparison equivalence `TauCeti.Dagger.monskyWashnitzerDPDeRhamZeroEquiv`.

## Main declarations

* `Module.End.weightSubquotient`, `Module.End.weightGradedEnd`,
  `Module.End.IsIotaWeightFiltration`, `Module.End.pureStepFiltration`,
  `Module.End.hasIotaWeightsLE_restrict_of_isIotaWeightFiltration`,
  `Module.End.hasIotaWeightsGE_quotient_of_isIotaWeightFiltration`,
  `Module.End.map_le_of_isIotaWeightFiltration`, `Module.End.eq_of_isIotaWeightFiltration`
* `Module.End.norm_trace_le_finrank_mul_of_hasIotaWeightsLE`,
  `Module.End.norm_det_eq_of_isIotaPunctuallyPure`,
  `Module.End.norm_trace_le_two_mul_sqrt_of_rank_two_weight_one`,
  `AddChar.sum_unit_norm_kloostermanSum_sq_le_weil_bound`
* `AlgebraicGeometry.katz_messing_charpoly_reverse_eq_weil_poly`,
  `AlgebraicGeometry.katz_messing_betti_ell_independent`
* `WittVector.nygaardSubmodule`, `WittVector.nygaardSubmodule_unitCrystal_eq_span_pow`,
  `WittVector.syntomicFixedAddSubgroup`, `WittVector.syntomicDiff`,
  `WittVector.syntomicFixedAddSubgroup_zmod_zero`,
  `WittVector.syntomicFixedAddSubgroup_zmod_eq_bot_of_pos`,
  `TauCeti.Dagger.padicPrimeUniformizer`,
  `TauCeti.Dagger.monskyWashnitzerDPDeRhamZeroEquiv`
-/

public section

universe u v

open scoped Polynomial PowerSeries

/-! ### 1. Deligne Weil II Mixed Weight Filtrations, Strictness, and Uniqueness -/

namespace Module.End

section WeightFiltration

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

/-- The `m`-th graded subquotient `gr_m^W(V) := W_m / W_{m - 1}` of an increasing `E`-submodule
filtration `W : ℤ →o Submodule E V`. -/
abbrev weightSubquotient (W : ℤ →o Submodule E V) (m : ℤ) : Type _ :=
  ↥(W m) ⧸ (W (m - 1)).comap (W m).subtype

/-- Endomorphism induced by `F : V →ₗ[E] V` on `gr_m^W(V)` for an `F`-invariant filtration `W`. -/
noncomputable def weightGradedEnd (F : V →ₗ[E] V) (W : ℤ →o Submodule E V)
    (hW : ∀ (m : ℤ) (x : V), x ∈ W m → F x ∈ W m) (m : ℤ) :
    weightSubquotient W m →ₗ[E] weightSubquotient W m :=
  Submodule.mapQ ((W (m - 1)).comap (W m).subtype) ((W (m - 1)).comap (W m).subtype)
    (F.restrict (hW m)) fun x hx ↦ hW (m - 1) x.1 hx

/-- Evaluation of `weightGradedEnd` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp, grind =]
theorem weightGradedEnd_mkQ (F : V →ₗ[E] V) (W : ℤ →o Submodule E V)
    (hW : ∀ (m : ℤ) (x : V), x ∈ W m → F x ∈ W m) (m : ℤ) (x : ↥(W m)) :
    weightGradedEnd F W hW m (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (F.restrict (hW m) x) :=
  Submodule.mapQ_apply _ _ _ x

/-- Quotient endomorphism induced by `F` on `V ⧸ W m` for an `F`-invariant filtration `W`. -/
noncomputable def weightQuotientEnd (F : V →ₗ[E] V) (W : ℤ →o Submodule E V)
    (hW : ∀ (m : ℤ) (x : V), x ∈ W m → F x ∈ W m) (m : ℤ) :
    (V ⧸ W m) →ₗ[E] (V ⧸ W m) :=
  Submodule.mapQ (W m) (W m) F fun x hx ↦ hW m x hx

/-- Deligne `ι`-weight filtration predicate (`Weil II`, Théorème 3.4.1): `W : ℤ →o Submodule E V`
is separated (`∃ a, W a = ⊥`), exhaustive (`∃ b, W b = ⊤`), `F`-invariant, and has `ι`-punctually
pure `m`-th graded endomorphisms `weightGradedEnd F W hW m` of weight `m` for every `m : ℤ`. -/
def IsIotaWeightFiltration (ι : E →+* ℂ) (q d : ℕ) (F : V →ₗ[E] V)
    (W : ℤ →o Submodule E V) : Prop :=
  (∃ a : ℤ, W a = ⊥) ∧ (∃ b : ℤ, W b = ⊤) ∧
    ∃ hW : ∀ (m : ℤ) (x : V), x ∈ W m → F x ∈ W m,
      ∀ m : ℤ, IsIotaPunctuallyPure ι q d m (weightGradedEnd F W hW m)

/-- Definitional unfolding of `IsIotaWeightFiltration`. -/
theorem isIotaWeightFiltration_def (ι : E →+* ℂ) (q d : ℕ) (F : V →ₗ[E] V)
    (W : ℤ →o Submodule E V) :
    IsIotaWeightFiltration ι q d F W =
      ((∃ a : ℤ, W a = ⊥) ∧ (∃ b : ℤ, W b = ⊤) ∧
        ∃ hW : ∀ (m : ℤ) (x : V), x ∈ W m → F x ∈ W m,
          ∀ m : ℤ, IsIotaPunctuallyPure ι q d m (weightGradedEnd F W hW m)) := by
  rfl

/-- Equivalence characterization of `IsIotaWeightFiltration`. -/
@[simp, grind =]
theorem isIotaWeightFiltration_iff (ι : E →+* ℂ) (q d : ℕ) (F : V →ₗ[E] V)
    (W : ℤ →o Submodule E V) :
    IsIotaWeightFiltration ι q d F W ↔
      (∃ a : ℤ, W a = ⊥) ∧ (∃ b : ℤ, W b = ⊤) ∧
        ∃ hW : ∀ (m : ℤ) (x : V), x ∈ W m → F x ∈ W m,
          ∀ m : ℤ, IsIotaPunctuallyPure ι q d m (weightGradedEnd F W hW m) := by
  rfl

variable (E V) in
/-- Canonical single-step filtration concentrated at weight `w : ℤ`: `⊥` for `m < w` and `⊤` for
`w ≤ m`. -/
def pureStepFiltration (w : ℤ) : ℤ →o Submodule E V where
  toFun m := if w ≤ m then ⊤ else ⊥
  monotone' m₁ m₂ hle := by
    dsimp only
    split_ifs with h₁ h₂
    · exact le_rfl
    · lia
    · exact bot_le
    · exact le_rfl

/-- Application of `pureStepFiltration E V w` at level `m : ℤ`. -/
@[simp, grind =]
theorem pureStepFiltration_apply (w m : ℤ) :
    pureStepFiltration E V w m = if w ≤ m then ⊤ else ⊥ := by
  rfl

private lemma isIotaPunctuallyPure_of_subsingleton {U : Type*} [AddCommGroup U] [Module E U]
    [Subsingleton U] (ι : E →+* ℂ) (q d : ℕ) (w : ℤ) (G : U →ₗ[E] U) :
    IsIotaPunctuallyPure ι q d w G := by
  rw [isIotaPunctuallyPure_iff]
  intro α hα
  rw [hasEigenvalue_iff, Submodule.ne_bot_iff] at hα
  obtain ⟨v, _, hv⟩ := hα
  exact False.elim (hv (Subsingleton.elim v 0))

/-- Every `ι`-punctually pure endomorphism `F` of weight `w` carries `pureStepFiltration E V w`
as a valid `IsIotaWeightFiltration`. -/
theorem isIotaWeightFiltration_pureStepFiltration {ι : E →+* ℂ} {q d : ℕ} {w : ℤ} {F : V →ₗ[E] V}
    (hF : IsIotaPunctuallyPure ι q d w F) :
    IsIotaWeightFiltration ι q d F (pureStepFiltration E V w) := by
  have hinv : ∀ (m : ℤ) (x : V), x ∈ pureStepFiltration E V w m →
      F x ∈ pureStepFiltration E V w m := by
    intro m x hx
    simp only [pureStepFiltration_apply] at hx ⊢
    split_ifs at hx ⊢ with hwm
    · trivial
    · rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
  refine ⟨⟨w - 1, by simp [show ¬ w ≤ w - 1 by lia]⟩, ⟨w, by simp⟩, hinv, fun m ↦ ?_⟩
  by_cases hm : m = w
  · subst hm
    have hm1_bot : pureStepFiltration E V m (m - 1) = ⊥ := by
      simp [pureStepFiltration_apply, show ¬ m ≤ m - 1 by lia]
    have hbot : (pureStepFiltration E V m (m - 1)).comap
        (pureStepFiltration E V m m).subtype = ⊥ := by
      rw [hm1_bot]; exact Submodule.ker_subtype _
    let eTop : ↥(pureStepFiltration E V m m) ≃ₗ[E] V :=
      (LinearEquiv.ofEq _ _ (by simp : pureStepFiltration E V m m = ⊤)).trans Submodule.topEquiv
    let eQ : weightSubquotient (pureStepFiltration E V m) m ≃ₗ[E] V :=
      (Submodule.quotEquivOfEq _ _ hbot).trans ((Submodule.quotEquivOfEqBot _ rfl).trans eTop)
    refine (isIotaPunctuallyPure_iff_of_linearEquiv eQ ι q d m ?_).mpr hF
    apply LinearMap.ext; rintro ⟨⟨x, hx⟩⟩
    rfl
  · have hsub : Subsingleton (weightSubquotient (pureStepFiltration E V w) m) := by
      by_cases hwm : w ≤ m
      · have hwm1 : w ≤ m - 1 := by lia
        have hm1_top : pureStepFiltration E V w (m - 1) = ⊤ := by
          simp [pureStepFiltration_apply, hwm1]
        have htop : (pureStepFiltration E V w (m - 1)).comap
            (pureStepFiltration E V w m).subtype = ⊤ := by
          rw [hm1_top, Submodule.comap_top]
        exact Submodule.Quotient.subsingleton_iff.mpr htop
      · have hbot_m : pureStepFiltration E V w m = ⊥ := by simp [pureStepFiltration_apply, hwm]
        have : Subsingleton ↥(pureStepFiltration E V w m) := by rw [hbot_m]; infer_instance
        infer_instance
    exact isIotaPunctuallyPure_of_subsingleton ι q d m _

private lemma hasIotaWeightsLE_restrict_congr {ι : E →+* ℂ} {q d : ℕ} {w₁ w₂ : ℤ}
    (hw : w₁ = w₂) {F : V →ₗ[E] V} {W : ℤ →o Submodule E V}
    (hW : ∀ (m : ℤ) (x : V), x ∈ W m → F x ∈ W m) {m₁ m₂ : ℤ} (hm : m₁ = m₂) :
    HasIotaWeightsLE ι q d w₁ (F.restrict (hW m₁)) ↔
      HasIotaWeightsLE ι q d w₂ (F.restrict (hW m₂)) := by
  subst hw; subst hm; rfl

private lemma hasIotaWeightsGE_quotient_congr {ι : E →+* ℂ} {q d : ℕ} {w₁ w₂ : ℤ}
    (hw : w₁ = w₂) {F : V →ₗ[E] V} {W : ℤ →o Submodule E V}
    (hW : ∀ (m : ℤ) (x : V), x ∈ W m → F x ∈ W m) {m₁ m₂ : ℤ} (hm : m₁ = m₂) :
    HasIotaWeightsGE ι q d w₁ (weightQuotientEnd F W hW m₁) ↔
      HasIotaWeightsGE ι q d w₂ (weightQuotientEnd F W hW m₂) := by
  subst hw; subst hm; rfl

/-- Every filtration step `W m` of an `IsIotaWeightFiltration` on a finite-dimensional `E`-space
has `HasIotaWeightsLE ι q d m` when `1 ≤ q`. -/
theorem hasIotaWeightsLE_restrict_of_isIotaWeightFiltration [FiniteDimensional E V]
    {ι : E →+* ℂ} {q d : ℕ} (hq : 1 ≤ q)
    {F : V →ₗ[E] V} {W : ℤ →o Submodule E V} (hWF : IsIotaWeightFiltration ι q d F W)
    (hW : ∀ (m : ℤ) (x : V), x ∈ W m → F x ∈ W m) (m : ℤ) :
    HasIotaWeightsLE ι q d m (F.restrict (hW m)) := by
  obtain ⟨⟨a, ha⟩, _, hW₀, hpure⟩ := hWF
  have hstep : ∀ k : ℕ, HasIotaWeightsLE ι q d (a + (k : ℤ)) (F.restrict (hW (a + (k : ℤ)))) := by
    intro k
    induction k with
    | zero =>
      have : Subsingleton ↥(W a) := by rw [ha]; infer_instance
      refine (hasIotaWeightsLE_restrict_congr ?_ hW ?_).mpr
        (isIotaPunctuallyPure_of_subsingleton ι q d a
          (F.restrict (hW a))).hasIotaWeightsLE <;> lia
    | succ k ih =>
      let m' : ℤ := a + ((k + 1 : ℕ) : ℤ)
      have hm1 : m' - 1 = a + (k : ℤ) := by lia
      let inc : ↥(W (m' - 1)) →ₗ[E] ↥(W m') := Submodule.inclusion (W.monotone (by lia))
      let prj : ↥(W m') →ₗ[E] weightSubquotient W m' := ((W (m' - 1)).comap (W m').subtype).mkQ
      have hinj : Function.Injective inc := Submodule.inclusion_injective _
      have hsurj : Function.Surjective prj := Submodule.mkQ_surjective _
      have hexact : LinearMap.range inc = LinearMap.ker prj := by
        ext ⟨x, hx⟩
        simp only [inc, prj, LinearMap.mem_range, Submodule.mkQ_apply, LinearMap.mem_ker,
          Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
        exact ⟨fun ⟨⟨y, hy⟩, h⟩ ↦ by cases h; exact hy, fun hx1 ↦ ⟨⟨x, hx1⟩, rfl⟩⟩
      have hLE_sub : HasIotaWeightsLE ι q d m' (F.restrict (hW (m' - 1))) :=
        ((hasIotaWeightsLE_restrict_congr hm1.symm hW hm1.symm).mp ih).mono hq (by lia)
      have hLE_quot : HasIotaWeightsLE ι q d m' (weightGradedEnd F W hW m') := by
        have hgeq : weightGradedEnd F W hW m' = weightGradedEnd F W hW₀ m' := rfl
        rw [hgeq]; exact (hpure m').hasIotaWeightsLE
      have hiF : inc.comp (F.restrict (hW (m' - 1))) = (F.restrict (hW m')).comp inc :=
        LinearMap.ext fun _ ↦ Subtype.ext rfl
      have hpF : prj.comp (F.restrict (hW m')) = (weightGradedEnd F W hW m').comp prj :=
        LinearMap.ext fun _ ↦ rfl
      exact (hasIotaWeightsLE_shortExact_iff hinj hsurj hexact hiF hpF ι q d m').mpr
        ⟨hLE_sub, hLE_quot⟩
  by_cases ham : a ≤ m
  · have hm_eq : a + ((m - a).toNat : ℤ) = m := by lia
    exact (hasIotaWeightsLE_restrict_congr hm_eq hW hm_eq).mp (hstep (m - a).toNat)
  · have hbot : W m = ⊥ := le_bot_iff.mp (ha ▸ W.monotone (by lia : m ≤ a))
    have : Subsingleton ↥(W m) := by rw [hbot]; infer_instance
    exact (isIotaPunctuallyPure_of_subsingleton ι q d m _).hasIotaWeightsLE

/-- Every quotient `V ⧸ W m` of an `IsIotaWeightFiltration` on a finite-dimensional `E`-space has
`HasIotaWeightsGE ι q d (m + 1)` when `1 ≤ q`. -/
theorem hasIotaWeightsGE_quotient_of_isIotaWeightFiltration [FiniteDimensional E V]
    {ι : E →+* ℂ} {q d : ℕ} (hq : 1 ≤ q)
    {F : V →ₗ[E] V} {W : ℤ →o Submodule E V} (hWF : IsIotaWeightFiltration ι q d F W)
    (hW : ∀ (m : ℤ) (x : V), x ∈ W m → F x ∈ W m) (m : ℤ) :
    HasIotaWeightsGE ι q d (m + 1) (weightQuotientEnd F W hW m) := by
  obtain ⟨_, ⟨b, hb⟩, hW₀, hpure⟩ := hWF
  have hstep : ∀ k : ℕ,
      HasIotaWeightsGE ι q d (b - (k : ℤ) + 1) (weightQuotientEnd F W hW (b - (k : ℤ))) := by
    intro k
    induction k with
    | zero =>
      have : Subsingleton (V ⧸ W b) := Submodule.Quotient.subsingleton_iff.mpr hb
      refine (hasIotaWeightsGE_quotient_congr ?_ hW ?_).mpr
        (isIotaPunctuallyPure_of_subsingleton ι q d (b + 1)
          (weightQuotientEnd F W hW b)).hasIotaWeightsGE <;> lia
    | succ k ih =>
      let m' : ℤ := b - ((k + 1 : ℕ) : ℤ)
      have hm1 : m' + 1 = b - (k : ℤ) := by lia
      have hm_sub : (m' + 1) - 1 = m' := by lia
      let K_sub : Submodule E ↥(W (m' + 1)) := (W (m' + 1 - 1)).comap (W (m' + 1)).subtype
      let inc : weightSubquotient W (m' + 1) →ₗ[E] (V ⧸ W m') :=
        Submodule.mapQ K_sub (W m') (W (m' + 1)).subtype fun x hx ↦ by
          simpa [K_sub, hm_sub] using hx
      let prj : (V ⧸ W m') →ₗ[E] (V ⧸ W (m' + 1)) :=
        Submodule.factor (W.monotone (by lia : m' ≤ m' + 1))
      have hinj : Function.Injective inc := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        rintro z hz
        obtain ⟨⟨x, hx1⟩, rfl⟩ := Submodule.mkQ_surjective K_sub z
        change (W m').mkQ x = 0 at hz
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz ⊢
        simpa [K_sub, hm_sub] using hz
      have hsurj : Function.Surjective prj := Submodule.factor_surjective _
      have hexact : LinearMap.range inc = LinearMap.ker prj := by
        ext z
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (W m') z
        simp only [inc, prj, Submodule.factor, LinearMap.mem_range, LinearMap.mem_ker,
          Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.id_apply,
          Submodule.Quotient.mk_eq_zero]
        refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hx1 ↦ ⟨K_sub.mkQ ⟨x, hx1⟩, rfl⟩⟩
        obtain ⟨⟨y, hy1⟩, rfl⟩ := Submodule.mkQ_surjective K_sub u
        change Submodule.Quotient.mk y = Submodule.Quotient.mk x at hu
        rw [Submodule.Quotient.eq] at hu
        have hxy : x - y ∈ W m' := by simpa [neg_sub] using (W m').neg_mem hu
        have hyx : x - y ∈ W (m' + 1) := W.monotone (by lia : m' ≤ m' + 1) hxy
        simpa using (W (m' + 1)).add_mem hyx hy1
      have hGE_sub : HasIotaWeightsGE ι q d (m' + 1) (weightGradedEnd F W hW (m' + 1)) := by
        have hgeq : weightGradedEnd F W hW (m' + 1) = weightGradedEnd F W hW₀ (m' + 1) := rfl
        rw [hgeq]; exact (hpure (m' + 1)).hasIotaWeightsGE
      have hGE_quot : HasIotaWeightsGE ι q d (m' + 1) (weightQuotientEnd F W hW (m' + 1)) :=
        ((hasIotaWeightsGE_quotient_congr (w₂ := m' + 2) (by lia) hW hm1.symm).mp ih).anti
          hq (by lia)
      have hiF : inc.comp (weightGradedEnd F W hW (m' + 1)) =
          (weightQuotientEnd F W hW m').comp inc := by
        apply LinearMap.ext; intro u
        obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective K_sub u; rfl
      have hpF : prj.comp (weightQuotientEnd F W hW m') =
          (weightQuotientEnd F W hW (m' + 1)).comp prj := by
        apply LinearMap.ext; intro u
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (W m') u; rfl
      exact (hasIotaWeightsGE_shortExact_iff hinj hsurj hexact hiF hpF ι q d (m' + 1)).mpr
        ⟨hGE_sub, hGE_quot⟩
  by_cases hmb : m ≤ b
  · have hm_eq : b - ((b - m).toNat : ℤ) = m := by lia
    exact (hasIotaWeightsGE_quotient_congr (w₂ := m + 1) (by lia) hW hm_eq).mp
      (hstep (b - m).toNat)
  · have htop : W m = ⊤ := top_le_iff.mp (hb ▸ W.monotone (by lia : b ≤ m))
    have : Subsingleton (V ⧸ W m) := Submodule.Quotient.subsingleton_iff.mpr htop
    exact (isIotaPunctuallyPure_of_subsingleton ι q d (m + 1) _).hasIotaWeightsGE

private lemma eq_zero_of_hasIotaWeightsLE_of_hasIotaWeightsGE_of_lt_aux
    [IsAlgClosed E] {A : Type u} {B : Type v} [AddCommGroup A] [Module E A]
    [FiniteDimensional E A] [AddCommGroup B] [Module E B] {ι : E →+* ℂ} {q d : ℕ}
    (hq : 1 < q) (hd : 1 ≤ d) {w₁ w₂ : ℤ} (hw : w₁ < w₂)
    {FA : A →ₗ[E] A} {FB : B →ₗ[E] B}
    (hA : HasIotaWeightsLE ι q d w₁ FA) (hB : HasIotaWeightsGE ι q d w₂ FB)
    {ψ : A →ₗ[E] B} (hψ : ψ.comp FA = FB.comp ψ) : ψ = 0 := by
  suffices h : ∀ (n : ℕ) (U : Type u) [AddCommGroup U] [Module E U] [FiniteDimensional E U],
      Module.finrank E U = n → ∀ (FU : U →ₗ[E] U), HasIotaWeightsLE ι q d w₁ FU →
      ∀ (φ : U →ₗ[E] B), φ.comp FU = FB.comp φ → φ = 0 from
    h (Module.finrank E A) A rfl FA hA ψ hψ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U _ _ _ hdim FU hFU φ hφ
    by_cases hn0 : n = 0
    · subst hn0
      have : Subsingleton U := Module.finrank_zero_iff.mp hdim
      ext u; rw [Subsingleton.elim u 0, map_zero, LinearMap.zero_apply]
    · have hpos : 0 < Module.finrank E U := by omega
      have : Nontrivial U := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨α, hα⟩ := exists_eigenvalue FU
      have hα_le := hFU α hα
      rw [hasEigenvalue_iff, Submodule.ne_bot_iff] at hα
      obtain ⟨v, hv_eig, hv_ne⟩ := hα
      rw [mem_eigenspace_iff] at hv_eig
      have hφv : φ v = 0 := by
        by_contra hne
        have hFB_eig : HasEigenvalue FB α := by
          rw [hasEigenvalue_iff, Submodule.ne_bot_iff]
          refine ⟨φ v, mem_eigenspace_iff.mpr ?_, hne⟩
          have hc := LinearMap.congr_fun hφ v
          simp only [LinearMap.comp_apply, hv_eig, map_smul] at hc
          exact hc.symm
        have hα_ge := hB α hFB_eig
        have hlt : (q : ℝ) ^ ((d : ℝ) * (w₁ : ℝ) / 2) < (q : ℝ) ^ ((d : ℝ) * (w₂ : ℝ) / 2) := by
          refine Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hq) ?_
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
          have hw_lt : (w₁ : ℝ) < (w₂ : ℝ) := by exact_mod_cast hw
          linarith [mul_lt_mul_of_pos_left hw_lt hd_pos]
        linarith
      let L : Submodule E U := Submodule.span E {v}
      have hL_inv : ∀ x ∈ L, FU x ∈ L := by
        intro x hx
        rw [Submodule.mem_span_singleton] at hx ⊢
        obtain ⟨c, rfl⟩ := hx
        exact ⟨c * α, by rw [map_smul, hv_eig, smul_smul]⟩
      have hL_ker : L ≤ LinearMap.ker φ := by
        rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]; exact hφv
      let FU_quot : (U ⧸ L) →ₗ[E] (U ⧸ L) := Submodule.mapQ L L FU fun x hx ↦ hL_inv x hx
      have hFU_quot : HasIotaWeightsLE ι q d w₁ FU_quot := by
        have hinj : Function.Injective L.subtype := Submodule.subtype_injective L
        have hsurj : Function.Surjective L.mkQ := Submodule.mkQ_surjective L
        have hexact : LinearMap.range L.subtype = LinearMap.ker L.mkQ := by simp
        have hiF : L.subtype.comp (FU.restrict hL_inv) = FU.comp L.subtype :=
          LinearMap.ext fun _ ↦ rfl
        have hpF : L.mkQ.comp FU = FU_quot.comp L.mkQ := LinearMap.ext fun _ ↦ rfl
        exact ((hasIotaWeightsLE_shortExact_iff hinj hsurj hexact hiF hpF ι q d w₁).mp hFU).2
      let φ_quot : (U ⧸ L) →ₗ[E] B := Submodule.liftQ L φ hL_ker
      have hφ_quot : φ_quot.comp FU_quot = FB.comp φ_quot := by
        apply LinearMap.ext; intro z
        obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective L z
        exact LinearMap.congr_fun hφ u
      have hL_pos : 0 < Module.finrank E L :=
        Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, Submodule.mem_span_singleton_self v⟩,
          fun h0 ↦ hv_ne (congrArg Subtype.val h0)⟩
      have hdim_sum := Submodule.finrank_quotient_add_finrank L
      have hlt_dim : Module.finrank E (U ⧸ L) < n := by omega
      have hzero :=
        ih (Module.finrank E (U ⧸ L)) hlt_dim (U ⧸ L) rfl FU_quot hFU_quot φ_quot hφ_quot
      ext u
      change φ_quot (L.mkQ u) = 0
      rw [hzero, LinearMap.zero_apply]

/-- **Deligne's Morphism Compatibility of Weight Filtrations**: over an algebraically closed field
`E`, any Frobenius-intertwining linear map `φ : V₁ →ₗ[E] V₂` between finite-dimensional spaces
automatically satisfies `(W₁ m).map φ ≤ W₂ m` for all `m : ℤ` (`1 < q`, `1 ≤ d`). -/
theorem map_le_of_isIotaWeightFiltration
    [IsAlgClosed E] {V₁ V₂ : Type*} [AddCommGroup V₁] [Module E V₁] [FiniteDimensional E V₁]
    [AddCommGroup V₂] [Module E V₂] [FiniteDimensional E V₂]
    {ι : E →+* ℂ} {q d : ℕ} (hq : 1 < q) (hd : 1 ≤ d)
    {F₁ : V₁ →ₗ[E] V₁} {F₂ : V₂ →ₗ[E] V₂}
    {W₁ : ℤ →o Submodule E V₁} {W₂ : ℤ →o Submodule E V₂}
    (hW₁ : IsIotaWeightFiltration ι q d F₁ W₁) (hW₂ : IsIotaWeightFiltration ι q d F₂ W₂)
    {φ : V₁ →ₗ[E] V₂} (hφ : φ.comp F₁ = F₂.comp φ) (m : ℤ) :
    (W₁ m).map φ ≤ W₂ m := by
  have ⟨_, _, hinv₁, _⟩ := hW₁
  have ⟨_, _, hinv₂, _⟩ := hW₂
  have hLE := hasIotaWeightsLE_restrict_of_isIotaWeightFiltration hq.le hW₁ hinv₁ m
  have hGE := hasIotaWeightsGE_quotient_of_isIotaWeightFiltration hq.le hW₂ hinv₂ m
  let ψ : ↥(W₁ m) →ₗ[E] (V₂ ⧸ W₂ m) := ((W₂ m).mkQ.comp φ).comp (W₁ m).subtype
  have hψ : ψ.comp (F₁.restrict (hinv₁ m)) = (weightQuotientEnd F₂ W₂ hinv₂ m).comp ψ := by
    ext ⟨x, hx⟩
    have hc := LinearMap.congr_fun hφ x
    simp only [ψ, LinearMap.comp_apply, Submodule.coe_subtype] at hc ⊢
    change (W₂ m).mkQ (φ (F₁ x)) = (W₂ m).mkQ (F₂ (φ x))
    rw [hc]
  have hzero :=
    eq_zero_of_hasIotaWeightsLE_of_hasIotaWeightsGE_of_lt_aux hq hd (by lia : m < m + 1)
      hLE hGE hψ
  rintro _ ⟨x, hx, rfl⟩
  have hx0 : (W₂ m).mkQ (φ x) = 0 := LinearMap.congr_fun hzero ⟨x, hx⟩
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx0

/-- **Deligne's Uniqueness of the Weight Filtration** (`Weil II`, Théorème 3.4.1): on a
finite-dimensional vector space `V` over an algebraically closed field `E` (`1 < q`, `1 ≤ d`), at
most one `IsIotaWeightFiltration` exists for a given operator `F : V →ₗ[E] V`. -/
theorem eq_of_isIotaWeightFiltration
    [IsAlgClosed E] [FiniteDimensional E V] {ι : E →+* ℂ} {q d : ℕ} (hq : 1 < q) (hd : 1 ≤ d)
    {F : V →ₗ[E] V} {W₁ W₂ : ℤ →o Submodule E V}
    (hW₁ : IsIotaWeightFiltration ι q d F W₁) (hW₂ : IsIotaWeightFiltration ι q d F W₂) :
    W₁ = W₂ := by
  ext m x
  have h12 := map_le_of_isIotaWeightFiltration hq hd hW₁ hW₂ (φ := LinearMap.id) rfl m
  have h21 := map_le_of_isIotaWeightFiltration hq hd hW₂ hW₁ (φ := LinearMap.id) rfl m
  rw [Submodule.map_id] at h12 h21
  exact ⟨fun hx ↦ h12 hx, fun hx ↦ h21 hx⟩

/-- Concrete mixed-weight `{0, 2}` operator `(z₁, z₂) ↦ (z₁, 2 z₂)` on `ℂ × ℂ` (`q = 2`, `d = 1`):
strictly mixed (not `IsIotaPunctuallyPure` of any integer weight `w`), with bounded weights in
`[0, 2]`. -/
theorem mixed_two_weight_complex_prod_witness :
    let F : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
      LinearMap.prodMap (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ((2 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
    HasIotaWeightsGE (RingHom.id ℂ) 2 1 0 F ∧
      HasIotaWeightsLE (RingHom.id ℂ) 2 1 2 F ∧
      ∀ w : ℤ, ¬ IsIotaPunctuallyPure (RingHom.id ℂ) 2 1 w F := by
  let F : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
    LinearMap.prodMap (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ((2 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
  have heig1 : HasEigenvalue F 1 := by
    rw [hasEigenvalue_iff, Submodule.ne_bot_iff]
    exact ⟨(1, 0), mem_eigenspace_iff.mpr (by ext <;> simp [F]), by simp⟩
  have heig2 : HasEigenvalue F 2 := by
    rw [hasEigenvalue_iff, Submodule.ne_bot_iff]
    exact ⟨(0, 1), mem_eigenspace_iff.mpr (by ext <;> simp [F]), by simp⟩
  have heig_iff : ∀ α : ℂ, HasEigenvalue F α → α = 1 ∨ α = 2 := by
    intro α hα
    rw [hasEigenvalue_iff, Submodule.ne_bot_iff] at hα
    obtain ⟨⟨z₁, z₂⟩, hz, hne⟩ := hα
    rw [mem_eigenspace_iff] at hz
    have h1 : z₁ = α * z₁ := congrArg Prod.fst hz
    have h2 : 2 * z₂ = α * z₂ := congrArg Prod.snd hz
    by_cases hz1 : z₁ = 0
    · have hz2 : z₂ ≠ 0 := fun h0 ↦ hne (Prod.ext hz1 h0)
      exact Or.inr (mul_right_cancel₀ hz2 h2.symm)
    · exact Or.inl (mul_right_cancel₀ hz1 (by linear_combination -h1))
  refine ⟨?_, ?_, fun w hw ↦ ?_⟩
  · rw [hasIotaWeightsGE_iff]
    intro α hα
    rcases heig_iff α hα with rfl | rfl <;> norm_num
  · rw [hasIotaWeightsLE_iff]
    intro α hα
    rcases heig_iff α hα with rfl | rfl <;> norm_num
  · rw [isIotaPunctuallyPure_iff] at hw
    have h1 := hw 1 heig1
    have h2 := hw 2 heig2
    simp only [RingHom.id_apply, norm_one, Nat.cast_ofNat, Complex.norm_ofNat] at h1 h2
    linarith

end WeightFiltration

/-! ### 2. Pure Frobenius Stalk Trace/Determinant Bounds and Kloosterman Sheaf Bridge -/

section PureTraceAndKloosterman

variable {E V : Type*} [Field E] [IsAlgClosed E] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V]

private lemma norm_multiset_map_sum_le {α : Type*} (s : Multiset α) (f : α → ℂ) {C : ℝ}
    (hf : ∀ a ∈ s, ‖f a‖ ≤ C) :
    ‖(s.map f).sum‖ ≤ (s.card : ℝ) * C := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one]
    have ha : ‖f a‖ ≤ C := hf a (Multiset.mem_cons_self a t)
    have ht : ‖(t.map f).sum‖ ≤ (t.card : ℝ) * C :=
      ih fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb)
    calc
      ‖f a + (t.map f).sum‖ ≤ ‖f a‖ + ‖(t.map f).sum‖ := norm_add_le _ _
      _ ≤ C + (t.card : ℝ) * C := add_le_add ha ht
      _ = ((t.card : ℝ) + 1) * C := by ring

private lemma norm_multiset_map_prod_eq {α : Type*} (s : Multiset α) (f : α → ℂ) {C : ℝ}
    (hf : ∀ a ∈ s, ‖f a‖ = C) :
    ‖(s.map f).prod‖ = C ^ s.card := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
    rw [hf a (Multiset.mem_cons_self a t),
      ih fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb)]

/-- **Deligne Trace Bound for `HasIotaWeightsLE` Operators**: over an algebraically closed field
`E`, any `F : V →ₗ[E] V` with `HasIotaWeightsLE ι q d w F` satisfies
`‖ι (LinearMap.trace E V F)‖ ≤ finrank E V * q ^ (d * w / 2)`. -/
theorem norm_trace_le_finrank_mul_of_hasIotaWeightsLE
    (ι : E →+* ℂ) (q d : ℕ) (w : ℤ) {F : V →ₗ[E] V} (hF : HasIotaWeightsLE ι q d w F) :
    ‖ι (LinearMap.trace E V F)‖ ≤
      (Module.finrank E V : ℝ) * (q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2) := by
  have htr : LinearMap.trace E V F = F.charpoly.roots.sum :=
    trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits F.charpoly)
  have hcard : F.charpoly.roots.card = Module.finrank E V := by
    rw [← (IsAlgClosed.splits F.charpoly).natDegree_eq_card_roots, LinearMap.charpoly_natDegree]
  rw [htr, map_multiset_sum, ← hcard]
  refine norm_multiset_map_sum_le F.charpoly.roots ι fun α hα ↦ ?_
  have hroot : F.charpoly.IsRoot α := (Polynomial.mem_roots F.charpoly_monic.ne_zero).mp hα
  exact hF α ((hasEigenvalue_iff_isRoot_charpoly F α).mpr hroot)

/-- **Deligne Trace Bound for `IsIotaPunctuallyPure` Operators**. -/
theorem norm_trace_le_finrank_mul_of_isIotaPunctuallyPure
    (ι : E →+* ℂ) (q d : ℕ) (w : ℤ) {F : V →ₗ[E] V} (hF : IsIotaPunctuallyPure ι q d w F) :
    ‖ι (LinearMap.trace E V F)‖ ≤
      (Module.finrank E V : ℝ) * (q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2) :=
  norm_trace_le_finrank_mul_of_hasIotaWeightsLE ι q d w hF.hasIotaWeightsLE

/-- **Determinant Purity for `IsIotaPunctuallyPure` Operators**: when `0 < q`,
`‖ι (LinearMap.det F)‖ = q ^ (finrank E V * d * w / 2)`. -/
theorem norm_det_eq_of_isIotaPunctuallyPure
    (ι : E →+* ℂ) {q : ℕ} (hq : 0 < q) (d : ℕ) (w : ℤ) {F : V →ₗ[E] V}
    (hF : IsIotaPunctuallyPure ι q d w F) :
    ‖ι (LinearMap.det F)‖ =
      (q : ℝ) ^ ((Module.finrank E V : ℝ) * (d : ℝ) * (w : ℝ) / 2) := by
  have hdet : LinearMap.det F = F.charpoly.roots.prod :=
    det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits F.charpoly)
  have hcard : F.charpoly.roots.card = Module.finrank E V := by
    rw [← (IsAlgClosed.splits F.charpoly).natDegree_eq_card_roots, LinearMap.charpoly_natDegree]
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.le
  rw [hdet, map_multiset_prod,
    norm_multiset_map_prod_eq F.charpoly.roots ι fun α hα ↦
      hF α ((hasEigenvalue_iff_isRoot_charpoly F α).mpr
        ((Polynomial.mem_roots F.charpoly_monic.ne_zero).mp hα)),
    hcard, ← Real.rpow_natCast, ← Real.rpow_mul hq0]
  congr 1; ring

/-- **Rank-`2` Weight-`1` Kloosterman Stalk Trace Bound**: any rank-`2` pure weight-`1` Frobenius
stalk operator `F : V →ₗ[E] V` (`d = 1`, `0 ≤ q`) satisfies
`‖ι (LinearMap.trace E V F)‖ ≤ 2 * √q`. -/
theorem norm_trace_le_two_mul_sqrt_of_rank_two_weight_one
    (ι : E →+* ℂ) (q : ℕ) {F : V →ₗ[E] V} (hrank : Module.finrank E V = 2)
    (hF : IsIotaPunctuallyPure ι q 1 1 F) :
    ‖ι (LinearMap.trace E V F)‖ ≤ 2 * Real.sqrt (q : ℝ) := by
  have h := norm_trace_le_finrank_mul_of_isIotaPunctuallyPure ι q 1 1 hF
  rw [hrank] at h
  rw [Real.sqrt_eq_rpow]
  simpa [show ((1 : ℕ) : ℝ) * ((1 : ℤ) : ℝ) / 2 = 1 / 2 by norm_num] using h

end PureTraceAndKloosterman

end Module.End

namespace AddChar

/-- Exact second-moment comparison between classical Kloosterman sums `AddChar.kloostermanSum` over
a finite field `F` and the rank-`2` Weil bound `2 * √|F|`: the average of `‖Kl(ψ; a, x)‖^2` over
`x ∈ Fˣ` (`a ≠ 0`, `ψ ≠ 1`) equals `|F|^2 - |F| - 1`, which is strictly below `(Fintype.card F - 1)
* (2 * √|F|)^2` whenever `2 ≤ Fintype.card F`. -/
theorem sum_unit_norm_kloostermanSum_sq_le_weil_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a : F} (ha : a ≠ 0) :
    ∑ x : Fˣ, ‖kloostermanSum ψ a (x : F)‖ ^ 2 ≤
      ((Fintype.card F : ℝ) - 1) * (2 * Real.sqrt (Fintype.card F : ℝ)) ^ 2 := by
  have hcard : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hc : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hcard
  rw [sum_unit_norm_kloostermanSum_sq hψ ha]
  have hsq : (2 * Real.sqrt (Fintype.card F : ℝ)) ^ 2 = 4 * (Fintype.card F : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hsq]
  nlinarith

end AddChar

/-! ### 3. Katz–Messing `ℓ`-Independence of Characteristic Polynomials and Betti Numbers -/

namespace AlgebraicGeometry

open CategoryTheory

section KatzMessing

private lemma complex_poly_eq_of_coeff_zero_one_of_roots_eq {p₁ p₂ : ℂ[X]}
    (h₁ : p₁.coeff 0 = 1) (h₂ : p₂.coeff 0 = 1) (hroots : p₁.roots = p₂.roots) : p₁ = p₂ := by
  have hc₁ : p₁.roots.card = p₁.natDegree :=
    (IsAlgClosed.splits p₁).natDegree_eq_card_roots.symm
  have hc₂ : p₂.roots.card = p₂.natDegree :=
    (IsAlgClosed.splits p₂).natDegree_eq_card_roots.symm
  have hlin₁ := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hc₁).symm
  have hlin₂ := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hc₂).symm
  rw [hroots] at hlin₁
  have hev₁ := congrArg (Polynomial.eval 0) hlin₁
  have hev₂ := congrArg (Polynomial.eval 0) hlin₂
  rw [← Polynomial.coeff_zero_eq_eval_zero, h₁, Polynomial.eval_mul, Polynomial.eval_C] at hev₁
  rw [← Polynomial.coeff_zero_eq_eval_zero, h₂, Polynomial.eval_mul, Polynomial.eval_C] at hev₂
  have hprod_ne : Polynomial.eval 0 (p₂.roots.map fun ρ ↦ Polynomial.X - Polynomial.C ρ).prod ≠ 0 :=
    fun h0 ↦ by rw [h0, mul_zero] at hev₂; exact one_ne_zero hev₂
  have hlc : p₁.leadingCoeff = p₂.leadingCoeff :=
    mul_right_cancel₀ hprod_ne (hev₁.symm.trans hev₂)
  exact hlin₁.trans (by rw [hlc, ← hlin₂])

private lemma roots_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ[X])
    (hf : ∀ i ∈ s, f i ≠ 0) : (∏ i ∈ s, f i).roots = ∑ i ∈ s, (f i).roots := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have hprod_ne : (∏ i ∈ t, f i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Polynomial.roots_mul (mul_ne_zero (hf a (Finset.mem_insert_self a t)) hprod_ne),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma reverse_charpoly_isRoot_norm_inv
    {E V : Type*} [Field E] [IsAlgClosed E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (ι : E →+* ℂ) {q : ℕ} {w : ℤ} {F : V →ₗ[E] V}
    (hpure : Module.End.IsIotaPunctuallyPure ι q 1 w F) {ρ : ℂ}
    (hρ : ((F.charpoly.reverse).map ι).IsRoot ρ) :
    ‖ρ⁻¹‖ = (q : ℝ) ^ ((w : ℝ) / 2) := by
  rw [Polynomial.IsRoot.def, charpoly_reverse_eq_prod_one_sub_C_mul_X,
    ← Polynomial.coe_mapRingHom, map_multiset_prod, Polynomial.eval_multiset_prod,
    Multiset.map_map, Multiset.map_map, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hρ
  obtain ⟨α, hα_mem, hα_ev⟩ := hρ
  simp only [Function.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, sub_eq_zero] at hα_ev
  have hρ_ne : ρ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hα_ev; exact one_ne_zero hα_ev
  have hinv : ρ⁻¹ = ι α := mul_right_cancel₀ hρ_ne (by rw [inv_mul_cancel₀ hρ_ne, hα_ev.symm])
  have hroot : F.charpoly.IsRoot α :=
    (Polynomial.mem_roots F.charpoly_monic.ne_zero).mp hα_mem
  have heig : Module.End.HasEigenvalue F α :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly F α).mpr hroot
  have hp := hpure α heig
  rw [hinv, hp, Nat.cast_one, one_mul]

private lemma multiset_filter_finset_sum {ι α : Type*} (p : α → Prop) [DecidablePred p]
    (s : Finset ι) (f : ι → Multiset α) :
    Multiset.filter p (∑ i ∈ s, f i) = ∑ i ∈ s, Multiset.filter p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Multiset.filter_add, ih, Finset.sum_insert ha]

private lemma reverse_map_of_injective {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (hf : Function.Injective f) (p : Polynomial R) :
    (p.map f).reverse = p.reverse.map f := by
  change (p.map f).reflect (p.map f).natDegree = (p.reflect p.natDegree).map f
  rw [Polynomial.natDegree_map_eq_of_injective hf, Polynomial.reflect_map]

private lemma reverse_reverse_of_coeff_zero_ne_zero {R : Type*} [Semiring R] {p : Polynomial R}
    (hp : p.coeff 0 ≠ 0) : p.reverse.reverse = p := by
  have htrail : p.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hp)
  have hdeg : p.reverse.natDegree = p.natDegree := by
    rw [Polynomial.reverse_natDegree, htrail, tsub_zero]
  change p.reverse.reflect p.reverse.natDegree = p
  rw [hdeg]; exact Polynomial.reflect_reflect

private lemma exists_prime_cast_ne_zero (k : Type*) [Field k] :
    ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : k) ≠ 0 := by
  obtain ⟨ℓ, hge, hprime⟩ := Nat.exists_infinite_primes (ringChar k + 1)
  refine ⟨ℓ, hprime, fun h0 ↦ ?_⟩
  have hdvd : ringChar k ∣ ℓ := (CharP.cast_eq_zero_iff k (ringChar k) ℓ).mp h0
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hz
  · rcases (Nat.dvd_prime hprime).mp hdvd with h1 | heq
    · exact hp.ne_one h1
    · omega
  · rw [hz, zero_dvd_iff] at hdvd; exact hprime.ne_zero hdvd

private lemma exists_ringHom_algebraicClosure_padic_complex_comp_eq
    (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (φK : E →ₐ[ℚ] AlgebraicClosure ℚ_[ℓ]) (φC : E →ₐ[ℚ] ℂ) :
    ∃ ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ, ∀ x : E, ι (φK x) = φC x := by
  let K := AlgebraicClosure ℚ_[ℓ]
  have hpad : Cardinal.mk ℚ_[ℓ] ≤ Cardinal.continuum :=
    (Cardinal.mk_le_of_surjective Quotient.mk''_surjective).trans <|
      (Cardinal.mk_le_of_injective (f := fun s : CauSeq ℚ (padicNorm ℓ) ↦ (s : ℕ → ℚ))
        fun _ _ h ↦ Subtype.ext h).trans <| by
        rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_nat, ← Cardinal.aleph0_power_aleph0,
          Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.power_le_power_right (Cardinal.mk_le_aleph0 (α := ℚ))
  have hle : Cardinal.mk K ≤ Cardinal.continuum :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[ℓ] K).trans
      (max_le hpad Cardinal.aleph0_le_continuum)
  let : Algebra E K := φK.toRingHom.toAlgebra
  let : Algebra E ℂ := φC.toRingHom.toAlgebra
  have : Countable E := Countable.of_moduleFinite (R := ℚ)
  have hE : Cardinal.mk E ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis E ℂ
  have hs_le : Cardinal.mk s ≤ Cardinal.mk t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' (K' := ℂ) _ ht hE
        (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum),
      Cardinal.mk_complex]
    exact (Cardinal.mk_le_of_injective Subtype.val_injective).trans hle
  obtain ⟨j⟩ : Nonempty (s ↪ t) := Cardinal.lift_mk_le.{0, 0, 0}.mp (by simpa using hs_le)
  let A := Algebra.adjoin E (Set.range (Subtype.val : s → K))
  let r : MvPolynomial s E →ₐ[E] MvPolynomial t E := MvPolynomial.rename j
  let ψ : A →ₐ[E] ℂ :=
    ((Subalgebra.val (Algebra.adjoin E (Set.range (Subtype.val : t → ℂ)))).comp
      ht.1.aevalEquiv.toAlgHom).comp (r.comp hs.1.aevalEquiv.symm.toAlgHom)
  have hψ_inj : Function.Injective ψ :=
    ((Subtype.val_injective.comp ht.1.aevalEquiv.injective).comp
      (MvPolynomial.rename_injective j j.injective)).comp hs.1.aevalEquiv.symm.injective
  let : Algebra A ℂ := ψ.toRingHom.toAlgebra
  have : FaithfulSMul A ℂ := (faithfulSMul_iff_algebraMap_injective A ℂ).mpr hψ_inj
  have : Algebra.IsAlgebraic A K := hs.isAlgebraic
  let ιAlg : K →ₐ[A] ℂ := IsAlgClosed.lift
  refine ⟨ιAlg.toRingHom, fun x ↦ ?_⟩
  change ιAlg (algebraMap E K x) = algebraMap E ℂ x
  rw [IsScalarTower.algebraMap_eq E A K, RingHom.comp_apply, AlgHom.commutes]
  exact ψ.commutes x

private lemma exists_coprime_rat_zeta_of_dwork
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (a : X ⟶ Spec (.of k))
    [IsSeparated a] [QuasiCompact a] [LocallyOfFiniteType a] :
    ∃ (A_Z B_Z : Polynomial ℤ) (A₁ B₁ : Polynomial ℚ),
      A_Z.coeff 0 = 1 ∧ B_Z.coeff 0 = 1 ∧ A₁.coeff 0 = 1 ∧ B₁.coeff 0 = 1 ∧
      IsCoprime A₁ B₁ ∧ A₁ ∣ A_Z.map (Int.castRingHom ℚ) ∧
      B₁ ∣ B_Z.map (Int.castRingHom ℚ) ∧
      B₁.toPowerSeries * a.hasseWeilZeta = A₁.toPowerSeries := by
  obtain ⟨A_Z, B_Z, _, hBZ_ne, hAZ0, hBZ0, _, hDwork⟩ := dwork_hasseWeilZeta_mul_denom_isUnit a
  let A_Q := A_Z.map (Int.castRingHom ℚ); let B_Q := B_Z.map (Int.castRingHom ℚ)
  have hAQ0 : A_Q.coeff 0 = 1 := by simp [A_Q, hAZ0]
  have hBQ0 : B_Q.coeff 0 = 1 := by simp [B_Q, hBZ0]
  let g := EuclideanDomain.gcd A_Q B_Q
  obtain ⟨A₀, hA₀⟩ := EuclideanDomain.gcd_dvd_left A_Q B_Q
  obtain ⟨B₀, hB₀⟩ := EuclideanDomain.gcd_dvd_right A_Q B_Q
  have hg0 : g.coeff 0 ≠ 0 := fun h ↦ by
    have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hA₀
    rw [hAQ0, Polynomial.mul_coeff_zero, h, zero_mul] at hc; exact one_ne_zero hc
  have hg_ne : g ≠ 0 := fun h ↦ hg0 (by simp [h])
  let A₁ := Polynomial.C (g.coeff 0) * A₀; let B₁ := Polynomial.C (g.coeff 0) * B₀
  have hcA : g.coeff 0 * A₀.coeff 0 = 1 := by
    simpa [hAQ0, Polynomial.mul_coeff_zero] using
      (congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hA₀).symm
  have hcB : g.coeff 0 * B₀.coeff 0 = 1 := by
    simpa [hBQ0, Polynomial.mul_coeff_zero] using
      (congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hB₀).symm
  have hcop : IsCoprime A₁ B₁ := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab A_Q B_Q
    have h1 : A₀ * EuclideanDomain.gcdA A_Q B_Q + B₀ * EuclideanDomain.gcdB A_Q B_Q = 1 :=
      (mul_left_cancel₀ hg_ne <| by
        conv_lhs => rw [mul_one]; dsimp only [g]; rw [hbez]
        conv_rhs => rw [mul_add, ← mul_assoc, ← mul_assoc, ← hA₀, ← hB₀]).symm
    refine ⟨Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA A_Q B_Q,
      Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB A_Q B_Q, ?_⟩
    calc (Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA A_Q B_Q) * A₁ +
          (Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB A_Q B_Q) * B₁
        = (Polynomial.C (g.coeff 0)⁻¹ * Polynomial.C (g.coeff 0)) *
            (A₀ * EuclideanDomain.gcdA A_Q B_Q + B₀ * EuclideanDomain.gcdB A_Q B_Q) := by
          dsimp only [A₁, B₁]; ring
      _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hg0, Polynomial.C_1, h1, mul_one]
  have hdvd_of {X₀ X_Q : Polynomial ℚ} (hX : X_Q = g * X₀) :
      Polynomial.C (g.coeff 0) * X₀ ∣ X_Q :=
    ⟨Polynomial.C (g.coeff 0)⁻¹ * g, Eq.symm <| by
      rw [mul_assoc, mul_left_comm X₀, mul_comm X₀ g, ← mul_assoc, ← Polynomial.C_mul,
        mul_inv_cancel₀ hg0, Polynomial.C_1, one_mul, ← hX]⟩
  have hdvdA : A₁ ∣ A_Q := hdvd_of hA₀
  have hdvdB : B₁ ∣ B_Q := hdvd_of hB₀
  have hcross : B₁ * A_Q = A₁ * B_Q := by
    conv_lhs => rhs; rw [hA₀]
    conv_rhs => rhs; rw [hB₀]
    dsimp only [A₁, B₁]; ring
  have hBQ_ps_ne : B_Q.toPowerSeries ≠ 0 := fun h ↦ hBZ_ne <| by
    have h1 : B_Q = 0 := Polynomial.coe_injective (R := ℚ) (h.trans Polynomial.coe_zero.symm)
    exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      (by simpa [B_Q] using h1)
  refine ⟨A_Z, B_Z, A₁, B₁, hAZ0, hBZ0, by simp [A₁, hcA], by simp [B₁, hcB],
    hcop, hdvdA, hdvdB, mul_left_cancel₀ hBQ_ps_ne ?_⟩
  rw [mul_left_comm, hDwork, ← Polynomial.coe_mul, hcross, Polynomial.coe_mul, mul_comm]

private lemma fin_eq_of_rpow_half_eq {n q : ℕ} (hq : 1 < q) {j₁ j₂ : Fin n}
    (heq : (q : ℝ) ^ ((j₁.1 : ℝ) / 2) = (q : ℝ) ^ ((j₂.1 : ℝ) / 2)) : j₁ = j₂ := by
  have hgt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hexp := (Real.rpow_right_inj (by positivity) hgt.ne').mp heq
  exact Fin.ext (Nat.cast_injective (by linarith : (j₁.1 : ℝ) = (j₂.1 : ℝ)))

private lemma ellAdic_charpoly_prod_eq_rat_zeta
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {d : ℕ} (a : X ⟶ Spec (.of k))
    {A₁ B₁ : Polynomial ℚ} (hA₁0 : A₁.coeff 0 = 1) (hB₁0 : B₁.coeff 0 = 1)
    (hcop : IsCoprime A₁ B₁) (hzeta : B₁.toPowerSeries * a.hasseWeilZeta = A₁.toPowerSeries)
    {K : Type} [Field K] [CharZero K] (ι : K →+* ℂ)
    {P_ℓ : Fin (2 * d + 1) → Polynomial K} (hPℓ0 : ∀ j, (P_ℓ j).coeff 0 = 1)
    (hzeta_ℓ : (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Even j.1),
        (P_ℓ j).toPowerSeries) * a.hasseWeilZeta.map (Rat.castHom K) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Odd j.1), (P_ℓ j).toPowerSeries)
    (hQpure : ∀ (j : Fin (2 * d + 1)) (ρ : ℂ), ((P_ℓ j).map ι).IsRoot ρ →
      ‖ρ⁻¹‖ = (Nat.card k : ℝ) ^ ((j.1 : ℝ) / 2)) :
    (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Even j.1), (P_ℓ j).map ι =
        B₁.map (algebraMap ℚ ℂ)) ∧
      (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Odd j.1), (P_ℓ j).map ι =
        A₁.map (algebraMap ℚ ℂ)) := by
  let evens := Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Even j.1)
  let odds := Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Odd j.1)
  let Q : Fin (2 * d + 1) → ℂ[X] := fun j ↦ (P_ℓ j).map ι
  let AC : ℂ[X] := A₁.map (algebraMap ℚ ℂ); let BC : ℂ[X] := B₁.map (algebraMap ℚ ℂ)
  have hQ0 (j : Fin (2 * d + 1)) : (Q j).coeff 0 = 1 := by
    dsimp only [Q]; rw [Polynomial.coeff_map, hPℓ0 j, map_one]
  have hzeta_C : BC.toPowerSeries * a.hasseWeilZeta.map (algebraMap ℚ ℂ) = AC.toPowerSeries := by
    have hm := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) hzeta
    rw [map_mul] at hm
    rwa [show A₁.toPowerSeries.map (algebraMap ℚ ℂ) = AC.toPowerSeries by ext n; simp [AC],
      show B₁.toPowerSeries.map (algebraMap ℚ ℂ) = BC.toPowerSeries by ext n; simp [BC]] at hm
  have hzeta_Q : (∏ j ∈ evens, (Q j).toPowerSeries) * a.hasseWeilZeta.map (algebraMap ℚ ℂ) =
      ∏ j ∈ odds, (Q j).toPowerSeries := by
    have hm := congrArg (PowerSeries.map ι) hzeta_ℓ
    rw [map_mul, map_prod, map_prod,
      show (a.hasseWeilZeta.map (Rat.castHom K)).map ι = a.hasseWeilZeta.map (algebraMap ℚ ℂ) by
        ext n; simp [PowerSeries.coeff_map]] at hm
    have hcong (s : Finset (Fin (2 * d + 1))) :
        (∏ j ∈ s, (P_ℓ j).toPowerSeries.map ι) = ∏ j ∈ s, (Q j).toPowerSeries :=
      Finset.prod_congr rfl fun j _ ↦ by ext n; simp [Q]
    rwa [hcong, hcong] at hm
  have hcross : BC * (∏ j ∈ odds, Q j) = AC * (∏ j ∈ evens, Q j) := by
    apply Polynomial.coe_injective (R := ℂ)
    have hcoe (s : Finset (Fin (2 * d + 1))) :
        ((∏ j ∈ s, Q j : ℂ[X]) : ℂ⟦X⟧) = ∏ j ∈ s, (Q j).toPowerSeries :=
      map_prod Polynomial.coeToPowerSeries.ringHom Q s
    rw [Polynomial.coe_mul, Polynomial.coe_mul, hcoe, hcoe, ← hzeta_Q, mul_left_comm,
      hzeta_C, mul_comm]
  have hcop_EO : IsCoprime (∏ j ∈ evens, Q j) (∏ j ∈ odds, Q j) := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ]
    intro ρ; by_contra! hboth; rcases hboth with ⟨h1, h2⟩
    simp only [map_prod, Finset.prod_eq_zero_iff, Polynomial.aeval_def,
      Algebra.algebraMap_self, Polynomial.eval₂_id] at h1 h2
    obtain ⟨j₁, hj₁, hj₁r⟩ := h1; obtain ⟨j₂, hj₂, hj₂r⟩ := h2
    have hj_eq := fin_eq_of_rpow_half_eq (Finite.one_lt_card (α := k))
      ((hQpure j₁ ρ hj₁r).symm.trans (hQpure j₂ ρ hj₂r))
    have hodd2 : Odd j₂.1 := (Finset.mem_filter.mp hj₂).2
    rw [← hj_eq] at hodd2
    exact (Nat.not_even_iff_odd.mpr hodd2) (Finset.mem_filter.mp hj₁).2
  have hcop_AB : IsCoprime AC BC := hcop.map (Polynomial.mapRingHom (algebraMap ℚ ℂ))
  have eq_of_dvd_coeff_zero_one {p q : ℂ[X]} (hp0 : p.coeff 0 = 1) (hq0 : q.coeff 0 = 1)
      (hpq : p ∣ q) (hqp : q ∣ p) : p = q := by
    rcases hpq with ⟨u, hu⟩; rcases hqp with ⟨v, hv⟩
    have hp_ne : p ≠ 0 := fun h ↦ by rw [h, Polynomial.coeff_zero] at hp0; exact zero_ne_one hp0
    have huv : u * v = 1 := mul_left_cancel₀ hp_ne <| by rw [← mul_assoc, ← hu, ← hv, mul_one]
    have hu_eq_C : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero
      (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_iff_exists_inv.mpr ⟨v, huv⟩))
    have hu0 : u.coeff 0 = 1 := by
      have hc := congrArg (fun r : ℂ[X] ↦ r.coeff 0) hu
      rwa [hq0, Polynomial.mul_coeff_zero, hp0, one_mul, eq_comm] at hc
    rw [hu, hu_eq_C, hu0, Polynomial.C_1, mul_one]
  have hprod0 (s : Finset (Fin (2 * d + 1))) : (∏ j ∈ s, Q j).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    exact Finset.prod_eq_one fun j _ ↦ by rw [← Polynomial.coeff_zero_eq_eval_zero, hQ0 j]
  refine ⟨?_, ?_⟩
  · exact (eq_of_dvd_coeff_zero_one (by simp [BC, hB₁0]) (hprod0 evens)
      (hcop_AB.symm.dvd_of_dvd_mul_left ⟨∏ j ∈ odds, Q j, hcross.symm⟩)
      (hcop_EO.dvd_of_dvd_mul_right ⟨AC, hcross.trans (mul_comm _ _)⟩)).symm
  · exact (eq_of_dvd_coeff_zero_one (by simp [AC, hA₁0]) (hprod0 odds)
      (hcop_AB.dvd_of_dvd_mul_left ⟨∏ j ∈ evens, Q j, hcross⟩)
      (hcop_EO.symm.dvd_of_dvd_mul_right ⟨BC, hcross.symm.trans (mul_comm _ _)⟩)).symm

private lemma poly_eq_of_prod_eq_of_pure
    {d q : ℕ} (hq : 1 < q) {Q R : Fin (2 * d + 1) → ℂ[X]}
    (hQ0 : ∀ j, (Q j).coeff 0 = 1) (hR0 : ∀ j, (R j).coeff 0 = 1)
    (hQpure : ∀ (j : Fin (2 * d + 1)) (ρ : ℂ),
      (Q j).IsRoot ρ → ‖ρ⁻¹‖ = (q : ℝ) ^ ((j.1 : ℝ) / 2))
    (hRpure : ∀ (j : Fin (2 * d + 1)) (ρ : ℂ),
      (R j).IsRoot ρ → ‖ρ⁻¹‖ = (q : ℝ) ^ ((j.1 : ℝ) / 2))
    (hev_eq : (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Even j.1), Q j) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Even j.1), R j)
    (hod_eq : (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Odd j.1), Q j) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Odd j.1), R j)
    (i : Fin (2 * d + 1)) : Q i = R i := by
  classical
  let evens := Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Even j.1)
  let odds := Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Odd j.1)
  have hne {X : Fin (2 * d + 1) → ℂ[X]} (hX : ∀ j, (X j).coeff 0 = 1) j : X j ≠ 0 :=
    fun h ↦ by have hc := hX j; rw [h, Polynomial.coeff_zero] at hc; exact zero_ne_one hc
  let pred : ℂ → Prop := fun ρ ↦ ‖ρ⁻¹‖ = (q : ℝ) ^ ((i.1 : ℝ) / 2)
  have hfilt {X : Fin (2 * d + 1) → ℂ[X]} (hX0 : ∀ j, (X j).coeff 0 = 1)
      (hXp : ∀ (j : Fin (2 * d + 1)) (ρ : ℂ),
        (X j).IsRoot ρ → ‖ρ⁻¹‖ = (q : ℝ) ^ ((j.1 : ℝ) / 2))
      (s : Finset (Fin (2 * d + 1))) (his : i ∈ s) :
      Multiset.filter pred (∏ j ∈ s, X j).roots = (X i).roots := by
    rw [roots_finset_prod s X fun j _ ↦ hne hX0 j, multiset_filter_finset_sum]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ Multiset.filter_eq_nil.mpr fun ρ hρ hp ↦
        hji <| fin_eq_of_rpow_half_eq hq
          ((hXp j ρ ((Polynomial.mem_roots (hne hX0 j)).mp hρ)).symm.trans hp))
        (fun h ↦ (h his).elim),
      Multiset.filter_eq_self.mpr fun ρ hρ ↦ hXp i ρ ((Polynomial.mem_roots (hne hX0 i)).mp hρ)]
  have hroots_eq_of (s : Finset (Fin (2 * d + 1))) (his : i ∈ s)
      (hs : ∏ j ∈ s, Q j = ∏ j ∈ s, R j) : (Q i).roots = (R i).roots := by
    have hr := congrArg (Multiset.filter pred ∘ Polynomial.roots) hs
    dsimp only [Function.comp_apply] at hr
    rwa [hfilt hQ0 hQpure s his, hfilt hR0 hRpure s his] at hr
  rcases Nat.even_or_odd i.1 with hev_i | hodd_i
  · exact complex_poly_eq_of_coeff_zero_one_of_roots_eq (hQ0 i) (hR0 i)
      (hroots_eq_of evens (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hev_i⟩) hev_eq)
  · exact complex_poly_eq_of_coeff_zero_one_of_roots_eq (hQ0 i) (hR0 i)
      (hroots_eq_of odds (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hodd_i⟩) hod_eq)

private lemma exists_int_poly_of_coeff_zero_one_of_dvd
    {P_Q : Polynomial ℚ} {F_Z : Polynomial ℤ}
    (hP0 : P_Q.coeff 0 = 1) (hF0 : F_Z.coeff 0 = 1)
    (hdvd : P_Q ∣ F_Z.map (Int.castRingHom ℚ)) :
    ∃ P : Polynomial ℤ, P.coeff 0 = 1 ∧ P.map (Int.castRingHom ℚ) = P_Q := by
  have hF_rev_monic : F_Z.reverse.Monic := by
    rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff,
      Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by simp [hF0])), hF0]
  have hP_rev_monic : P_Q.reverse.Monic := by
    rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff,
      Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by simp [hP0])), hP0]
  have hdvd_rev : P_Q.reverse ∣ F_Z.reverse.map (Int.castRingHom ℚ) := by
    rcases hdvd with ⟨G, hG⟩
    have hrev := congrArg Polynomial.reverse hG
    rw [Polynomial.reverse_mul_of_domain,
      reverse_map_of_injective (Int.castRingHom ℚ) Int.cast_injective] at hrev
    exact ⟨G.reverse, hrev⟩
  obtain ⟨H, hH⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hF_rev_monic hdvd_rev
  rw [hP_rev_monic.leadingCoeff, Polynomial.C_1, mul_one,
    show algebraMap ℤ ℚ = Int.castRingHom ℚ from rfl] at hH
  have hmap_rev : (H.reverse).map (Int.castRingHom ℚ) = P_Q := by
    rw [← reverse_map_of_injective (Int.castRingHom ℚ) Int.cast_injective, hH]
    exact reverse_reverse_of_coeff_zero_ne_zero (by simp [hP0])
  refine ⟨H.reverse, ?_, hmap_rev⟩
  apply Int.cast_injective (α := ℚ)
  have hc := congrArg (fun r : Polynomial ℚ ↦ r.coeff 0) hmap_rev
  simpa [hP0] using hc

/-- **Katz–Messing Theorem — Integrality and `ℓ`-Independence of Characteristic Polynomials**
(Katz–Messing 1974, *Invent. Math.* 23, Theorem 1): for any smooth proper morphism
`a : X ⟶ Spec (.of k)` of pure relative dimension `d` over a finite field `k`, there exist
`ℓ`-independent integral polynomials `P : Fin (2 * d + 1) → Polynomial ℤ` with constant term `1`
such that for **every** prime `ℓ` invertible in `k`, `H^i(X_{k̄}, Q̄_ℓ)` is finite-dimensional,
`(geometricFrobeniusEnd a ℓ i.1).charpoly.reverse = (P i).map (Int.castRingHom _)`, and
`finrank H^i(X_{k̄}, Q̄_ℓ) = (P i).natDegree` for all `i : Fin (2 * d + 1)`. -/
@[megatheorem_corollary]
theorem katz_messing_charpoly_reverse_eq_weil_poly
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {d : ℕ}
    (a : X ⟶ Spec (.of k)) [IsProper a] [SmoothOfRelativeDimension d a] :
    ∃ P : Fin (2 * d + 1) → Polynomial ℤ,
      (∀ i, (P i).coeff 0 = 1) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : k) ≠ 0 →
        ∀ (i : Fin (2 * d + 1)),
          FiniteDimensional (AlgebraicClosure ℚ_[ℓ])
            ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ i.1) ∧
          (∀ [FiniteDimensional (AlgebraicClosure ℚ_[ℓ])
              ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ i.1)],
            (geometricFrobeniusEnd a ℓ i.1).charpoly.reverse =
              (P i).map (Int.castRingHom (AlgebraicClosure ℚ_[ℓ]))) ∧
          Module.finrank (AlgebraicClosure ℚ_[ℓ])
            ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ i.1) = (P i).natDegree := by
  have : Smooth a := SmoothOfRelativeDimension.smooth (n := d) (f := a)
  obtain ⟨A_Z, B_Z, A₁, B₁, hAZ0, hBZ0, hA₁0, hB₁0, hcop, hdvdA, hdvdB, hzeta_Q⟩ :=
    exists_coprime_rat_zeta_of_dwork a
  obtain ⟨ℓ₀, hℓ₀_prime, hℓ₀⟩ := exists_prime_cast_ne_zero k
  have : Fact ℓ₀.Prime := ⟨hℓ₀_prime⟩
  let K₀ := AlgebraicClosure ℚ_[ℓ₀]
  have h_pure_of (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ)
      {P_ℓ : Fin (2 * d + 1) → Polynomial (AlgebraicClosure ℚ_[ℓ])}
      (hPℓ_eq : ∀ (j : Fin (2 * d + 1))
        [FiniteDimensional (AlgebraicClosure ℚ_[ℓ])
          ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ j.1)],
        P_ℓ j = (geometricFrobeniusEnd a ℓ j.1).charpoly.reverse)
      (j : Fin (2 * d + 1)) (ρ : ℂ) (hρ : ((P_ℓ j).map ι).IsRoot ρ) :
      ‖ρ⁻¹‖ = (Nat.card k : ℝ) ^ ((j.1 : ℝ) / 2) := by
    obtain ⟨hfin_j, hpure_j⟩ := deligne_weil_purity_smooth_proper a ℓ hℓ ι j.1
    have : FiniteDimensional (AlgebraicClosure ℚ_[ℓ])
        ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ j.1) := hfin_j
    rw [hPℓ_eq j] at hρ
    exact reverse_charpoly_isRoot_norm_inv ι hpure_j hρ
  rcases ellAdic_zeta_factorization_of_trace_formula (d := d) a ℓ₀ hℓ₀ with
    ⟨P₀, hP₀0, _, _, hP₀_eq, hzeta₀⟩
  let E := (A₁ * B₁).SplittingField
  have hE_gal : IsGalois ℚ E :=
    { to_isSeparable := Algebra.IsSeparable.of_integral ℚ E
      to_normal := Normal.of_isSplittingField (A₁ * B₁) }
  let φK : E →ₐ[ℚ] K₀ := IsAlgClosed.lift
  let φC : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨ι₀, hι₀⟩ := exists_ringHom_algebraicClosure_padic_complex_comp_eq ℓ₀ E φK φC
  obtain ⟨hP₀_ev, hP₀_od⟩ := ellAdic_charpoly_prod_eq_rat_zeta a hA₁0 hB₁0 hcop hzeta_Q
    ι₀ hP₀0 hzeta₀ (h_pure_of ℓ₀ hℓ₀ ι₀ hP₀_eq)
  have hP₀_prodK {p : ℕ → Prop} [DecidablePred p] {C_Q : Polynomial ℚ}
      (hC : ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ p j.1), (P₀ j).map ι₀ =
        C_Q.map (algebraMap ℚ ℂ)) :
      ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ p j.1), P₀ j =
        C_Q.map (Rat.castHom K₀) :=
    Polynomial.map_injective ι₀ ι₀.injective <| by
      rw [Polynomial.map_prod, hC, Polynomial.map_map]; congr 1; ext x; simp
  have hP₀_evK := hP₀_prodK hP₀_ev
  have hP₀_odK := hP₀_prodK hP₀_od
  have hP₀_lifts (j : Fin (2 * d + 1)) : ∃ R : E[X], R.map φK.toRingHom = P₀ j := by
    have hP_rev_monic : (P₀ j).reverse.Monic := by
      rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff,
        Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by simp [hP₀0 j])), hP₀0 j]
    have hdvd_AB : P₀ j ∣ (A₁ * B₁).map (Rat.castHom K₀) := by
      rw [Polynomial.map_mul]
      rcases Nat.even_or_odd j.1 with hj | hj
      · exact dvd_mul_of_dvd_right (by
          rw [← hP₀_evK]
          exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)) _
      · exact dvd_mul_of_dvd_left (by
          rw [← hP₀_odK]
          exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)) _
    have hAB_ne_K : (A₁ * B₁).map (Rat.castHom K₀) ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun p : K₀[X] ↦ p.coeff 0) h0
      rw [Polynomial.coeff_map, Polynomial.mul_coeff_zero, hA₁0, hB₁0, mul_one, map_one] at hc
      exact one_ne_zero hc
    have hroots_mem : ∀ ρ ∈ (P₀ j).reverse.roots, ρ ∈ φK.toRingHom.range := by
      intro ρ hρ
      have hρ_root := (Polynomial.mem_roots hP_rev_monic.ne_zero).mp hρ
      have hρ_ne : ρ ≠ 0 := fun h0 ↦ by
        rw [h0, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero,
          Polynomial.coeff_zero_reverse] at hρ_root
        exact Polynomial.leadingCoeff_ne_zero.mpr (fun h ↦ by
          have hc := hP₀0 j; rw [h, Polynomial.coeff_zero] at hc; exact zero_ne_one hc) hρ_root
      have : Invertible ρ⁻¹ := invertibleOfNonzero (inv_ne_zero hρ_ne)
      have hinv_root : (P₀ j).IsRoot ρ⁻¹ := by
        rw [Polynomial.IsRoot.def]
        have hev := Polynomial.eval₂_reflect_eq_zero_iff (RingHom.id K₀) ρ⁻¹ (P₀ j).natDegree
          (P₀ j) le_rfl
        rw [Polynomial.eval₂_id, Polynomial.eval₂_id, invOf_eq_inv, inv_inv] at hev
        change (P₀ j).reverse.eval ρ = 0 ↔ _ at hev
        exact hev.mp hρ_root
      have hmap_comp : ((A₁ * B₁).map (algebraMap ℚ E)).map φK.toRingHom =
          (A₁ * B₁).map (Rat.castHom K₀) := by rw [Polynomial.map_map]; congr 1; ext x; simp
      have hmem_map : ρ⁻¹ ∈ (((A₁ * B₁).map (algebraMap ℚ E)).roots).map φK.toRingHom := by
        rw [Polynomial.roots_map_of_injective_of_card_eq_natDegree φK.injective
          (Polynomial.IsSplittingField.splits E (A₁ * B₁)).natDegree_eq_card_roots.symm,
          hmap_comp]
        exact (Polynomial.mem_roots hAB_ne_K).mpr (Polynomial.IsRoot.dvd hinv_root hdvd_AB)
      rcases Multiset.mem_map.mp hmem_map with ⟨r, _, hr⟩
      exact ⟨r⁻¹, by rw [map_inv₀, hr, inv_inv]⟩
    obtain ⟨R_rev, hR_rev⟩ := (Polynomial.mem_lifts _).mp
      ((IsAlgClosed.splits (P₀ j).reverse).mem_lift_of_roots_mem_range hP_rev_monic φK.toRingHom
        hroots_mem)
    refine ⟨R_rev.reverse, ?_⟩
    rw [← reverse_map_of_injective φK.toRingHom φK.injective, hR_rev]
    exact reverse_reverse_of_coeff_zero_ne_zero (by simp [hP₀0 j])
  choose R hR_eq using hP₀_lifts
  have hR_fixed (j : Fin (2 * d + 1)) (σ : E ≃ₐ[ℚ] E) : R j = (R j).map σ.toRingHom := by
    obtain ⟨ι_σ, hι_σ⟩ :=
      exists_ringHom_algebraicClosure_padic_complex_comp_eq ℓ₀ E φK (φC.comp σ.toAlgHom)
    obtain ⟨hσ_ev, hσ_od⟩ := ellAdic_charpoly_prod_eq_rat_zeta a hA₁0 hB₁0 hcop hzeta_Q
      ι_σ hP₀0 hzeta₀ (h_pure_of ℓ₀ hℓ₀ ι_σ hP₀_eq)
    have hmap_eq : (P₀ j).map ι₀ = (P₀ j).map ι_σ :=
      poly_eq_of_prod_eq_of_pure (Finite.one_lt_card (α := k))
        (fun m ↦ by simp [hP₀0 m]) (fun m ↦ by simp [hP₀0 m])
        (h_pure_of ℓ₀ hℓ₀ ι₀ hP₀_eq) (h_pure_of ℓ₀ hℓ₀ ι_σ hP₀_eq)
        (hP₀_ev.trans hσ_ev.symm) (hP₀_od.trans hσ_od.symm) j
    refine Polynomial.map_injective φC.toRingHom φC.injective ?_
    calc (R j).map φC.toRingHom
        = (R j).map (ι₀.comp φK.toRingHom) := by congr 1; ext x; simp [hι₀ x]
      _ = (P₀ j).map ι₀ := by rw [← Polynomial.map_map, hR_eq j]
      _ = (P₀ j).map ι_σ := hmap_eq
      _ = (R j).map (ι_σ.comp φK.toRingHom) := by rw [← hR_eq j, Polynomial.map_map]
      _ = ((R j).map σ.toRingHom).map φC.toRingHom := by
            rw [Polynomial.map_map]; congr 1; ext x; simp [hι_σ x]
  have hP_Q_ex (j : Fin (2 * d + 1)) : ∃ P_Q : Polynomial ℚ, P_Q.map (algebraMap ℚ E) = R j := by
    refine (Polynomial.mem_lifts _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr fun n ↦ ?_)
    refine (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := E)
      ((R j).coeff n)).mpr fun σ ↦ ?_
    have hc := congrArg (fun p : E[X] ↦ p.coeff n) (hR_fixed j σ)
    simpa [Polynomial.coeff_map] using hc.symm
  choose P_Q hP_Q_eq using hP_Q_ex
  have hP_Q0 (j : Fin (2 * d + 1)) : (P_Q j).coeff 0 = 1 := by
    have h1 := congrArg (fun p : K₀[X] ↦ p.coeff 0) (hR_eq j)
    rw [← hP_Q_eq j, Polynomial.map_map, Polynomial.coeff_map, hP₀0 j] at h1
    exact (φK.injective.comp (algebraMap ℚ E).injective) (by simpa using h1)
  have hP₀_rat (j : Fin (2 * d + 1)) : P₀ j = (P_Q j).map (Rat.castHom K₀) := by
    rw [← hR_eq j, ← hP_Q_eq j, Polynomial.map_map]; congr 1; ext x; simp
  have hP_Q_ev : (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Even j.1), P_Q j) = B₁ :=
    Polynomial.map_injective (Rat.castHom K₀) (Rat.castHom K₀).injective <| by
      rw [Polynomial.map_prod]; simpa only [← hP₀_rat] using hP₀_evK
  have hP_Q_od : (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Odd j.1), P_Q j) = A₁ :=
    Polynomial.map_injective (Rat.castHom K₀) (Rat.castHom K₀).injective <| by
      rw [Polynomial.map_prod]; simpa only [← hP₀_rat] using hP₀_odK
  have hP_int (j : Fin (2 * d + 1)) :
      ∃ P : Polynomial ℤ, P.coeff 0 = 1 ∧ P.map (Int.castRingHom ℚ) = P_Q j := by
    rcases Nat.even_or_odd j.1 with hj | hj
    · exact exists_int_poly_of_coeff_zero_one_of_dvd (hP_Q0 j) hBZ0 <| dvd_trans (by
        rw [← hP_Q_ev]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)) hdvdB
    · exact exists_int_poly_of_coeff_zero_one_of_dvd (hP_Q0 j) hAZ0 <| dvd_trans (by
        rw [← hP_Q_od]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)) hdvdA
  choose P hP0 hP_rat using hP_int
  refine ⟨P, hP0, fun ℓ _ hℓ i ↦ ?_⟩
  let K := AlgebraicClosure ℚ_[ℓ]
  obtain ⟨ι⟩ := nonempty_ringHom_algebraicClosure_padic_complex ℓ
  obtain ⟨hfin, hpure⟩ := deligne_weil_purity_smooth_proper a ℓ hℓ ι i.1
  rcases ellAdic_zeta_factorization_of_trace_formula (d := d) a ℓ hℓ with
    ⟨P_ℓ, hPℓ0, _, _, hPℓ_eq, hzeta_ℓ⟩
  obtain ⟨hℓ_ev, hℓ_od⟩ := ellAdic_charpoly_prod_eq_rat_zeta a hA₁0 hB₁0 hcop hzeta_Q
    ι hPℓ0 hzeta_ℓ (h_pure_of ℓ hℓ ι hPℓ_eq)
  have hmap_i : (P_ℓ i).map ι = (P₀ i).map ι₀ :=
    poly_eq_of_prod_eq_of_pure (Finite.one_lt_card (α := k))
      (fun j ↦ by simp [hPℓ0 j]) (fun j ↦ by simp [hP₀0 j])
      (h_pure_of ℓ hℓ ι hPℓ_eq) (h_pure_of ℓ₀ hℓ₀ ι₀ hP₀_eq)
      (hℓ_ev.trans hP₀_ev.symm) (hℓ_od.trans hP₀_od.symm) i
  have hPℓ_eq_Pi : P_ℓ i = (P i).map (Int.castRingHom K) := by
    apply Polynomial.map_injective ι ι.injective
    rw [hmap_i, hP₀_rat i, ← hP_rat i, Polynomial.map_map, Polynomial.map_map, Polynomial.map_map]
    congr 1; ext x; simp
  have hchar_eq :
      ∀ [FiniteDimensional K ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ i.1)],
        (geometricFrobeniusEnd a ℓ i.1).charpoly.reverse = (P i).map (Int.castRingHom K) :=
    fun {_} ↦ (hPℓ_eq i).symm.trans hPℓ_eq_Pi
  refine ⟨hfin, hchar_eq, ?_⟩
  have : FiniteDimensional K ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ i.1) := hfin
  let F_i := geometricFrobeniusEnd a ℓ i.1
  have hc0_ne : F_i.charpoly.coeff 0 ≠ 0 := fun hc0 ↦ by
    have hp0 := hpure 0 ((Module.End.hasEigenvalue_iff_isRoot_charpoly F_i 0).mpr
      (by rwa [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero]))
    rw [map_zero, norm_zero] at hp0
    exact (Real.rpow_pos_of_pos (by exact_mod_cast Nat.card_pos (α := k)) _).ne hp0
  have hrev_deg : F_i.charpoly.reverse.natDegree = F_i.charpoly.natDegree := by
    rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc0_ne),
      tsub_zero]
  have hmap_deg : ((P i).map (Int.castRingHom K)).natDegree = (P i).natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective (P i)
  rw [← LinearMap.charpoly_natDegree F_i, ← hrev_deg, hchar_eq, hmap_deg]

/-- **Katz–Messing Corollary — `ℓ`-Independence of `ℓ`-adic Betti Numbers**
(Katz–Messing 1974, *Invent. Math.* 23, Corollary 1): for any smooth proper morphism
`a : X ⟶ Spec (.of k)` of pure relative dimension `d` over a finite field `k`, any two primes
`ℓ₁, ℓ₂` invertible in `k`, and every cohomological degree `n : ℕ`,
`dim H^n(X_{k̄}, Q̄_{ℓ₁}) = dim H^n(X_{k̄}, Q̄_{ℓ₂})`. -/
@[megatheorem_corollary]
theorem katz_messing_betti_ell_independent
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {d : ℕ}
    (a : X ⟶ Spec (.of k)) [IsProper a] [SmoothOfRelativeDimension d a]
    (ℓ₁ ℓ₂ : ℕ) [Fact ℓ₁.Prime] [Fact ℓ₂.Prime]
    (hℓ₁ : (ℓ₁ : k) ≠ 0) (hℓ₂ : (ℓ₂ : k) ≠ 0) (n : ℕ) :
    Module.finrank (AlgebraicClosure ℚ_[ℓ₁])
        ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ₁ n) =
      Module.finrank (AlgebraicClosure ℚ_[ℓ₂])
        ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ₂ n) := by
  by_cases hn : n ≤ 2 * d
  · have hkm := katz_messing_charpoly_reverse_eq_weil_poly (d := d) a
    rcases hkm with ⟨P, _, hP⟩
    let i : Fin (2 * d + 1) := ⟨n, by omega⟩
    exact (hP ℓ₁ hℓ₁ i).2.2.trans (hP ℓ₂ hℓ₂ i).2.2.symm
  · have hgt : 2 * d < n := by omega
    rw [ellAdicCohomology_finrank_eq_zero_of_gt_two_mul_dim a ℓ₁ hℓ₁ hgt,
      ellAdicCohomology_finrank_eq_zero_of_gt_two_mul_dim a ℓ₂ hℓ₂ hgt]

end KatzMessing

end AlgebraicGeometry

/-! ### 4. Witt–Nygaard Filtration, Syntomic Cohomology, and Crystalline/Rigid Comparisons -/

namespace WittVector

section NygaardAndSyntomic

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

local notation "𝕎" => WittVector p

/-- The `i`-th Nygaard submodule `N^{≥ i}(M, φ) = {x ∈ M | ∃ y ∈ M, p^i • y = φ(x)}` of a
`𝕎 R`-module `M` equipped with a `WittVector.frobenius`-semilinear endomorphism `φ`. -/
def nygaardSubmodule {M : Type*} [AddCommGroup M] [Module (𝕎 R) M]
    (φ : M →ₛₗ[WittVector.frobenius (p := p) (R := R)] M) (i : ℕ) : Submodule (𝕎 R) M where
  carrier := {x : M | ∃ y : M, ((p : 𝕎 R) ^ i) • y = φ x}
  add_mem' := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ ⟨y₁ + y₂, by rw [smul_add, map_add, hy₁, hy₂]⟩
  zero_mem' := ⟨0, by rw [map_zero, smul_zero]⟩
  smul_mem' a _ := fun ⟨y, hy⟩ ↦ ⟨WittVector.frobenius a • y, by
    rw [LinearMap.map_smulₛₗ, ← hy, smul_smul, mul_comm, ← smul_smul]⟩

/-- Membership in `nygaardSubmodule φ i` iff `∃ y : M, ((p : 𝕎 R) ^ i) • y = φ x`. -/
@[simp, grind =]
theorem mem_nygaardSubmodule_iff {M : Type*} [AddCommGroup M] [Module (𝕎 R) M]
    (φ : M →ₛₗ[WittVector.frobenius (p := p) (R := R)] M) (i : ℕ) (x : M) :
    x ∈ nygaardSubmodule φ i ↔ ∃ y : M, ((p : 𝕎 R) ^ i) • y = φ x := by
  rfl

/-- At level `0`, `nygaardSubmodule φ 0 = ⊤`. -/
@[simp, grind =]
theorem nygaardSubmodule_zero {M : Type*} [AddCommGroup M] [Module (𝕎 R) M]
    (φ : M →ₛₗ[WittVector.frobenius (p := p) (R := R)] M) :
    nygaardSubmodule φ 0 = ⊤ := by
  ext x; simp [mem_nygaardSubmodule_iff]

/-- Antitonicity of Nygaard filtration: `i ≤ j → nygaardSubmodule φ j ≤ nygaardSubmodule φ i`. -/
theorem nygaardSubmodule_anti {M : Type*} [AddCommGroup M] [Module (𝕎 R) M]
    (φ : M →ₛₗ[WittVector.frobenius (p := p) (R := R)] M) {i j : ℕ} (hij : i ≤ j) :
    nygaardSubmodule φ j ≤ nygaardSubmodule φ i := by
  intro x hx
  rw [mem_nygaardSubmodule_iff] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  refine ⟨((p : 𝕎 R) ^ (j - i)) • y, ?_⟩
  rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hij, hy]

/-- Scalar multiplication by `p` shifts Nygaard degree by `+ 1`. -/
theorem smul_p_mem_nygaardSubmodule_succ {M : Type*} [AddCommGroup M] [Module (𝕎 R) M]
    (φ : M →ₛₗ[WittVector.frobenius (p := p) (R := R)] M) {i : ℕ} {x : M}
    (hx : x ∈ nygaardSubmodule φ i) :
    (p : 𝕎 R) • x ∈ nygaardSubmodule φ (i + 1) := by
  rw [mem_nygaardSubmodule_iff] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  refine ⟨y, ?_⟩
  have hfp : WittVector.frobenius (p : 𝕎 R) = (p : 𝕎 R) := map_natCast WittVector.frobenius p
  rw [LinearMap.map_smulₛₗ, hfp, ← hy, pow_succ', mul_smul]

/-- Over a perfect characteristic-`p` ring `R`, the Nygaard filtration on the unit crystal
`(𝕎 R, frobenius)` equals the `p`-adic power ideal `Ideal.span {(p : 𝕎 R) ^ i}`. -/
theorem nygaardSubmodule_unitCrystal_eq_span_pow [CharP R p] [PerfectRing R p] (i : ℕ) :
    nygaardSubmodule (WittVector.frobenius (p := p) (R := R)).toSemilinearMap i =
      Ideal.span {(p : 𝕎 R) ^ i} := by
  ext x
  rw [mem_nygaardSubmodule_iff, Ideal.mem_span_singleton]
  have hfp : ∀ n : ℕ, WittVector.frobenius ((p : 𝕎 R) ^ n) = (p : 𝕎 R) ^ n := fun n ↦ by
    rw [map_pow, map_natCast]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · let e := WittVector.frobeniusEquiv p R
    refine ⟨e.symm y, ?_⟩
    apply (WittVector.frobenius_bijective (p := p) (R := R)).injective
    change WittVector.frobenius x = WittVector.frobenius ((p : 𝕎 R) ^ i * e.symm y)
    rw [map_mul, hfp i]
    have he : WittVector.frobenius (e.symm y) = y := e.apply_symm_apply y
    rw [he]; exact hy.symm
  · refine ⟨WittVector.frobenius z, ?_⟩
    change (p : 𝕎 R) ^ i * WittVector.frobenius z = WittVector.frobenius x
    rw [hz, map_mul, hfp i]

/-- Fontaine–Messing / BMS syntomic weight-`r` fixed additive subgroup
`H^0_syn(M, r) := {x ∈ M | φ(x) = p^r • x}` (contained in `nygaardSubmodule φ r`). -/
def syntomicFixedAddSubgroup {M : Type*} [AddCommGroup M] [Module (𝕎 R) M]
    (φ : M →ₛₗ[WittVector.frobenius (p := p) (R := R)] M) (r : ℕ) : AddSubgroup M where
  carrier := {x : M | φ x = ((p : 𝕎 R) ^ r) • x}
  add_mem' {x y} hx hy := by
    change φ (x + y) = _
    rw [map_add, hx, hy, smul_add]
  zero_mem' := by change φ 0 = _; rw [map_zero, smul_zero]
  neg_mem' {x} hx := by
    change φ (-x) = _
    rw [map_neg, hx, smul_neg]

/-- Membership characterization for `syntomicFixedAddSubgroup φ r`. -/
@[simp, grind =]
theorem mem_syntomicFixedAddSubgroup_iff {M : Type*} [AddCommGroup M] [Module (𝕎 R) M]
    (φ : M →ₛₗ[WittVector.frobenius (p := p) (R := R)] M) (r : ℕ) (x : M) :
    x ∈ syntomicFixedAddSubgroup φ r ↔ φ x = ((p : 𝕎 R) ^ r) • x := by
  rfl

/-- Every element of `syntomicFixedAddSubgroup φ r` lies in `nygaardSubmodule φ r`. -/
theorem mem_nygaardSubmodule_of_mem_syntomicFixedAddSubgroup
    {M : Type*} [AddCommGroup M] [Module (𝕎 R) M]
    (φ : M →ₛₗ[WittVector.frobenius (p := p) (R := R)] M) {r : ℕ} {x : M}
    (hx : x ∈ syntomicFixedAddSubgroup φ r) : x ∈ nygaardSubmodule φ r :=
  (mem_nygaardSubmodule_iff φ r x).mpr ⟨x, hx.symm⟩

/-- On a `p^r`-torsion-free `𝕎 R`-module `M`, the Fontaine–Messing syntomic operator
`syntomicDiff : nygaardSubmodule φ r →+ M` sends `x` to `φ_r(x) - x`, where
`p^r • φ_r(x) = φ(x)`. -/
noncomputable def syntomicDiff {M : Type*} [AddCommGroup M] [Module (𝕎 R) M]
    (φ : M →ₛₗ[WittVector.frobenius (p := p) (R := R)] M) (r : ℕ)
    (hinj : Function.Injective (fun m : M ↦ ((p : 𝕎 R) ^ r) • m)) :
    ↥(nygaardSubmodule φ r) →+ M where
  toFun x := ((mem_nygaardSubmodule_iff φ r x.1).mp x.2).choose - x.1
  map_zero' := by
    have hspec :=
      ((mem_nygaardSubmodule_iff φ r (0 : M)).mp (nygaardSubmodule φ r).zero_mem).choose_spec
    have h0 :
        ((mem_nygaardSubmodule_iff φ r (0 : M)).mp (nygaardSubmodule φ r).zero_mem).choose =
          0 := by
      apply hinj
      dsimp only
      rw [hspec, map_zero, smul_zero]
    change ((mem_nygaardSubmodule_iff φ r (0 : M)).mp (nygaardSubmodule φ r).zero_mem).choose -
      (0 : M) = 0
    rw [h0, sub_self]
  map_add' x y := by
    let dx := ((mem_nygaardSubmodule_iff φ r x.1).mp x.2).choose
    let dy := ((mem_nygaardSubmodule_iff φ r y.1).mp y.2).choose
    let dxy := ((mem_nygaardSubmodule_iff φ r (x + y).1).mp (x + y).2).choose
    have hdx : ((p : 𝕎 R) ^ r) • dx = φ x.1 :=
      ((mem_nygaardSubmodule_iff φ r x.1).mp x.2).choose_spec
    have hdy : ((p : 𝕎 R) ^ r) • dy = φ y.1 :=
      ((mem_nygaardSubmodule_iff φ r y.1).mp y.2).choose_spec
    have hdxy : ((p : 𝕎 R) ^ r) • dxy = φ (x.1 + y.1) :=
      ((mem_nygaardSubmodule_iff φ r (x + y).1).mp (x + y).2).choose_spec
    have hsum : dxy = dx + dy := by
      apply hinj
      dsimp only
      rw [hdxy, map_add, smul_add, hdx, hdy]
    change dxy - (x.1 + y.1) = (dx - x.1) + (dy - y.1)
    rw [hsum]; abel

/-- Kernel of `syntomicDiff φ r hinj` consists precisely of Nygaard elements in
`syntomicFixedAddSubgroup φ r`. -/
@[grind =]
theorem mem_ker_syntomicDiff_iff {M : Type*} [AddCommGroup M] [Module (𝕎 R) M]
    (φ : M →ₛₗ[WittVector.frobenius (p := p) (R := R)] M) (r : ℕ)
    (hinj : Function.Injective (fun m : M ↦ ((p : 𝕎 R) ^ r) • m))
    (x : ↥(nygaardSubmodule φ r)) :
    x ∈ (syntomicDiff φ r hinj).ker ↔ x.1 ∈ syntomicFixedAddSubgroup φ r := by
  rw [AddMonoidHom.mem_ker]
  change ((mem_nygaardSubmodule_iff φ r x.1).mp x.2).choose - x.1 = 0 ↔
    φ x.1 = ((p : 𝕎 R) ^ r) • x.1
  rw [sub_eq_zero]
  have hspec := ((mem_nygaardSubmodule_iff φ r x.1).mp x.2).choose_spec
  exact ⟨fun h ↦ by rw [← hspec, h], fun h ↦ hinj (hspec.trans h)⟩

/-- **Artin–Schreier–Witt Syntomic Calculation at Weight `0`**: on `(𝕎 (ZMod p), frobenius)`,
`syntomicFixedAddSubgroup` at weight `0` is all of `𝕎 (ZMod p)` (nontrivial `ℤ_p`-fixed locus). -/
theorem syntomicFixedAddSubgroup_zmod_zero :
    syntomicFixedAddSubgroup (WittVector.frobenius (p := p) (R := ZMod p)).toSemilinearMap 0 = ⊤ ∧
      Nontrivial (WittVector p (ZMod p)) :=
  ⟨by ext x; simp [WittVector.frobenius_zmodp], inferInstance⟩

/-- **Syntomic Vanishing in Positive Weight on the Unit Crystal**: for `1 ≤ r`,
`syntomicFixedAddSubgroup` on `(𝕎 (ZMod p), frobenius)` at weight `r` vanishes (`= ⊥`). -/
theorem syntomicFixedAddSubgroup_zmod_eq_bot_of_pos {r : ℕ} (hr : 1 ≤ r) :
    syntomicFixedAddSubgroup (WittVector.frobenius (p := p) (R := ZMod p)).toSemilinearMap r =
      ⊥ := by
  ext x
  rw [mem_syntomicFixedAddSubgroup_iff, AddSubgroup.mem_bot]
  change WittVector.frobenius x = (p : WittVector p (ZMod p)) ^ r * x ↔ x = 0
  rw [WittVector.frobenius_zmodp]
  have hu : IsUnit (1 - (p : WittVector p (ZMod p)) ^ r) := by
    rw [WittVector.isUnit_iff_isUnit_coeff_zero_of_isNilpotent ⟨1, by simp⟩]
    have hp0 : ((p : WittVector p (ZMod p)) ^ r).coeff 0 = 0 := by
      rw [← WittVector.constantCoeff_apply, map_pow, map_natCast, ZMod.natCast_self,
        zero_pow (by omega : r ≠ 0)]
    have hc1 : (1 - (p : WittVector p (ZMod p)) ^ r).coeff 0 = 1 := by
      rw [← WittVector.constantCoeff_apply, map_sub, map_one,
        WittVector.constantCoeff_apply, hp0, sub_zero]
    rw [hc1]; exact isUnit_one
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_zero]⟩
  have hmul : (1 - (p : WittVector p (ZMod p)) ^ r) * x = 0 := by
    rw [sub_mul, one_mul, ← h, sub_self]
  exact hu.mul_left_cancel (by rw [hmul, mul_zero])

end NygaardAndSyntomic

end WittVector

namespace TauCeti.Dagger

local notation "Ball" => Subring.unitClosedBall

/-- Canonical uniformizer `p` in the unit ball `Ball ℚ_[p]` for an arbitrary prime `p`, with
`0 < ‖(p : ℚ_[p])‖ < 1`. -/
noncomputable def padicPrimeUniformizer (p : ℕ) [Fact p.Prime] : Ball ℚ_[p] :=
  ⟨((p : ℕ) : ℚ_[p]), Subring.mem_unitClosedBall.mpr <| by
    rw [Padic.norm_p]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)⟩

/-- Coercion of `padicPrimeUniformizer p` to `ℚ_[p]` equals `p`. -/
@[simp]
theorem coe_padicPrimeUniformizer (p : ℕ) [Fact p.Prime] :
    (padicPrimeUniformizer p : ℚ_[p]) = (p : ℚ_[p]) := by
  rfl

/-- `padicPrimeUniformizer p` is nonzero for every prime `p`. -/
theorem padicPrimeUniformizer_ne_zero (p : ℕ) [Fact p.Prime] :
    padicPrimeUniformizer p ≠ 0 := by
  intro h
  have hv : ((p : ℕ) : ℚ_[p]) = 0 := congrArg Subtype.val h
  exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero hv

/-- `‖(padicPrimeUniformizer p : ℚ_[p])‖ < 1` for every prime `p`. -/
theorem padicPrimeUniformizer_norm_lt_one (p : ℕ) [Fact p.Prime] :
    ‖(padicPrimeUniformizer p : ℚ_[p])‖ < 1 := by
  change ‖((p : ℕ) : ℚ_[p])‖ < 1
  rw [Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

/-- Canonical `ℚ_[p]`-linear degree-`0` comparison equivalence between Monsky–Washnitzer rigid
cohomology over `Ball ℚ_[p]` and divided-power crystalline de Rham cohomology
`DividedPowerAlgebra.dpDeRhamCohomology ℚ_[p] (Fin r → ℚ_[p]) 0` for every prime `p` and rank
`r : ℕ`. -/
noncomputable def monskyWashnitzerDPDeRhamZeroEquiv (p r : ℕ) [Fact p.Prime] :
    monskyWashnitzerCohomology (MvPolynomial (Fin 0) (Ball ℚ_[p]))
        (padicPrimeUniformizer_ne_zero p) (padicPrimeUniformizer_norm_lt_one p) 0 ≃ₗ[ℚ_[p]]
      DividedPowerAlgebra.dpDeRhamCohomology ℚ_[p] (Fin r → ℚ_[p]) 0 :=
  (monskyWashnitzerCohomologyPolyZeroEquiv ℚ_[p]
    (padicPrimeUniformizer_ne_zero p) (padicPrimeUniformizer_norm_lt_one p)).trans
    (DividedPowerAlgebra.dpDeRhamCohomologyZeroEquiv ℚ_[p] r).symm

end TauCeti.Dagger
