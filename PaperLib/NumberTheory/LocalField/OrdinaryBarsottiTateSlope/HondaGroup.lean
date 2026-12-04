module

public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.FormalGroupTrunc
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.InductiveSystem
public import PaperLib.RingTheory.FormalGroup.Honda
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Unramified.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Honda Height-`h` Barsotti-Tate Groups in Characteristic `p`

This module constructs the connected 1-dimensional Barsotti-Tate (`p`-divisible) group
`PaperLib.BarsottiTate.hondaBT R p h` of arbitrary height `h ≥ 1` associated to Honda's canonical
formal
group law `FormalGroup.hondaFormalGroup p h R` over any commutative ring `R` of prime
characteristic `p`.

## Main Definitions & Theorems

- `PaperLib.BarsottiTate.hondaFormalGroup_nsmulSeries_pow`: factorization
  `[p^n]_F(X) = X ^ (p ^ (n * h)) * u_n` with `u_n(0) = 1` for Honda's formal group law in
  characteristic `p`.
- `PaperLib.BarsottiTate.hondaBT R p h`: the height-`h` Barsotti-Tate group over `R` whose level
  `n` is
  `Spec (R[X] / (X ^ (p ^ (n * h))))`, with transition inclusions given by canonical truncation
  quotients and projections induced by multiplication by `p ^ n` in Honda's formal group law.
- `PaperLib.BarsottiTate.hondaBT_level_finrank`: fiberwise rank `p ^ (n * h)` at level `n`.
- `PaperLib.BarsottiTate.hondaBTLevelHopfIso`, `PaperLib.BarsottiTate.hondaBTLevelCoordEquiv`:
  coordinate Hopf
  algebra and coordinate-ring isomorphisms at level `n`.
- `PaperLib.BarsottiTate.hondaBT_level_isLocalRing`,
  `PaperLib.BarsottiTate.hondaBT_level_one_isLocalRing`,
  `PaperLib.BarsottiTate.hondaBTLevelOneCotangentEquiv`,
  `PaperLib.BarsottiTate.hondaBT_level_one_cotangent_rank`,
  `PaperLib.BarsottiTate.hondaBT_not_etale`: connectedness (locality over local base rings),
  cotangent space
  of rank `1`, and failure of étaleness at level `1`.

All declarations in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat
open scoped Polynomial TensorProduct

universe u

public section

namespace PaperLib.BarsottiTate

/-! ### Section 1: Honda `[p^n]`-series factorization and exact truncated sequences -/

section HondaSeries

variable {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (h : ℕ+)

/-- Over a characteristic-`p` ring `R`, the `p^n`-series of Honda's height-`h` formal group law
factors as `[p^n]_F(X) = X ^ (p ^ (n * h)) * u` with `u(0) = 1`. -/
theorem hondaFormalGroup_nsmulSeries_pow (n : ℕ) :
    ∃ u : PowerSeries R, u.constantCoeff = 1 ∧
      (FormalGroup.hondaFormalGroup p h R).nsmulSeries (p ^ n) =
        PowerSeries.X ^ p ^ (n * (h : ℕ)) * u := by
  set F := FormalGroup.hondaFormalGroup p h R
  have hp : p.Prime := Fact.out
  have hbase : ∃ u₁ : PowerSeries R, u₁.constantCoeff = 1 ∧
      F.nsmulSeries p = PowerSeries.X ^ p ^ (h : ℕ) * u₁ := by
    have hdvd : PowerSeries.X ^ p ^ (h : ℕ) ∣ F.nsmulSeries p := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      rcases m with _ | _ | m
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact F.constantCoeff_nsmulSeries p
      · rw [FormalGroup.coeff_one_nsmulSeries_hondaFormalGroup, CharP.cast_eq_zero R p]
      · exact FormalGroup.coeff_nsmulSeries_hondaFormalGroup_eq_zero p h (by omega) hm
    obtain ⟨u₁, hu₁⟩ := hdvd
    refine ⟨u₁, ?_, hu₁⟩
    have hc := congrArg (PowerSeries.coeff (p ^ (h : ℕ))) hu₁
    rw [FormalGroup.coeff_pow_nsmulSeries_hondaFormalGroup, CharP.cast_eq_zero R p,
      zero_pow (by have : 2 ≤ p ^ (h : ℕ) := hp.two_le.trans (Nat.le_self_pow h.ne_zero p); omega),
      sub_zero, PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun hlt ↦ absurd le_rfl hlt),
      Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc
    exact hc.symm
  induction n with
  | zero => exact ⟨1, map_one _, by simp [F, FormalGroup.nsmulSeries_one]⟩
  | succ n ih =>
    obtain ⟨u₁, hu₁0, hu₁⟩ := hbase; obtain ⟨u, hu0, hu⟩ := ih
    have hS : PowerSeries.HasSubst (F.nsmulSeries p) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (F.constantCoeff_nsmulSeries p)
    refine ⟨u₁ ^ p ^ (n * (h : ℕ)) * u.subst (F.nsmulSeries p), ?_, ?_⟩
    · rw [map_mul, map_pow, hu₁0, one_pow, one_mul]
      exact (MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero hS.const
        (fun _ ↦ F.constantCoeff_nsmulSeries p) u).trans hu0
    · rw [pow_succ, F.nsmulSeries_mul, hu, PowerSeries.subst_mul hS, PowerSeries.subst_pow hS,
        PowerSeries.subst_X hS, hu₁, mul_pow, ← pow_mul, ← pow_add,
        add_mul, one_mul, Nat.add_comm (n * (h : ℕ)), mul_assoc]

end HondaSeries

section TruncBasisHelpers

private lemma coord_mul_gen_pow_eq_zero {R : Type u} [CommRing R] [Nontrivial R]
    {F : FormalGroup R} {p k a b : ℕ} (hab : b < a) (hb : b < p ^ k) (z : FormalGroupTrunc F p k) :
    (FormalGroupTrunc.basis F p k).repr (FormalGroupTrunc.gen F p k ^ a * z) ⟨b, hb⟩ = 0 := by
  have hrep : z = ∑ j : Fin (p ^ k),
      (FormalGroupTrunc.basis F p k).repr z j • FormalGroupTrunc.gen F p k ^ (j : ℕ) := by
    conv_lhs => rw [← (FormalGroupTrunc.basis F p k).sum_repr z]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [FormalGroupTrunc.basis_apply]
  rw [hrep, Finset.mul_sum, map_sum]
  change (Finsupp.applyAddHom (⟨b, hb⟩ : Fin (p ^ k))) (∑ j : Fin (p ^ k), _) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  change (FormalGroupTrunc.basis F p k).repr _ ⟨b, hb⟩ = 0
  rw [mul_smul_comm, map_smul, Finsupp.smul_apply, ← pow_add]
  by_cases hlt : a + (j : ℕ) < p ^ k
  · have hne : (⟨a + (j : ℕ), hlt⟩ : Fin (p ^ k)) ≠ ⟨b, hb⟩ :=
      fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega
    rw [← FormalGroupTrunc.basis_apply F p k ⟨a + (j : ℕ), hlt⟩, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hne.symm, smul_zero]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
    rw [hd, pow_add, FormalGroupTrunc.gen_pow_eq_zero, zero_mul, map_zero, Finsupp.zero_apply,
      smul_zero]

private lemma upperTriang_surjective {R : Type u} [CommRing R] [Nontrivial R]
    {F : FormalGroup R} {p k₁ k₂ : ℕ} (hk₁ : 0 < p ^ k₁)
    (f : FormalGroupTrunc F p k₂ →ₐ[R] FormalGroupTrunc F p (k₁ + k₂))
    {u : FormalGroupTrunc F p (k₁ + k₂)}
    (hfx : f (FormalGroupTrunc.gen F p k₂) = FormalGroupTrunc.gen F p (k₁ + k₂) ^ p ^ k₁ * u)
    (hu : ∀ q : ℕ, ∃ w : FormalGroupTrunc F p (k₁ + k₂),
      u ^ q = 1 + FormalGroupTrunc.gen F p (k₁ + k₂) * w) :
    Function.Surjective (fun c : Fin (p ^ k₁) → FormalGroupTrunc F p k₂ ↦
      ∑ j : Fin (p ^ k₁), f (c j) * FormalGroupTrunc.gen F p (k₁ + k₂) ^ (j : ℕ)) := by
  let A := p ^ k₁; let B := p ^ k₂
  have hAB : A * B = p ^ (k₁ + k₂) := (pow_add p k₁ k₂).symm
  let x := FormalGroupTrunc.gen F p (k₁ + k₂)
  let xm := FormalGroupTrunc.gen F p k₂
  let Φ : (Fin A → FormalGroupTrunc F p k₂) →ₗ[R] FormalGroupTrunc F p (k₁ + k₂) :=
    { toFun := fun c ↦ ∑ j : Fin A, f (c j) * x ^ (j : ℕ)
      map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [Finset.smul_sum] }
  have hpow_mem : ∀ d : ℕ, d ≤ A * B → ∀ k : ℕ, k = A * B - d →
      ∃ c : Fin A → FormalGroupTrunc F p k₂, Φ c = x ^ k := by
    intro d; induction d using Nat.strong_induction_on with
    | _ d ih =>
      rcases d with _ | d
      · intro _ k hk; refine ⟨0, ?_⟩
        rw [map_zero, hk, Nat.sub_zero, hAB, FormalGroupTrunc.gen_pow_eq_zero]
      · intro hd k hk
        have hklt : k < A * B := by omega
        let q := k / A; let r : Fin A := ⟨k % A, Nat.mod_lt k hk₁⟩
        obtain ⟨w, hw⟩ := hu q
        have hsingle : Φ (Pi.single r (xm ^ q)) = x ^ k + x ^ (k + 1) * w := by
          change (∑ j : Fin A, f ((Pi.single r (xm ^ q) : Fin A → FormalGroupTrunc F p k₂) j) *
            x ^ (j : ℕ)) = _
          rw [Finset.sum_eq_single r
            (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero, zero_mul])
            (fun hr ↦ absurd (Finset.mem_univ r) hr), Pi.single_eq_same, map_pow, hfx, mul_pow,
            ← pow_mul, hw]
          have hdm : A * q + (r : ℕ) = k := Nat.div_add_mod k A
          calc x ^ (A * q) * (1 + x * w) * x ^ (r : ℕ)
              = x ^ (A * q + (r : ℕ)) + x ^ (A * q + (r : ℕ) + 1) * w := by
                rw [pow_add, pow_add, pow_one]; ring
            _ = x ^ k + x ^ (k + 1) * w := by rw [hdm]
        have hrep : w = ∑ j : Fin (p ^ (k₁ + k₂)),
            (FormalGroupTrunc.basis F p (k₁ + k₂)).repr w j • x ^ (j : ℕ) := by
          conv_lhs => rw [← (FormalGroupTrunc.basis F p (k₁ + k₂)).sum_repr w]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [FormalGroupTrunc.basis_apply]
        have hterm : ∀ j : Fin (p ^ (k₁ + k₂)), ∃ cj,
            Φ cj = (FormalGroupTrunc.basis F p (k₁ + k₂)).repr w j • x ^ (k + 1 + (j : ℕ)) := by
          intro j
          by_cases hlt : k + 1 + (j : ℕ) < A * B
          · obtain ⟨c₀, hc₀⟩ := ih (A * B - (k + 1 + (j : ℕ))) (by omega) (Nat.sub_le _ _)
              (k + 1 + (j : ℕ)) (by omega)
            exact ⟨(FormalGroupTrunc.basis F p (k₁ + k₂)).repr w j • c₀, by rw [map_smul, hc₀]⟩
          · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
            have h0 : x ^ (k + 1 + (j : ℕ)) = 0 := by
              rw [ht, hAB, pow_add, FormalGroupTrunc.gen_pow_eq_zero, zero_mul]
            exact ⟨0, by rw [map_zero, h0, smul_zero]⟩
        choose cj hcj using hterm
        refine ⟨Pi.single r (xm ^ q) - ∑ j, cj j, ?_⟩
        rw [map_sub, map_sum, hsingle]
        have hsum : (∑ j, Φ (cj j)) = x ^ (k + 1) * w := by
          rw [hrep, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hcj j, mul_smul_comm, ← pow_add]
        rw [hsum, add_sub_cancel_right]
  intro y
  have hrep : y = ∑ j : Fin (p ^ (k₁ + k₂)),
      (FormalGroupTrunc.basis F p (k₁ + k₂)).repr y j • x ^ (j : ℕ) := by
    conv_lhs => rw [← (FormalGroupTrunc.basis F p (k₁ + k₂)).sum_repr y]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [FormalGroupTrunc.basis_apply]
  have hterm : ∀ j : Fin (p ^ (k₁ + k₂)), ∃ cj,
      Φ cj = (FormalGroupTrunc.basis F p (k₁ + k₂)).repr y j • x ^ (j : ℕ) := fun j ↦ by
    have hjlt : (j : ℕ) < A * B := hAB.symm ▸ j.isLt
    obtain ⟨c₀, hc₀⟩ := hpow_mem (A * B - (j : ℕ)) (Nat.sub_le _ _) (j : ℕ) (by omega)
    exact ⟨(FormalGroupTrunc.basis F p (k₁ + k₂)).repr y j • c₀, by rw [map_smul, hc₀]⟩
  choose cj hcj using hterm
  refine ⟨∑ j, cj j, ?_⟩
  change Φ (∑ j, cj j) = y
  rw [map_sum, hrep]
  exact Finset.sum_congr rfl fun j _ ↦ hcj j

private lemma upperTriang_injective {R : Type u} [CommRing R] [Nontrivial R]
    {F : FormalGroup R} {p k₁ k₂ : ℕ} (hk₁ : 0 < p ^ k₁) (hk₂ : 0 < p ^ k₂)
    (f : FormalGroupTrunc F p k₂ →ₐ[R] FormalGroupTrunc F p (k₁ + k₂))
    {u : FormalGroupTrunc F p (k₁ + k₂)}
    (hfx : f (FormalGroupTrunc.gen F p k₂) = FormalGroupTrunc.gen F p (k₁ + k₂) ^ p ^ k₁ * u)
    (hu : ∀ q : ℕ, ∃ w : FormalGroupTrunc F p (k₁ + k₂),
      u ^ q = 1 + FormalGroupTrunc.gen F p (k₁ + k₂) * w) :
    Function.Injective (fun c : Fin (p ^ k₁) → FormalGroupTrunc F p k₂ ↦
      ∑ j : Fin (p ^ k₁), f (c j) * FormalGroupTrunc.gen F p (k₁ + k₂) ^ (j : ℕ)) := by
  let A := p ^ k₁; let B := p ^ k₂
  have hAB : A * B = p ^ (k₁ + k₂) := (pow_add p k₁ k₂).symm
  let x := FormalGroupTrunc.gen F p (k₁ + k₂)
  let xm := FormalGroupTrunc.gen F p k₂
  let Φ : (Fin A → FormalGroupTrunc F p k₂) →ₗ[R] FormalGroupTrunc F p (k₁ + k₂) :=
    { toFun := fun c ↦ ∑ j : Fin A, f (c j) * x ^ (j : ℕ)
      map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [Finset.smul_sum] }
  change Function.Injective Φ
  rw [injective_iff_map_eq_zero]
  intro c hc; by_contra hcne
  have hdiv_lt : ∀ {a : ℕ}, a < A * B → a / A < B := fun ha ↦
    Nat.div_lt_of_lt_mul (mul_comm A B ▸ ha)
  let coeff : ℕ → R := fun a ↦
    if ha : a < A * B then
      (FormalGroupTrunc.basis F p k₂).repr (c ⟨a % A, Nat.mod_lt a hk₁⟩) ⟨a / A, hdiv_lt ha⟩
    else 0
  have hex : ∃ a : ℕ, coeff a ≠ 0 := by
    by_contra hall; push Not at hall; apply hcne; funext r
    apply (FormalGroupTrunc.basis F p k₂).repr.injective; ext q
    have ha : A * (q : ℕ) + (r : ℕ) < A * B := by
      have h1 : (q : ℕ) + 1 ≤ B := q.isLt; nlinarith [r.isLt]
    have h0 := hall (A * (q : ℕ) + (r : ℕ))
    simp only [coeff, ha, ↓reduceDIte] at h0
    have hmod : (A * (q : ℕ) + (r : ℕ)) % A = (r : ℕ) := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    have hdiv : (A * (q : ℕ) + (r : ℕ)) / A = (q : ℕ) := by
      rw [Nat.mul_add_div hk₁, Nat.div_eq_of_lt r.isLt, add_zero]
    have hr' : (⟨(A * (q : ℕ) + (r : ℕ)) % A, Nat.mod_lt _ hk₁⟩ : Fin A) = r := Fin.ext hmod
    have hq' : (⟨(A * (q : ℕ) + (r : ℕ)) / A, hdiv_lt ha⟩ : Fin B) = q := Fin.ext hdiv
    rw [hr', hq'] at h0; simpa using h0
  classical
  let a₀ := Nat.find hex
  have ha₀_ne : coeff a₀ ≠ 0 := Nat.find_spec hex
  have ha₀_lt : a₀ < A * B := by
    by_contra hge; exact ha₀_ne (dite_eq_right_iff.mpr (fun h ↦ absurd h hge))
  have ha₀_min : ∀ a < a₀, coeff a = 0 := fun a ha ↦ of_not_not (Nat.find_min hex ha)
  have hΦ_exp : Φ c = ∑ a ∈ Finset.range (A * B), coeff a • (f xm ^ (a / A) * x ^ (a % A)) := by
    change (∑ r : Fin A, f (c r) * x ^ (r : ℕ)) = _
    have hcr : ∀ r : Fin A, f (c r) * x ^ (r : ℕ) =
        ∑ q : Fin B, ((FormalGroupTrunc.basis F p k₂).repr (c r) q) •
          (f xm ^ (q : ℕ) * x ^ (r : ℕ)) := fun r ↦ by
      have h1 : c r = ∑ q : Fin B,
          ((FormalGroupTrunc.basis F p k₂).repr (c r) q) • xm ^ (q : ℕ) := by
        conv_lhs => rw [← (FormalGroupTrunc.basis F p k₂).sum_repr (c r)]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [FormalGroupTrunc.basis_apply]
      conv_lhs => rw [h1]
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [map_smul, map_pow, smul_mul_assoc]
    simp_rw [hcr]; rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun p : Fin A × Fin B ↦ A * (p.2 : ℕ) + (p.1 : ℕ))
      (fun a ↦ (⟨a % A, Nat.mod_lt a hk₁⟩, ⟨(a / A) % B, Nat.mod_lt _ hk₂⟩)) ?_ ?_ ?_ ?_ ?_
    · intro ⟨r, q⟩ _; rw [Finset.mem_range]
      have h1 : (q : ℕ) + 1 ≤ B := q.isLt; nlinarith [r.isLt]
    · intro _ _; exact Finset.mem_univ _
    · intro ⟨r, q⟩ _; ext
      · dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      · dsimp; rw [Nat.mul_add_div hk₁, Nat.div_eq_of_lt r.isLt, add_zero, Nat.mod_eq_of_lt q.isLt]
    · intro a ha; dsimp
      rw [Nat.mod_eq_of_lt (hdiv_lt (Finset.mem_range.mp ha)), Nat.div_add_mod]
    · intro ⟨r, q⟩ _
      have ha : A * (q : ℕ) + (r : ℕ) < A * B := by
        have h1 : (q : ℕ) + 1 ≤ B := q.isLt; nlinarith [r.isLt]
      have hmod : (A * (q : ℕ) + (r : ℕ)) % A = (r : ℕ) := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      have hdiv : (A * (q : ℕ) + (r : ℕ)) / A = (q : ℕ) := by
        rw [Nat.mul_add_div hk₁, Nat.div_eq_of_lt r.isLt, add_zero]
      simp only [coeff, ha, ↓reduceDIte, hmod, hdiv]; rfl
  have hcoord := congrArg
    (fun y ↦ (FormalGroupTrunc.basis F p (k₁ +
      k₂)).repr y ⟨a₀, hAB ▸ ha₀_lt⟩) (hΦ_exp.symm.trans hc)
  rw [map_zero, Finsupp.zero_apply, map_sum] at hcoord
  change (Finsupp.applyAddHom (⟨a₀, hAB ▸ ha₀_lt⟩ : Fin (p ^ (k₁ + k₂))))
    (∑ a ∈ Finset.range (A * B), _) = 0 at hcoord
  rw [map_sum, Finset.sum_eq_single a₀] at hcoord
  · obtain ⟨w, hw⟩ := hu (a₀ / A)
    have hterm : f xm ^ (a₀ / A) * x ^ (a₀ % A) = x ^ a₀ + x ^ (a₀ + 1) * w := by
      rw [hfx, mul_pow, hw, ← pow_mul]
      calc x ^ (A * (a₀ / A)) * (1 + x * w) * x ^ (a₀ % A)
          = x ^ (A * (a₀ / A) + a₀ % A) + x ^ (A * (a₀ / A) + a₀ % A + 1) * w := by
            rw [pow_add, pow_add, pow_one]; ring
        _ = x ^ a₀ + x ^ (a₀ + 1) * w := by rw [Nat.div_add_mod]
    change (FormalGroupTrunc.basis F p (k₁ + k₂)).repr
      (coeff a₀ • (f xm ^ (a₀ / A) * x ^ (a₀ % A))) ⟨a₀, hAB ▸ ha₀_lt⟩ = 0 at hcoord
    rw [hterm, map_smul, Finsupp.smul_apply, map_add, Finsupp.add_apply,
      coord_mul_gen_pow_eq_zero (Nat.lt_succ_self a₀) (hAB ▸ ha₀_lt) w, add_zero,
      ← FormalGroupTrunc.basis_apply F p (k₁ + k₂) ⟨a₀, hAB ▸ ha₀_lt⟩,
      Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hcoord
    exact ha₀_ne hcoord
  · intro a _ hne
    change (FormalGroupTrunc.basis F p (k₁ + k₂)).repr _ ⟨a₀, hAB ▸ ha₀_lt⟩ = 0
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ha₀_min a hlt, zero_smul, map_zero, Finsupp.zero_apply]
    · rw [hfx, mul_pow, ← pow_mul, mul_assoc, mul_comm (u ^ (a / A)), ← mul_assoc,
        ← pow_add, Nat.div_add_mod a A, map_smul, Finsupp.smul_apply,
        coord_mul_gen_pow_eq_zero hgt (hAB ▸ ha₀_lt), smul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr ha₀_lt) hnot

end TruncBasisHelpers

section HondaHopfExact

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (h : ℕ+)

private abbrev hondaTrunc (n : ℕ) : Type u :=
  FormalGroupTrunc (FormalGroup.hondaFormalGroup p h R) p (n * (h : ℕ))

private noncomputable abbrev hondaHopfObj (n : ℕ) :
    FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R :=
  FormalGroupTrunc.hopfObj (FormalGroup.hondaFormalGroup p h R) p (n * (h : ℕ))

omit [CharP R p] in
private lemma hondaIncl_gen_pow (n m : ℕ) :
    FormalGroupTrunc.gen (FormalGroup.hondaFormalGroup p h R) p (n * (h : ℕ)) ^
      p ^ ((n + m) * (h : ℕ)) = 0 := by
  have hle : p ^ (n * (h : ℕ)) ≤ p ^ ((n + m) * (h : ℕ)) :=
    Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (Nat.mul_le_mul_right (h : ℕ) (Nat.le_add_right n m))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, pow_add, FormalGroupTrunc.gen_pow_eq_zero, zero_mul]

private noncomputable def hondaInclBialgHom (n m : ℕ) :
    hondaTrunc R p h (n + m) →ₐc[R] hondaTrunc R p h n := by
  set F := FormalGroup.hondaFormalGroup p h R
  let φ : hondaTrunc R p h (n + m) →ₐ[R] hondaTrunc R p h n :=
    FormalGroupTrunc.liftAlgHom F p ((n + m) * (h : ℕ))
      (FormalGroupTrunc.gen F p (n * (h : ℕ))) (hondaIncl_gen_pow R p h n m)
  refine BialgHom.ofAlgHom φ ?_ ?_
  · apply FormalGroupTrunc.algHom_ext
    simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, FormalGroupTrunc.counit_gen]
    change Coalgebra.counit (R := R) (φ (FormalGroupTrunc.gen F p ((n + m) * (h : ℕ)))) = 0
    rw [FormalGroupTrunc.liftAlgHom_gen, FormalGroupTrunc.counit_gen]
  · apply FormalGroupTrunc.algHom_ext
    simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, FormalGroupTrunc.comul_gen_evalFG]
    rw [evalFG_map _ F (FormalGroupTrunc.gen_tmul_one_pow F p _)
      (FormalGroupTrunc.one_tmul_gen_pow F p _)]
    simp only [Algebra.TensorProduct.map_tmul, map_one]
    change evalFG F (φ (FormalGroupTrunc.gen F p ((n + m) * (h : ℕ))) ⊗ₜ[R] 1)
        (1 ⊗ₜ[R] φ (FormalGroupTrunc.gen F p ((n + m) * (h : ℕ)))) =
      Coalgebra.comul (R := R) (φ (FormalGroupTrunc.gen F p ((n + m) * (h : ℕ))))
    simp only [φ, FormalGroupTrunc.liftAlgHom_gen]
    exact (FormalGroupTrunc.comul_gen_evalFG F p (n * (h : ℕ))).symm

private lemma hondaInclBialgHom_gen (n m : ℕ) :
    hondaInclBialgHom R p h n m (FormalGroupTrunc.gen _ p ((n + m) * (h : ℕ))) =
      FormalGroupTrunc.gen _ p (n * (h : ℕ)) :=
  FormalGroupTrunc.liftAlgHom_gen (FormalGroup.hondaFormalGroup p h R) p ((n + m) * (h : ℕ)) _
    (hondaIncl_gen_pow R p h n m)

private lemma hondaInclBialgHom_surjective (n m : ℕ) :
    Function.Surjective (hondaInclBialgHom R p h n m) := by
  intro y
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective
    (g := (Polynomial.X ^ p ^ (n * (h : ℕ)) : R[X])) y
  refine ⟨AdjoinRoot.mk (Polynomial.X ^ p ^ ((n + m) * (h : ℕ)) : R[X]) q, ?_⟩
  change FormalGroupTrunc.liftAlgHom (FormalGroup.hondaFormalGroup p h R) p ((n + m) * (h : ℕ))
      (FormalGroupTrunc.gen (FormalGroup.hondaFormalGroup p h R) p (n * (h : ℕ)))
      (hondaIncl_gen_pow R p h n m)
      (AdjoinRoot.mk (Polynomial.X ^ p ^ ((n + m) * (h : ℕ)) : R[X]) q) = _
  rw [FormalGroupTrunc.liftAlgHom_mk]
  exact AdjoinRoot.aeval_eq q

private lemma hondaInclBialgHom_ker (n m : ℕ) :
    RingHom.ker (hondaInclBialgHom R p h n m).toAlgHom.toRingHom =
      Ideal.span {(FormalGroupTrunc.gen (FormalGroup.hondaFormalGroup p h R) p
        ((n + m) * (h : ℕ)) ^ p ^ (n * (h : ℕ)))} := by
  apply le_antisymm
  · intro y hy
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective
      (g := (Polynomial.X ^ p ^ ((n + m) * (h : ℕ)) : R[X])) y
    have hq : AdjoinRoot.mk (Polynomial.X ^ p ^ (n * (h : ℕ)) : R[X]) q = 0 := by
      have h1 : FormalGroupTrunc.liftAlgHom (FormalGroup.hondaFormalGroup p h R) p
          ((n + m) * (h : ℕ))
          (FormalGroupTrunc.gen (FormalGroup.hondaFormalGroup p h R) p (n * (h : ℕ)))
          (hondaIncl_gen_pow R p h n m)
          (AdjoinRoot.mk (Polynomial.X ^ p ^ ((n + m) * (h : ℕ)) : R[X]) q) = 0 := hy
      rw [FormalGroupTrunc.liftAlgHom_mk] at h1
      change Polynomial.aeval (AdjoinRoot.root (Polynomial.X ^ p ^ (n * (h : ℕ)) : R[X])) q = 0
        at h1
      rwa [AdjoinRoot.aeval_eq] at h1
    obtain ⟨r, rfl⟩ := (AdjoinRoot.mk_eq_zero).mp hq
    rw [map_mul, map_pow, AdjoinRoot.mk_X]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow]
    change hondaInclBialgHom R p h n m
        (FormalGroupTrunc.gen (FormalGroup.hondaFormalGroup p h R) p ((n + m) * (h : ℕ))) ^
        p ^ (n * (h : ℕ)) = 0
    rw [hondaInclBialgHom_gen, FormalGroupTrunc.gen_pow_eq_zero]

private lemma hondaNsmul_evalPS_pow_eq_zero (n m : ℕ) :
    evalPS (FormalGroupTrunc.gen (FormalGroup.hondaFormalGroup p h R) p ((n + m) * (h : ℕ)))
        ((FormalGroup.hondaFormalGroup p h R).nsmulSeries (p ^ n)) ^ p ^ (m * (h : ℕ)) = 0 := by
  set F := FormalGroup.hondaFormalGroup p h R
  obtain ⟨u, _, hu⟩ := hondaFormalGroup_nsmulSeries_pow (R := R) p h n
  rw [hu, evalPS_mul (FormalGroupTrunc.gen_pow_eq_zero F p _),
    evalPS_X_pow (FormalGroupTrunc.gen_pow_eq_zero F p _), mul_pow, ← pow_mul, ← pow_add,
    ← add_mul, FormalGroupTrunc.gen_pow_eq_zero, zero_mul]

private noncomputable def hondaProjBialgHom (n m : ℕ) :
    hondaTrunc R p h m →ₐc[R] hondaTrunc R p h (n + m) := by
  set F := FormalGroup.hondaFormalGroup p h R
  let x := FormalGroupTrunc.gen F p ((n + m) * (h : ℕ))
  let φ : hondaTrunc R p h m →ₐ[R] hondaTrunc R p h (n + m) :=
    FormalGroupTrunc.liftAlgHom F p (m * (h : ℕ))
      (evalPS x (F.nsmulSeries (p ^ n))) (hondaNsmul_evalPS_pow_eq_zero R p h n m)
  refine BialgHom.ofAlgHom φ ?_ ?_
  · apply FormalGroupTrunc.algHom_ext
    simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, FormalGroupTrunc.counit_gen]
    have hφ : φ (FormalGroupTrunc.gen F p (m * (h : ℕ))) = evalPS x (F.nsmulSeries (p ^ n)) :=
      FormalGroupTrunc.liftAlgHom_gen F p (m * (h : ℕ)) _ _
    change (Bialgebra.counitAlgHom R (hondaTrunc R p h (n + m)))
        (φ (FormalGroupTrunc.gen F p (m * (h : ℕ)))) = 0
    rw [hφ, evalPS_map _ (FormalGroupTrunc.gen_pow_eq_zero F p _), Bialgebra.counitAlgHom_apply,
      FormalGroupTrunc.counit_gen, evalPS_zero_arg, F.constantCoeff_nsmulSeries, map_zero]
  · apply FormalGroupTrunc.algHom_ext
    simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, FormalGroupTrunc.comul_gen_evalFG]
    have hx := FormalGroupTrunc.gen_tmul_one_pow F p ((n + m) * (h : ℕ))
    have hy := FormalGroupTrunc.one_tmul_gen_pow F p ((n + m) * (h : ℕ))
    have hFG := evalFG_pow_char_pow_eq_zero p ((n + m) * (h : ℕ)) F hx hy
    have hφ : φ (FormalGroupTrunc.gen F p (m * (h : ℕ))) = evalPS x (F.nsmulSeries (p ^ n)) :=
      FormalGroupTrunc.liftAlgHom_gen F p (m * (h : ℕ)) _ _
    rw [evalFG_map _ F (FormalGroupTrunc.gen_tmul_one_pow F p _)
      (FormalGroupTrunc.one_tmul_gen_pow F p _)]
    simp only [Algebra.TensorProduct.map_tmul, map_one]
    change evalFG F (φ (FormalGroupTrunc.gen F p (m * (h : ℕ))) ⊗ₜ[R] 1)
        (1 ⊗ₜ[R] φ (FormalGroupTrunc.gen F p (m * (h : ℕ)))) =
      (Bialgebra.comulAlgHom R (hondaTrunc R p h (n + m)))
        (φ (FormalGroupTrunc.gen F p (m * (h : ℕ))))
    rw [hφ, evalPS_map _ (FormalGroupTrunc.gen_pow_eq_zero F p _), Bialgebra.comulAlgHom_apply,
      FormalGroupTrunc.comul_gen_evalFG, evalPS_subst_evalFG F hx hy hFG]
    let ιL : hondaTrunc R p h (n + m) →ₐ[R]
        hondaTrunc R p h (n + m) ⊗[R] hondaTrunc R p h (n + m) :=
      Algebra.TensorProduct.includeLeft
    let ιR : hondaTrunc R p h (n + m) →ₐ[R]
        hondaTrunc R p h (n + m) ⊗[R] hondaTrunc R p h (n + m) :=
      Algebra.TensorProduct.includeRight
    have hL : evalPS x (F.nsmulSeries (p ^ n)) ⊗ₜ[R] (1 : hondaTrunc R p h (n + m)) =
        evalPS (x ⊗ₜ[R] (1 : hondaTrunc R p h (n + m))) (F.nsmulSeries (p ^ n)) :=
      evalPS_map ιL (FormalGroupTrunc.gen_pow_eq_zero F p _) _
    have hR : (1 : hondaTrunc R p h (n + m)) ⊗ₜ[R] evalPS x (F.nsmulSeries (p ^ n)) =
        evalPS ((1 : hondaTrunc R p h (n + m)) ⊗ₜ[R] x) (F.nsmulSeries (p ^ n)) :=
      evalPS_map ιR (FormalGroupTrunc.gen_pow_eq_zero F p _) _
    rw [hL, hR]

private lemma hondaProjBialgHom_gen (n m : ℕ) :
    hondaProjBialgHom R p h n m (FormalGroupTrunc.gen _ p (m * (h : ℕ))) =
      evalPS (FormalGroupTrunc.gen (FormalGroup.hondaFormalGroup p h R) p ((n + m) * (h : ℕ)))
        ((FormalGroup.hondaFormalGroup p h R).nsmulSeries (p ^ n)) :=
  FormalGroupTrunc.liftAlgHom_gen (FormalGroup.hondaFormalGroup p h R) p (m * (h : ℕ)) _
    (hondaNsmul_evalPS_pow_eq_zero R p h n m)

private lemma hondaProjBialgHom_faithfullyFlat (n m : ℕ) :
    (hondaProjBialgHom R p h n m).toAlgHom.toRingHom.FaithfullyFlat := by
  set F := FormalGroup.hondaFormalGroup p h R
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  have hmul : (n + m) * (h : ℕ) = n * (h : ℕ) + m * (h : ℕ) := add_mul n m (h : ℕ)
  let eCast : hondaTrunc R p h (n + m) ≃ₐ[R] FormalGroupTrunc F p (n * (h : ℕ) + m * (h : ℕ)) :=
    AlgEquiv.ofAlgHom
      (FormalGroupTrunc.liftAlgHom F p ((n + m) * (h : ℕ))
        (FormalGroupTrunc.gen F p (n * (h : ℕ) + m * (h : ℕ)))
        (by rw [hmul]; exact FormalGroupTrunc.gen_pow_eq_zero F p _))
      (FormalGroupTrunc.liftAlgHom F p (n * (h : ℕ) + m * (h : ℕ))
        (FormalGroupTrunc.gen F p ((n + m) * (h : ℕ)))
        (by rw [← hmul]; exact FormalGroupTrunc.gen_pow_eq_zero F p _))
      (FormalGroupTrunc.algHom_ext F p _ (by simp [F]))
      (FormalGroupTrunc.algHom_ext F p _ (by simp [F]))
  let f : FormalGroupTrunc F p (m * (h : ℕ)) →ₐ[R]
      FormalGroupTrunc F p (n * (h : ℕ) + m * (h : ℕ)) :=
    eCast.toAlgHom.comp (hondaProjBialgHom R p h n m).toAlgHom
  obtain ⟨u, hu0, hu⟩ := hondaFormalGroup_nsmulSeries_pow (R := R) p h n
  have hfx : f (FormalGroupTrunc.gen F p (m * (h : ℕ))) =
      FormalGroupTrunc.gen F p (n * (h : ℕ) + m * (h : ℕ)) ^ p ^ (n * (h : ℕ)) *
        evalPS (FormalGroupTrunc.gen F p (n * (h : ℕ) + m * (h : ℕ))) u := by
    have h1 : f (FormalGroupTrunc.gen F p (m * (h : ℕ))) =
        eCast.toAlgHom (evalPS (FormalGroupTrunc.gen F p ((n + m) * (h : ℕ)))
          (F.nsmulSeries (p ^ n))) :=
      congrArg eCast (hondaProjBialgHom_gen R p h n m)
    have heGen : eCast.toAlgHom (FormalGroupTrunc.gen F p ((n + m) * (h : ℕ))) =
        FormalGroupTrunc.gen F p (n * (h : ℕ) + m * (h : ℕ)) :=
      FormalGroupTrunc.liftAlgHom_gen F p ((n + m) * (h : ℕ)) _
        (by rw [hmul]; exact FormalGroupTrunc.gen_pow_eq_zero F p _)
    rw [h1, evalPS_map eCast.toAlgHom (FormalGroupTrunc.gen_pow_eq_zero F p _), heGen, hu,
      evalPS_mul (FormalGroupTrunc.gen_pow_eq_zero F p _),
      evalPS_X_pow (FormalGroupTrunc.gen_pow_eq_zero F p _)]
  obtain ⟨w₀, hw₀⟩ := evalPS_of_constantCoeff_one_eq_one_add
    (FormalGroupTrunc.gen_pow_eq_zero F p (n * (h : ℕ) + m * (h : ℕ))) hu0
  have hu_pow : ∀ q : ℕ, ∃ w : FormalGroupTrunc F p (n * (h : ℕ) + m * (h : ℕ)),
      evalPS (FormalGroupTrunc.gen F p (n * (h : ℕ) + m * (h : ℕ))) u ^ q =
        1 + FormalGroupTrunc.gen F p (n * (h : ℕ) + m * (h : ℕ)) * w := fun q ↦ by
    induction q with
    | zero => exact ⟨0, by simp⟩
    | succ q ih =>
      obtain ⟨wq, hwq⟩ := ih
      exact ⟨wq + w₀ + FormalGroupTrunc.gen F p _ * (wq * w₀), by rw [pow_succ, hwq, hw₀]; ring⟩
  have hApos : 0 < p ^ (n * (h : ℕ)) := pow_pos (Fact.out : p.Prime).pos _
  have hBpos : 0 < p ^ (m * (h : ℕ)) := pow_pos (Fact.out : p.Prime).pos _
  let : Algebra (FormalGroupTrunc F p (m * (h : ℕ)))
      (FormalGroupTrunc F p (n * (h : ℕ) + m * (h : ℕ))) := f.toRingHom.toAlgebra
  let Φ : (Fin (p ^ (n * (h : ℕ))) → FormalGroupTrunc F p (m * (h : ℕ))) →ₗ[
      FormalGroupTrunc F p (m * (h : ℕ))]
      FormalGroupTrunc F p (n * (h : ℕ) + m * (h : ℕ)) :=
    { toFun := fun c ↦ ∑ j : Fin (p ^ (n * (h : ℕ))),
        f (c j) * FormalGroupTrunc.gen F p (n * (h : ℕ) + m * (h : ℕ)) ^ (j : ℕ)
      map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        change ∑ j, f (r * c j) * _ = f r * ∑ j, f (c j) * _
        simp_rw [map_mul, mul_assoc]; rw [Finset.mul_sum] }
  let eLin := LinearEquiv.ofBijective Φ
    ⟨upperTriang_injective hApos hBpos f hfx hu_pow, upperTriang_surjective hApos f hfx hu_pow⟩
  let b := (Pi.basisFun (FormalGroupTrunc F p (m * (h : ℕ))) (Fin (p ^ (n * (h : ℕ))))).map eLin
  have : Nonempty (Fin (p ^ (n * (h : ℕ)))) := ⟨⟨0, hApos⟩⟩
  have hf_ff : f.toRingHom.FaithfullyFlat := by
    change (algebraMap (FormalGroupTrunc F p (m * (h : ℕ)))
      (FormalGroupTrunc F p (n * (h : ℕ) + m * (h : ℕ)))).FaithfullyFlat
    rw [RingHom.faithfullyFlat_algebraMap_iff]
    exact Module.FaithfullyFlat.of_linearEquiv _ _ b.repr
  have hEq : (hondaProjBialgHom R p h n m).toAlgHom.toRingHom =
      eCast.symm.toRingHom.comp f.toRingHom := by
    ext z; exact (eCast.symm_apply_apply _).symm
  rw [hEq]
  exact RingHom.FaithfullyFlat.comp hf_ff
    (RingHom.FaithfullyFlat.of_bijective (f := eCast.symm.toRingHom) eCast.symm.bijective)

private lemma hondaHopf_isShortExact (n m : ℕ) :
    CommHopfAlgCat.IsShortExact
      (_root_.CommHopfAlgCat.ofHom (hondaProjBialgHom R p h n m))
      (_root_.CommHopfAlgCat.ofHom (hondaInclBialgHom R p h n m)) := by
  refine ⟨hondaProjBialgHom_faithfullyFlat R p h n m,
    hondaInclBialgHom_surjective R p h n m, ?_⟩
  change RingHom.ker (hondaInclBialgHom R p h n m).toAlgHom.toRingHom = _
  rw [hondaInclBialgHom_ker, CommHopfAlgCat.kernelHopfIdeal_toIdeal]
  set F := FormalGroup.hondaFormalGroup p h R
  have haug : (HopfIdeal.augmentation R (hondaTrunc R p h m)).toIdeal =
      Ideal.span {FormalGroupTrunc.gen F p (m * (h : ℕ))} := by
    ext z
    rw [HopfIdeal.mem_toIdeal, HopfIdeal.mem_augmentation,
      ← FormalGroupTrunc.ker_counit_eq_span_gen, RingHom.mem_ker]
    rfl
  rw [haug, Ideal.map_span, Set.image_singleton]
  change Ideal.span {(FormalGroupTrunc.gen F p ((n + m) * (h : ℕ)) ^ p ^ (n * (h : ℕ)))} =
    Ideal.span {hondaProjBialgHom R p h n m (FormalGroupTrunc.gen F p (m * (h : ℕ)))}
  rw [hondaProjBialgHom_gen]
  obtain ⟨u, hu0, hu⟩ := hondaFormalGroup_nsmulSeries_pow (R := R) p h n
  rw [hu, evalPS_mul (FormalGroupTrunc.gen_pow_eq_zero F p _),
    evalPS_X_pow (FormalGroupTrunc.gen_pow_eq_zero F p _)]
  exact (Ideal.span_singleton_mul_right_unit
    (isUnit_evalPS_of_constantCoeff_one (FormalGroupTrunc.gen_pow_eq_zero F p _) hu0) _).symm

end HondaHopfExact

/-! ### Section 2: Hopf-to-group-scheme bridge and `hondaBT` -/

section HopfBridge

private noncomputable abbrev flfEquiv (R : Type u) [CommRing R] :=
  finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat in
private noncomputable abbrev flfCompιIso (R : Type u) [CommRing R] :=
  functorCompιIso R

variable {R : Type u} [CommRing R]

open scoped CategoryTheory.MonObj in
private lemma hopfSpec_map_unit_comp_counit (H K : _root_.CommHopfAlgCat.{u} R) :
    (hopfSpec (CommRingCat.of R)).map
        (_root_.CommHopfAlgCat.ofHom
          ((Bialgebra.unitBialgHom R K).comp (Bialgebra.counitBialgHom R H))).op =
      (0 : (hopfSpec (CommRingCat.of R)).obj (op K) ⟶
        (hopfSpec (CommRingCat.of R)).obj (op H)) := by
  ext : 1; apply Over.OverMorphism.ext
  let f : H →ₐ[R] K :=
    ((Bialgebra.unitBialgHom R K).comp (Bialgebra.counitBialgHom R H)).toAlgHom
  have hL : ((hopfSpec (CommRingCat.of R)).map
      (_root_.CommHopfAlgCat.ofHom
        ((Bialgebra.unitBialgHom R K).comp (Bialgebra.counitBialgHom R H))).op).hom.hom.left =
      eqToHom (hopfSpec_obj_X_left R K) ≫ Spec.map (CommRingCat.ofHom f.toRingHom) ≫
        eqToHom (hopfSpec_obj_X_left R H).symm :=
    (conj_eqToHom_iff_heq _ _ (hopfSpec_obj_X_left R K) (hopfSpec_obj_X_left R H)).2
      (heq_of_eq (algSpec_map_left_ofAlgHom R f))
  have h0 : ((0 : (hopfSpec (CommRingCat.of R)).obj (op K) ⟶
      (hopfSpec (CommRingCat.of R)).obj (op H)).hom.hom).left =
      ((hopfSpec (CommRingCat.of R)).obj (op K)).X.hom ≫
        η[((hopfSpec (CommRingCat.of R)).obj (op H)).X].left := rfl
  rw [hL, h0, hopfSpec_obj_X_hom R K, hopfSpec_obj_one_left R H, Category.assoc,
    ← Spec.map_comp_assoc]; rfl

private lemma flfEquiv_map_unit_comp_counit
    (H K : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    (flfEquiv R).functor.map
        (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
          ((Bialgebra.unitBialgHom R K).comp (Bialgebra.counitBialgHom R H))).op =
      zeroHom ((flfEquiv R).functor.obj (op K)) ((flfEquiv R).functor.obj (op H)) := by
  apply (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).map_injective
  have hzeroR : (forgetToGrp R).map
      (zeroHom ((flfEquiv R).functor.obj (op K)) ((flfEquiv R).functor.obj (op H))) = 0 :=
    forgetToGrp_map_zeroHom _ _
  rw [hzeroR]
  let α := flfCompιIso R
  let u : H ⟶ K := FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
    ((Bialgebra.unitBialgHom R K).comp (Bialgebra.counitBialgHom R H))
  have hnat : (forgetToGrp R).map ((flfEquiv R).functor.map u.op) ≫ α.hom.app (op H) =
      α.hom.app (op K) ≫ (hopfSpec (CommRingCat.of R)).map
        (_root_.CommHopfAlgCat.ofHom
          ((Bialgebra.unitBialgHom R K).comp (Bialgebra.counitBialgHom R H))).op :=
    α.hom.naturality u.op
  rw [hopfSpec_map_unit_comp_counit H.obj K.obj, comp_zero] at hnat
  exact (cancel_mono (α.hom.app (op H))).mp (by rw [hnat, zero_comp])

private lemma morphismProperty_flfEquiv_map (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {H K : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R} (f : H ⟶ K)
    (hf : P (Spec.map (CommRingCat.ofHom f.hom.hom.toAlgHom.toRingHom))) :
    P ((forgetToGrp R).map ((flfEquiv R).functor.map f.op)).hom.hom.left := by
  let α := flfCompιIso R
  have hnat : ((forgetToGrp R).map ((flfEquiv R).functor.map f.op)).hom.hom.left ≫
      (α.hom.app (op H)).hom.hom.left =
      (α.hom.app (op K)).hom.hom.left ≫
      ((hopfSpec (CommRingCat.of R)).map f.hom.op).hom.hom.left :=
    congrArg (fun m ↦ m.hom.hom.left) (α.hom.naturality f.op)
  have hspec : ((hopfSpec (CommRingCat.of R)).map f.hom.op).hom.hom.left =
      Spec.map (CommRingCat.ofHom f.hom.hom.toAlgHom.toRingHom) :=
    algSpec_map_left_ofAlgHom R f.hom.hom.toAlgHom
  have hK : IsIso (α.hom.app (op K)).hom.hom.left :=
    Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) (α.hom.app (op K))
  have hH : IsIso (α.hom.app (op H)).hom.hom.left :=
    Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) (α.hom.app (op H))
  exact (P.cancel_right_of_respectsIso _ (α.hom.app (op H)).hom.hom.left).mp <| by
    rw [hnat, hspec]; exact (P.cancel_left_of_respectsIso _ _).mpr hf

private theorem isShortExact_flfEquiv_map
    {HQ HG HK : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R}
    {p : HQ ⟶ HG} {i : HG ⟶ HK} (h : CommHopfAlgCat.IsShortExact p.hom i.hom) :
    IsShortExact ((flfEquiv R).functor.map i.op) ((flfEquiv R).functor.map p.op) := by
  have hcomp_hopf : p ≫ i = FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
      ((Bialgebra.unitBialgHom R HK).comp (Bialgebra.counitBialgHom R HQ)) :=
    FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
      (congrArg (fun m : HQ.obj ⟶ HK.obj ↦ m.hom) h.comp_eq_unit_comp_counit)
  have hcomp : (flfEquiv R).functor.map i.op ≫ (flfEquiv R).functor.map p.op =
      zeroHom ((flfEquiv R).functor.obj (op HK)) ((flfEquiv R).functor.obj (op HQ)) := by
    rw [← (flfEquiv R).functor.map_comp, ← op_comp, hcomp_hopf]
    exact flfEquiv_map_unit_comp_counit HQ HK
  have hff_spec := (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom p.hom.hom.toAlgHom.toRingHom)).mpr h.faithfullyFlat
  refine ⟨hcomp,
    morphismProperty_flfEquiv_map (@IsClosedImmersion) i
      (IsClosedImmersion.spec_of_surjective _ h.surjective),
    morphismProperty_flfEquiv_map (@Flat) p hff_spec.1,
    morphismProperty_flfEquiv_map (@Surjective) p hff_spec.2, ?_⟩
  intro W u hu
  let HW : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R := ((flfEquiv R).inverse.obj W).unop
  let eW : (flfEquiv R).functor.obj (op HW) ≅ W := (flfEquiv R).counitIso.app W
  let u' := eW.hom ≫ u
  let uHopf : HG ⟶ HW := ((flfEquiv R).functor.preimage u').unop
  have huHopf : (flfEquiv R).functor.map uHopf.op = u' := by simp [uHopf]
  have hpu_zero : (flfEquiv R).functor.map (p ≫ uHopf).op =
      (flfEquiv R).functor.map
        (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
          ((Bialgebra.unitBialgHom R HW).comp (Bialgebra.counitBialgHom R HQ))).op := by
    rw [op_comp, Functor.map_comp, huHopf, flfEquiv_map_unit_comp_counit, Category.assoc, hu,
      comp_zeroHom]
  have hpu_eq : p.hom ≫ uHopf.hom =
      _root_.CommHopfAlgCat.ofHom
        ((Bialgebra.unitBialgHom R HW).comp (Bialgebra.counitBialgHom R HQ)) :=
    congrArg (forget₂ (FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R)
      (_root_.CommHopfAlgCat.{u} R)).map
      (Quiver.Hom.op_inj ((flfEquiv R).functor.map_injective hpu_zero))
  let lQuot := CommHopfAlgCat.liftQuotient (CommHopfAlgCat.kernelHopfIdeal p.hom) uHopf.hom
    ((CommHopfAlgCat.comp_eq_unit_comp_counit_iff p.hom uHopf.hom).mp hpu_eq)
  let lHopf : HK ⟶ HW := ObjectProperty.homMk (h.kernelIso.inv ≫ lQuot)
  have hil : i ≫ lHopf = uHopf := by
    apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
    have h1 : i.hom ≫ (h.kernelIso.inv ≫ lQuot) = uHopf.hom := by
      rw [← Category.assoc, h.comp_kernelIso_inv]
      exact CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _
    exact congrArg (fun m : HG.obj ⟶ HW.obj ↦ m.hom) h1
  let l : W ⟶ (flfEquiv R).functor.obj (op HK) := eW.inv ≫ (flfEquiv R).functor.map lHopf.op
  have hl : l ≫ (flfEquiv R).functor.map i.op = u := by
    rw [Category.assoc, ← (flfEquiv R).functor.map_comp, ← op_comp, hil, huHopf]; simp [u']
  have hmono_i : Mono ((flfEquiv R).functor.map i.op) := by
    have : Epi i := ⟨fun {Z} f₁ f₂ hf ↦ FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext <| by
      ext x; obtain ⟨y, rfl⟩ := h.surjective x; exact congrArg (fun m : HG ⟶ Z ↦ m.hom.hom y) hf⟩
    exact (flfEquiv R).functor.map_mono i.op
  exact ⟨l, hl, fun l' hl' ↦ (cancel_mono ((flfEquiv R).functor.map i.op)).mp (hl'.trans hl.symm)⟩

open scoped CategoryTheory.Obj CategoryTheory.MonObj in
private lemma hopfSpec_nsmul_eq_convPow (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R)
    (k : ℕ) (f : H ⟶ H)
    (hf : WithConv.toConv f.hom.hom.toAlgHom = (WithConv.toConv (AlgHom.id R H)) ^ k) :
    (flfEquiv R).functor.map f.op = mulBy ((flfEquiv R).functor.obj (op H)) k := by
  apply toCommGrp_map_injective; ext : 1
  rw [toCommGrp_map_mulBy, CommGrp.nsmul_hom_hom_hom, toCommGrp_map_hom_hom_hom]
  let α := flfCompιIso R
  let αH := (α.hom.app (op H)).hom.hom
  have : Mono αH := Functor.map_mono (Grp.forget _) (α.hom.app (op H))
  apply (cancel_mono αH).mp
  have hnat : ((forgetToGrp R).map ((flfEquiv R).functor.map f.op)).hom.hom ≫ αH =
      αH ≫ ((hopfSpec (CommRingCat.of R)).map f.hom.op).hom.hom :=
    congrArg (fun m ↦ m.hom.hom) (α.hom.naturality f.op)
  rw [hnat]
  have hmon : CategoryTheory.IsMonHom αH := (α.hom.app (op H)).hom.isMonHom_hom
  let idL : ((forgetToGrp R).obj ((flfEquiv R).functor.obj (op H))).X ⟶ _ := 𝟙 _
  let idR : ((hopfSpec (CommRingCat.of R)).obj (op H.obj)).X ⟶ _ := 𝟙 _
  have hpow : ∀ n : ℕ, (idL ^ n) ≫ αH = αH ≫ (idR ^ n) := fun n ↦ by
    induction n with
    | zero => rw [pow_zero, pow_zero, MonObj.one_comp, MonObj.comp_one]
    | succ n ih =>
      calc (idL ^ (n + 1)) ≫ αH = ((idL ^ n) ≫ αH) * (idL ≫ αH) := by
              rw [pow_succ, MonObj.mul_comp]
        _ = (αH ≫ idR ^ n) * (αH ≫ idR) := by
              rw [ih, show idL ≫ αH = αH from Category.id_comp αH,
                show αH ≫ idR = αH from Category.comp_id αH]
        _ = αH ≫ idR ^ (n + 1) := by rw [← MonObj.comp_mul, ← pow_succ]
  change αH ≫ ((hopfSpec (CommRingCat.of R)).map f.hom.op).hom.hom = (idL ^ k) ≫ αH
  rw [hpow k]; congr 1
  have hspec_f : ((hopfSpec (CommRingCat.of R)).map f.hom.op).hom.hom =
      AlgebraicGeometry.Spec.mapMulEquiv (WithConv.toConv f.hom.hom.toAlgHom) := by
    apply Over.OverMorphism.ext; rw [CommHopfAlgCat.mapMulEquiv_left]
    exact algSpec_map_left_ofAlgHom R f.hom.hom.toAlgHom
  have hspec_id : idR = AlgebraicGeometry.Spec.mapMulEquiv (WithConv.toConv (AlgHom.id R H)) := by
    apply Over.OverMorphism.ext; rw [CommHopfAlgCat.mapMulEquiv_left]
    change 𝟙 (Spec (CommRingCat.of H.obj)) = Spec.map (𝟙 (CommRingCat.of H.obj)); simp
  rw [hspec_f, hspec_id, hf, map_pow]; rfl

private lemma flfEquiv_obj_finrank (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R)
    (x : Spec (CommRingCat.of R)) [Module.Free R H] :
    ((flfEquiv R).functor.obj (op H)).obj.obj.X.hom.finrank x = Module.finrank R H := by
  let α := flfCompιIso R
  have hcomp : (α.hom.app (op H)).hom.hom.left ≫
      ((hopfSpec (CommRingCat.of R)).obj (op H.obj)).X.hom =
      ((flfEquiv R).functor.obj (op H)).obj.obj.X.hom := Over.w (α.hom.app (op H)).hom.hom
  have hIso : IsIso (α.hom.app (op H)).hom.hom.left :=
    Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) (α.hom.app (op H))
  have hFl : Flat ((hopfSpec (CommRingCat.of R)).obj (op H.obj)).X.hom :=
    (MorphismProperty.cancel_left_of_respectsIso (@Flat) (α.hom.app (op H)).hom.hom.left _).mp
      (by rw [hcomp]; infer_instance)
  have hFi : IsFinite ((hopfSpec (CommRingCat.of R)).obj (op H.obj)).X.hom :=
    (MorphismProperty.cancel_left_of_respectsIso (@IsFinite) (α.hom.app (op H)).hom.hom.left _).mp
      (by rw [hcomp]; infer_instance)
  rw [← hcomp, congrFun (@Scheme.Hom.finrank_comp_left_of_isIso _ _ _
    (α.hom.app (op H)).hom.hom.left ((hopfSpec (CommRingCat.of R)).obj (op H.obj)).X.hom
    hIso hFl hFi) x, finrank_hopfSpec R H.obj x]
  change Module.rankAtStalk (R := R) H x = _
  rw [Module.rankAtStalk_eq_finrank_of_free]; rfl

end HopfBridge

section HondaBTGroup

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (h : ℕ+)

private lemma hondaInclHopf_zero (n : ℕ) :
    FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom (hondaInclBialgHom R p h n 0) =
      𝟙 (hondaHopfObj R p h n) := by
  apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  apply FormalGroupTrunc.algHom_ext
  exact hondaInclBialgHom_gen R p h n 0

private lemma hondaInclHopf_succ (n m : ℕ) :
    FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom (hondaInclBialgHom R p h n (m + 1)) =
      FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom (hondaInclBialgHom R p h (n + m) 1) ≫
        FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom (hondaInclBialgHom R p h n m) := by
  apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  apply FormalGroupTrunc.algHom_ext
  rw [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp]
  change hondaInclBialgHom R p h n (m + 1)
      (FormalGroupTrunc.gen _ p ((n + (m + 1)) * (h : ℕ))) =
    (hondaInclBialgHom R p h n m).comp (hondaInclBialgHom R p h (n + m) 1)
      (FormalGroupTrunc.gen _ p (((n + m) + 1) * (h : ℕ)))
  rw [BialgHom.comp_apply, hondaInclBialgHom_gen, hondaInclBialgHom_gen, hondaInclBialgHom_gen]

private lemma inclAdd_hondaIncl (n m : ℕ) :
    inclAdd (fun k ↦ (flfEquiv R).functor.map
        (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom (hondaInclBialgHom R p h k 1)).op) n m =
      (flfEquiv R).functor.map
        (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom (hondaInclBialgHom R p h n m)).op := by
  induction m with
  | zero => rw [inclAdd_zero, hondaInclHopf_zero]; exact ((flfEquiv R).functor.map_id _).symm
  | succ m ih =>
    rw [inclAdd_succ, ih, ← Functor.map_comp, ← op_comp, ← hondaInclHopf_succ]

private lemma hondaHopf_eqToHom_gen {a b : ℕ} (hab : a = b) :
    FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (eqToHom (congrArg (hondaHopfObj R p h) hab))
        (FormalGroupTrunc.gen (FormalGroup.hondaFormalGroup p h R) p (a * (h : ℕ))) =
      FormalGroupTrunc.gen (FormalGroup.hondaFormalGroup p h R) p (b * (h : ℕ)) := by
  cases hab; rfl

private lemma flfEquiv_map_eqToHom {a b : ℕ} (hab : a = b) :
    eqToHom (congrArg (fun k ↦ (flfEquiv R).functor.obj (op (hondaHopfObj R p h k))) hab) =
      (flfEquiv R).functor.map (eqToHom (congrArg (hondaHopfObj R p h) hab.symm)).op := by
  cases hab; simp

/-- The connected 1-dimensional **Honda Barsotti-Tate group** `hondaBT R p h` of height `h` over
any commutative ring `R` of prime characteristic `p`, whose level `n` is
`Spec (R[X] / (X ^ (p ^ (n * h))))` with group law induced by Honda's canonical height-`h` formal
group law `FormalGroup.hondaFormalGroup p h R`. -/
noncomputable def hondaBT : BarsottiTateGroup R p (h : ℕ) where
  level n := (flfEquiv R).functor.obj (op (hondaHopfObj R p h n))
  incl n := (flfEquiv R).functor.map
    (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom (hondaInclBialgHom R p h n 1)).op
  proj n m := (flfEquiv R).functor.map
    (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom (hondaProjBialgHom R p h n m)).op
  order_eq n x := by
    have : Nontrivial R := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
    rw [flfEquiv_obj_finrank]
    exact FormalGroupTrunc.finrank_eq _ p (n * (h : ℕ))
  proj_comp_inclAdd n m := by
    rw [inclAdd_hondaIncl, flfEquiv_map_eqToHom R p h (Nat.add_comm m n), ← Functor.map_comp,
      ← Functor.map_comp, ← op_comp, ← op_comp]
    apply hopfSpec_nsmul_eq_convPow
    apply WithConv.ofConv_injective
    apply FormalGroupTrunc.algHom_ext
    rw [WithConv.ofConv_toConv, FormalGroupTrunc.convPow_id_gen_evalPS]
    change hondaProjBialgHom R p h n m
        (hondaInclBialgHom R p h m n
          (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
            (eqToHom (congrArg (hondaHopfObj R p h) (Nat.add_comm n m)))
            (FormalGroupTrunc.gen _ p ((n + m) * (h : ℕ))))) = _
    rw [hondaHopf_eqToHom_gen R p h (Nat.add_comm n m), hondaInclBialgHom_gen,
      hondaProjBialgHom_gen]
  exact_seq n m := by
    rw [inclAdd_hondaIncl]
    exact isShortExact_flfEquiv_map (hondaHopf_isShortExact R p h n m)

private lemma hondaBT_level_eq (n : ℕ) :
    (hondaBT R p h).level n = (flfEquiv R).functor.obj (op (hondaHopfObj R p h n)) := rfl

/-- Level `n` of `hondaBT R p h` has fiberwise rank `p ^ (n * h)`. -/
@[simp] theorem hondaBT_level_finrank (n : ℕ) (x : Spec (CommRingCat.of R)) :
    ((hondaBT R p h).level n).obj.obj.X.hom.finrank x = p ^ (n * (h : ℕ)) :=
  (hondaBT R p h).order_eq n x

/-- Canonical Hopf-algebra isomorphism identifying the coordinate Hopf algebra of
`(hondaBT R p h).level n` with `FormalGroupTrunc (FormalGroup.hondaFormalGroup p h R) p (n * h)`. -/
noncomputable def hondaBTLevelHopfIso (n : ℕ) :
    coordinateHopfAlgebra R ((hondaBT R p h).level n) ≅
      FormalGroupTrunc.hopfObj (FormalGroup.hondaFormalGroup p h R) p (n * (h : ℕ)) :=
  eqToIso (congrArg (coordinateHopfAlgebra R) (hondaBT_level_eq R p h n)) ≪≫
    (((flfEquiv R).unitIso.app
      (op (FormalGroupTrunc.hopfObj (FormalGroup.hondaFormalGroup p h R) p (n * (h : ℕ))))).unop)

private noncomputable def bialgIsoToAlgEquiv {H K : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R}
    (e : H ≅ K) : H ≃ₐ[R] K :=
  AlgEquiv.ofAlgHom
    (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom e.hom).toAlgHom
    (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom e.inv).toAlgHom
    (by
      ext x
      have h1 := congrArg (fun m ↦ FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom m x)
        e.inv_hom_id
      rw [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp,
        FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_id] at h1
      exact h1)
    (by
      ext x
      have h1 := congrArg (fun m ↦ FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom m x)
        e.hom_inv_id
      rw [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp,
        FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_id] at h1
      exact h1)

/-- Canonical `R`-algebra equivalence identifying the coordinate ring of `(hondaBT R p h).level n`
with `AdjoinRoot (Polynomial.X ^ (p ^ (n * h)))`. -/
noncomputable def hondaBTLevelCoordEquiv (n : ℕ) :
    coordinateHopfAlgebra R ((hondaBT R p h).level n) ≃ₐ[R]
      AdjoinRoot (Polynomial.X ^ p ^ (n * (h : ℕ)) : R[X]) :=
  (bialgIsoToAlgEquiv R (hondaBTLevelHopfIso R p h n)).trans
    (FormalGroupTrunc.toAdjoinRootEquiv _ p (n * (h : ℕ)))

end HondaBTGroup

/-! ### Section 3: Connectedness, cotangent space, and non-étaleness -/

section StructuralProperties

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (h : ℕ+)

private lemma isLocalRing_formalGroupTrunc [IsLocalRing R] (F : FormalGroup R) (k : ℕ) :
    IsLocalRing (FormalGroupTrunc F p k) := by
  have : Nontrivial (FormalGroupTrunc F p k) := Bialgebra.nontrivial R
  refine IsLocalRing.of_nonunits_add fun a b ha hb ↦ ?_
  have hunit_iff : ∀ z : FormalGroupTrunc F p k,
      IsUnit z ↔ IsUnit (Coalgebra.counit (R := R) z) := fun z ↦ by
    constructor
    · intro hz; exact hz.map (Bialgebra.counitAlgHom R (FormalGroupTrunc F p k)).toRingHom
    · intro hz
      have hker : z - algebraMap R (FormalGroupTrunc F p k) (Coalgebra.counit (R := R) z) ∈
          RingHom.ker (Bialgebra.counitAlgHom R (FormalGroupTrunc F p k)).toRingHom := by
        rw [RingHom.mem_ker, map_sub]
        change Coalgebra.counit (R := R) z -
            Coalgebra.counit (R := R) (algebraMap R (FormalGroupTrunc F p k)
              (Coalgebra.counit (R := R) z)) = 0
        rw [Bialgebra.counit_algebraMap, sub_self]
      rw [FormalGroupTrunc.ker_counit_eq_span_gen, Ideal.mem_span_singleton] at hker
      obtain ⟨w, hw⟩ := hker
      rw [eq_add_of_sub_eq' hw]
      have hnil : IsNilpotent (FormalGroupTrunc.gen F p k * w) :=
        ⟨p ^ k, by rw [mul_pow, FormalGroupTrunc.gen_pow_eq_zero, zero_mul]⟩
      exact hnil.isUnit_add_left_of_commute (hz.map (algebraMap R (FormalGroupTrunc F p k)))
        (Commute.all _ _)
  rw [mem_nonunits_iff, hunit_iff] at ha hb ⊢
  rw [map_add]; exact IsLocalRing.nonunits_add ha hb

/-- Over any local ring `R` of characteristic `p`, the coordinate ring of every level `n` of
`hondaBT R p h` is local (in particular `hondaBT R p h` is connected). -/
theorem hondaBT_level_isLocalRing [IsLocalRing R] (n : ℕ) :
    IsLocalRing (coordinateHopfAlgebra R ((hondaBT R p h).level n)) := by
  have : IsLocalRing (hondaTrunc R p h n) :=
    isLocalRing_formalGroupTrunc R p (FormalGroup.hondaFormalGroup p h R) (n * (h : ℕ))
  exact (bialgIsoToAlgEquiv R (hondaBTLevelHopfIso R p h n)).toRingEquiv.symm.isLocalRing

/-- Over any local ring `R` of characteristic `p`, the coordinate ring of `(hondaBT R p h).level 1`
is a local ring. -/
theorem hondaBT_level_one_isLocalRing [IsLocalRing R] :
    IsLocalRing (coordinateHopfAlgebra R ((hondaBT R p h).level 1)) :=
  hondaBT_level_isLocalRing R p h 1

private noncomputable def formalGroupTruncCotangentEquiv (F : FormalGroup R) {k : ℕ}
    (hk : 2 ≤ p ^ k) :
    (RingHom.ker (Bialgebra.counitAlgHom R (FormalGroupTrunc F p k)).toRingHom).Cotangent ≃ₗ[R]
      R := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  set I := RingHom.ker (Bialgebra.counitAlgHom R (FormalGroupTrunc F p k)).toRingHom
  have h1lt : 1 < p ^ k := by omega
  let coord1 : I →ₗ[R] R :=
    { toFun := fun z ↦ (FormalGroupTrunc.basis F p k).repr z.1 ⟨1, h1lt⟩
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have hcoord1_mul : ∀ a b : I, coord1 (a * b) = 0 := fun a b ↦ by
    have ha : a.1 ∈ Ideal.span {FormalGroupTrunc.gen F p k} := by
      rw [← FormalGroupTrunc.ker_counit_eq_span_gen]; exact a.2
    have hb : b.1 ∈ Ideal.span {FormalGroupTrunc.gen F p k} := by
      rw [← FormalGroupTrunc.ker_counit_eq_span_gen]; exact b.2
    obtain ⟨wa, hwa⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨wb, hwb⟩ := Ideal.mem_span_singleton.mp hb
    have hmul : (a * b : I).1 = FormalGroupTrunc.gen F p k ^ 2 * (wa * wb) := by
      change a.1 * b.1 = _; rw [hwa, hwb, sq]; ring
    change (FormalGroupTrunc.basis F p k).repr (a * b : I).1 ⟨1, h1lt⟩ = 0
    rw [hmul]; exact coord_mul_gen_pow_eq_zero (by omega : 1 < 2) h1lt (wa * wb)
  let toR : I.Cotangent →ₗ[R] R := Ideal.Cotangent.lift coord1 hcoord1_mul
  have hxmem : FormalGroupTrunc.gen F p k ∈ I := by
    rw [RingHom.mem_ker]
    change Coalgebra.counit (R := R) (FormalGroupTrunc.gen F p k) = 0
    exact FormalGroupTrunc.counit_gen F p k
  let fromR : R →ₗ[R] I.Cotangent :=
    LinearMap.toSpanSingleton R I.Cotangent (I.toCotangent ⟨FormalGroupTrunc.gen F p k, hxmem⟩)
  refine LinearEquiv.ofLinearMap toR fromR ?_ ?_
  · ext
    simp only [LinearMap.comp_apply, LinearMap.id_apply, fromR, LinearMap.toSpanSingleton_apply,
      one_smul, toR, Ideal.Cotangent.lift_toCotangent]
    change (FormalGroupTrunc.basis F p k).repr (FormalGroupTrunc.gen F p k) ⟨1, h1lt⟩ = 1
    have hx : FormalGroupTrunc.gen F p k = FormalGroupTrunc.basis F p k ⟨1, h1lt⟩ := by
      rw [FormalGroupTrunc.basis_apply, pow_one]
    rw [hx, Module.Basis.repr_self, Finsupp.single_eq_same]
  · apply LinearMap.ext; intro m
    obtain ⟨⟨z, hz⟩, rfl⟩ := I.toCotangent_surjective m
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toR, Ideal.Cotangent.lift_toCotangent,
      fromR, LinearMap.toSpanSingleton_apply]
    have hz_span : z ∈ Ideal.span {FormalGroupTrunc.gen F p k} := by
      rw [← FormalGroupTrunc.ker_counit_eq_span_gen]; exact hz
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hz_span
    let c := Coalgebra.counit (R := R) w
    have hw_ker : w - algebraMap R (FormalGroupTrunc F p k) c ∈ I := by
      rw [RingHom.mem_ker, map_sub]
      change Coalgebra.counit (R := R) w -
          Coalgebra.counit (R := R) (algebraMap R (FormalGroupTrunc F p k) c) = 0
      rw [Bialgebra.counit_algebraMap, sub_self]
    have hw_span : w - algebraMap R _ c ∈ Ideal.span {FormalGroupTrunc.gen F p k} := by
      rw [← FormalGroupTrunc.ker_counit_eq_span_gen]; exact hw_ker
    obtain ⟨w', hw'⟩ := Ideal.mem_span_singleton.mp hw_span
    have hzeq : z = c • FormalGroupTrunc.gen F p k + FormalGroupTrunc.gen F p k ^ 2 * w' := by
      have hw_eq : w = algebraMap R _ c + FormalGroupTrunc.gen F p k * w' := eq_add_of_sub_eq' hw'
      rw [hw, hw_eq, mul_add, Algebra.smul_def, sq]; ring
    have hc1 : coord1 ⟨z, hz⟩ = c := by
      change (FormalGroupTrunc.basis F p k).repr z ⟨1, h1lt⟩ = c
      rw [hzeq, map_add, Finsupp.add_apply, map_smul, Finsupp.smul_apply,
        coord_mul_gen_pow_eq_zero (by omega : 1 < 2) h1lt w', add_zero]
      have hx : FormalGroupTrunc.gen F p k = FormalGroupTrunc.basis F p k ⟨1, h1lt⟩ := by
        rw [FormalGroupTrunc.basis_apply, pow_one]
      rw [hx, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    have hsmul : c • I.toCotangent ⟨FormalGroupTrunc.gen F p k, hxmem⟩ =
        I.toCotangent ⟨c • FormalGroupTrunc.gen F p k,
          by rw [Algebra.smul_def]; exact I.mul_mem_left _ hxmem⟩ := by
      rw [← algebraMap_smul (FormalGroupTrunc F p k) c, ← map_smul]
      congr 1; exact Subtype.ext (Algebra.smul_def c _).symm
    rw [hc1, hsmul, Ideal.toCotangent_eq]
    have hdiff : (c • FormalGroupTrunc.gen F p k : FormalGroupTrunc F p k) - z =
        -(FormalGroupTrunc.gen F p k ^ 2 * w') := by rw [hzeq]; ring
    change (c • FormalGroupTrunc.gen F p k : FormalGroupTrunc F p k) - z ∈ I ^ 2
    rw [hdiff]; apply Submodule.neg_mem; rw [sq, sq, mul_assoc]
    exact Ideal.mul_mem_mul hxmem (I.mul_mem_right w' hxmem)

/-- The cotangent space `I / I^2` of the augmentation ideal `I` of `(hondaBT R p h).level 1` is
canonically isomorphic to `R` (so `hondaBT R p h` has dimension `1`). -/
noncomputable def hondaBTLevelOneCotangentEquiv :
    (RingHom.ker (Bialgebra.counitAlgHom R
      (coordinateHopfAlgebra R ((hondaBT R p h).level 1))).toRingHom).Cotangent ≃ₗ[R] R := by
  let eIso := hondaBTLevelHopfIso R p h 1
  let eAlg : coordinateHopfAlgebra R ((hondaBT R p h).level 1) ≃ₐ[R] hondaTrunc R p h 1 :=
    bialgIsoToAlgEquiv R eIso
  let I₁ := RingHom.ker (Bialgebra.counitAlgHom R
    (coordinateHopfAlgebra R ((hondaBT R p h).level 1))).toRingHom
  let I₂ := RingHom.ker (Bialgebra.counitAlgHom R (hondaTrunc R p h 1)).toRingHom
  have hle1 : I₁ ≤ I₂.comap eAlg.toAlgHom := fun x hx ↦ by
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have hco := LinearMap.congr_fun
      (CoalgHom.counit_comp
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom eIso.hom).toCoalgHom) x
    exact hco.trans hx
  have hle2 : I₂ ≤ I₁.comap eAlg.symm.toAlgHom := fun x hx ↦ by
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have hco := LinearMap.congr_fun
      (CoalgHom.counit_comp
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom eIso.inv).toCoalgHom) x
    exact hco.trans hx
  let eCot : I₁.Cotangent ≃ₗ[R] I₂.Cotangent :=
    LinearEquiv.ofLinearMap
      (Ideal.mapCotangent I₁ I₂ eAlg.toAlgHom hle1)
      (Ideal.mapCotangent I₂ I₁ eAlg.symm.toAlgHom hle2)
      (by apply LinearMap.ext; intro m; obtain ⟨x, rfl⟩ := I₂.toCotangent_surjective m
          simp [Ideal.mapCotangent_toCotangent])
      (by apply LinearMap.ext; intro m; obtain ⟨x, rfl⟩ := I₁.toCotangent_surjective m
          simp [Ideal.mapCotangent_toCotangent])
  have h2le : 2 ≤ p ^ (1 * (h : ℕ)) := by
    rw [one_mul]; exact (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow h.ne_zero p)
  exact eCot.trans (formalGroupTruncCotangentEquiv R p (FormalGroup.hondaFormalGroup p h R) h2le)

/-- The cotangent space `I / I^2` of `(hondaBT R p h).level 1` has `R`-rank `1`. -/
theorem hondaBT_level_one_cotangent_rank :
    Module.finrank R
      (RingHom.ker (Bialgebra.counitAlgHom R
        (coordinateHopfAlgebra R ((hondaBT R p h).level 1))).toRingHom).Cotangent = 1 := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  rw [(hondaBTLevelOneCotangentEquiv R p h).finrank_eq, Module.finrank_self]

/-- Level `1` of `hondaBT R p h` is never étale over `Spec R` (as its coordinate ring has
nontrivial nilpotent augmentation ideal). -/
theorem hondaBT_not_etale : ¬ Etale ((hondaBT R p h).level 1).obj.obj.X.hom := by
  intro het
  let H := hondaHopfObj R p h 1
  let α := flfCompιIso R
  have hcomp : (α.hom.app (op H)).hom.hom.left ≫
      ((hopfSpec (CommRingCat.of R)).obj (op H.obj)).X.hom =
      ((hondaBT R p h).level 1).obj.obj.X.hom := Over.w (α.hom.app (op H)).hom.hom
  have hIso : IsIso (α.hom.app (op H)).hom.hom.left :=
    Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) (α.hom.app (op H))
  have het_hopf : Etale ((hopfSpec (CommRingCat.of R)).obj (op H.obj)).X.hom := by
    have h2 : inv (α.hom.app (op H)).hom.hom.left ≫ ((hondaBT R p h).level 1).obj.obj.X.hom =
        ((hopfSpec (CommRingCat.of R)).obj (op H.obj)).X.hom := by
      rw [← hcomp, IsIso.inv_hom_id_assoc]
    rw [← h2]
    exact @AlgebraicGeometry.Etale.etale_comp _ _ (inv (α.hom.app (op H)).hom.hom.left) _
      ((hondaBT R p h).level 1).obj.obj.X.hom inferInstance het
  have hFU_hopf : FormallyUnramified ((hopfSpec (CommRingCat.of R)).obj (op H.obj)).X.hom :=
    inferInstance
  have hFU_spec : FormallyUnramified
      (Spec.map (CommRingCat.ofHom (algebraMap R (hondaTrunc R p h 1)))) := by
    rwa [hopfSpec_obj_X_hom R H.obj] at hFU_hopf
  have hFU_alg : Algebra.FormallyUnramified R (hondaTrunc R p h 1) :=
    (RingHom.formallyUnramified_algebraMap).mp
      ((HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).mp hFU_spec)
  let x := FormalGroupTrunc.gen (FormalGroup.hondaFormalGroup p h R) p (1 * (h : ℕ))
  let I : Ideal (hondaTrunc R p h 1) := Ideal.span {x}
  have hInil : IsNilpotent I := by
    refine ⟨p ^ (1 * (h : ℕ)), ?_⟩
    rw [Ideal.span_singleton_pow, FormalGroupTrunc.gen_pow_eq_zero]
    exact Ideal.span_singleton_eq_bot.mpr rfl
  let g₁ : hondaTrunc R p h 1 →ₐ[R] hondaTrunc R p h 1 := AlgHom.id R _
  let g₂ : hondaTrunc R p h 1 →ₐ[R] hondaTrunc R p h 1 :=
    (Algebra.ofId R _).comp (Bialgebra.counitAlgHom R _)
  have hmod : (Ideal.Quotient.mkₐ R I).comp g₁ = (Ideal.Quotient.mkₐ R I).comp g₂ := by
    apply FormalGroupTrunc.algHom_ext
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, g₁, g₂, AlgHom.id_apply,
      Bialgebra.counitAlgHom_apply, FormalGroupTrunc.counit_gen, map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton _))
  have hx0 : x = 0 := by
    have hval := congrArg (fun φ : hondaTrunc R p h 1 →ₐ[R] hondaTrunc R p h 1 ↦ φ x)
      (Algebra.FormallyUnramified.lift_unique I hInil g₁ g₂ hmod)
    simpa [g₁, g₂, x] using hval
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  have h1lt : 1 < p ^ (1 * (h : ℕ)) := by
    rw [one_mul]; exact (Fact.out : p.Prime).one_lt.trans_le (Nat.le_self_pow h.ne_zero p)
  have hxne : x ≠ 0 := by
    change AdjoinRoot.mk (Polynomial.X ^ p ^ (1 * (h : ℕ)) : R[X]) Polynomial.X ≠ 0
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (Polynomial.monic_X_pow _)
      Polynomial.X_ne_zero (by simpa [Polynomial.natDegree_X_pow] using h1lt)
  exact hxne hx0

end StructuralProperties

end PaperLib.BarsottiTate
