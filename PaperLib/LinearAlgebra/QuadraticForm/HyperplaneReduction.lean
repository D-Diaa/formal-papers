module

public import PaperLib.LinearAlgebra.QuadraticForm.FiniteFieldBinary

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Hyperplane Reduction for Quadratic Forms over Finite Fields

Characteristic-free hyperplane reduction lemmas decomposing a quadratic form on `Fin (m + 1) → F`
via `snocDecompEquiv` into `(Q₀, L, c)` and analyzing all cases according to the radical of `Q₀`
and the restriction of `L` to `Q₀.radical`.

## Main declarations

- `QuadraticForm.isEvenSignedForm_of_isometryEquiv`: transporting `IsEvenSignedForm` across an
  isometry equivalence.
- `QuadraticForm.fibers_restrict_of_isEvenSignedForm`: extracting uniform signed fiber counts on
  a nondegenerate complement of the radical.
- `QuadraticForm.quadRank_snoc_zero_of_eq_zero`: rank-1 zero-locus evaluation for pure diagonal
  lifts `(0, 0, c)` (`c ≠ 0`).
- `QuadraticForm.quadRank_snoc_of_domRestrict_ne_zero`,
  `QuadraticForm.isEvenSignedForm_snoc_of_zero`,
  `QuadraticForm.quadRank_snoc_odd_of_domRestrict_ne_zero`,
  `QuadraticForm.isEvenSignedForm_snoc_of_domRestrict_ne_zero`: corank increase by `2` and
  fiber preservation when `L.domRestrict Q₀.radical ≠ 0`.
- `QuadraticForm.exists_ortho_snoc_complement_iso`, `QuadraticForm.exists_ortho_shift_even`,
  `QuadraticForm.quadRank_odd_prod_sq`, `QuadraticForm.isEvenSignedForm_prod_zero_right`:
  orthogonal reduction in the `L.domRestrict Q₀.radical = 0` case when `quadRank Q₀` is even.
- `QuadraticForm.exists_ortho_split_odd_hyperplane`, `QuadraticForm.fibers_odd_prod_binary`:
  orthogonal splitting and binary-tail fiber classification when `quadRank Q₀` is odd.
-/

public section

open Finset

namespace QuadraticForm

private lemma snoc_add_snoc {R : Type*} [AddCommMonoid R] {m : ℕ}
    (y₁ y₂ : Fin m → R) (z₁ z₂ : R) :
    (Fin.snoc y₁ z₁ : Fin (m + 1) → R) + Fin.snoc y₂ z₂ = Fin.snoc (y₁ + y₂) (z₁ + z₂) := by
  ext i; refine Fin.lastCases ?_ ?_ i <;> simp

/-- Transport `IsEvenSignedForm` across an isometry `Q.IsometryEquiv P`. -/
theorem isEvenSignedForm_of_isometryEquiv {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] {m j : ℕ} {τ : ℤ} {Q : QuadraticForm F (Fin m → F)}
    {P : QuadraticForm F V} (e : Q.IsometryEquiv P)
    (h1 : 1 ≤ j) (h2 : τ = 1 ∨ τ = -1) (hr : quadRank P = 2 * j)
    (hz : (Nat.card {v : V // P v = 0} : ℤ) = (Fintype.card F : ℤ) ^ (m - 1) +
      τ * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (m - j - 1))
    (hnz : ∀ a : F, a ≠ 0 → (Nat.card {v : V // P v = a} : ℤ) =
      (Fintype.card F : ℤ) ^ (m - 1) - τ * (Fintype.card F : ℤ) ^ (m - j - 1)) :
    IsEvenSignedForm τ j Q :=
  (isEvenSignedForm_iff τ j Q).mpr ⟨h1, h2, (quadRank_eq_of_isometryEquiv e).trans hr,
    by rw [natCard_fiber_congr e 0, hz], fun a ha ↦ by rw [natCard_fiber_congr e a, hnz a ha]⟩

/-- Extract uniform fiber cardinalities on `Q₁` from `IsEvenSignedForm τ j Q₀` and an orthogonal
isometry `Q₀.IsometryEquiv ((0 : QuadraticForm F W).prod Q₁)`. -/
theorem fibers_restrict_of_isEvenSignedForm {F W U : Type*} [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [AddCommGroup U] [Module F U] {m j : ℕ} {τ : ℤ}
    {Q₀ : QuadraticForm F (Fin m → F)} {Q₁ : QuadraticForm F U}
    (he : Q₀.IsometryEquiv ((0 : QuadraticForm F W).prod Q₁))
    (hdim : Module.finrank F W + 2 * j = m) (hQ₀ : IsEvenSignedForm τ j Q₀) :
    (Nat.card {u : U // Q₁ u = 0} : ℤ) = (Fintype.card F : ℤ) ^ (2 * j - 1) +
      τ * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (j - 1) ∧
      ∀ b : F, b ≠ 0 → (Nat.card {u : U // Q₁ u = b} : ℤ) =
        (Fintype.card F : ℤ) ^ (2 * j - 1) - τ * (Fintype.card F : ℤ) ^ (j - 1) := by
  obtain ⟨hj1, _, _, hz0, hnz0⟩ := (isEvenSignedForm_iff τ j Q₀).mp hQ₀
  have hq0 : (Fintype.card F : ℤ) ^ Module.finrank F W ≠ 0 :=
    pow_ne_zero _ (by have := Fintype.one_lt_card (α := F); omega)
  have hp1 : (Fintype.card F : ℤ) ^ Module.finrank F W *
      (Fintype.card F : ℤ) ^ (2 * j - 1) = (Fintype.card F : ℤ) ^ (m - 1) := by
    rw [← pow_add, show Module.finrank F W + (2 * j - 1) = m - 1 by omega]
  have hp2 : (Fintype.card F : ℤ) ^ Module.finrank F W *
      (Fintype.card F : ℤ) ^ (j - 1) = (Fintype.card F : ℤ) ^ (m - j - 1) := by
    rw [← pow_add, show Module.finrank F W + (j - 1) = m - j - 1 by omega]
  refine ⟨mul_left_cancel₀ hq0 ?_, fun b hb ↦ mul_left_cancel₀ hq0 ?_⟩
  · have hcon := congrArg (Nat.cast : ℕ → ℤ) (natCard_fiber_congr he 0)
    rw [natCard_fiber_zero_prod F] at hcon
    push_cast at hcon
    rw [← hcon, hz0, ← hp1, ← hp2]; ring
  · have hcon := congrArg (Nat.cast : ℕ → ℤ) (natCard_fiber_congr he b)
    rw [natCard_fiber_zero_prod F] at hcon
    push_cast at hcon
    rw [← hcon, hnz0 b hb, ← hp1, ← hp2]; ring

/-- Adding a nonzero pure quadratic term `c * z ^ 2` (`c ≠ 0`) to `Q₀ = 0` yields radical corank
`1` and zero-fiber count `|F| ^ m`. -/
theorem quadRank_snoc_zero_of_eq_zero {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {Q₀ : QuadraticForm F (Fin m → F)} (hQ₀ : Q₀ = 0) {c : F} (hc : c ≠ 0) :
    let Q := (snocDecompEquiv F m).symm (Q₀, 0, c)
    quadRank Q = 1 ∧ Nat.card {x : Fin (m + 1) → F // Q x = 0} = Fintype.card F ^ m := by
  intro Q
  subst hQ₀
  let φ : (Fin (m + 1) → F) ≃ₗ[F] (Fin m → F) × F :=
    { toFun := fun x ↦ (Fin.init x, x (Fin.last m))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := fun x ↦ Fin.snoc_init_self x
      right_inv := fun _ ↦ Prod.ext (by simp) (by simp) }
  let P0 : QuadraticForm F ((Fin m → F) × F) :=
    (0 : QuadraticForm F (Fin m → F)).prod (c • QuadraticMap.sq)
  let e : Q.IsometryEquiv P0 :=
    { toLinearEquiv := φ
      map_app' := fun x ↦ by
        have hx := snocDecompEquiv_symm_apply_snoc (0 : QuadraticForm F (Fin m → F))
          (0 : (Fin m → F) →ₗ[F] F) c (Fin.init x) (x (Fin.last m))
        rw [Fin.snoc_init_self] at hx
        change 0 + c * (x (Fin.last m) * x (Fin.last m)) = Q x
        dsimp only [Q]; rw [hx]; simp [sq] }
  refine ⟨(quadRank_eq_of_isometryEquiv e).trans
    ((quadRank_zero_prod _).trans (quadRank_smul_sq hc)), ?_⟩
  rw [natCard_fiber_congr e 0, natCard_fiber_zero_prod F, Module.finrank_fin_fun,
    natCard_zero_smul_sq hc, mul_one]

/-- If `L` does not vanish on `Q₀.radical`, then extending `Q₀` by `(L, c)` increases the radical
corank by `2` and shifts every fiber cardinality by `(q - 1) * q ^ (m - 1)`. -/
theorem quadRank_snoc_of_domRestrict_ne_zero {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (Q₀ : QuadraticForm F (Fin m → F)) {L : (Fin m → F) →ₗ[F] F}
    (hL : L.domRestrict Q₀.radical ≠ 0) (c : F) :
    let Q := (snocDecompEquiv F m).symm (Q₀, L, c)
    quadRank Q = quadRank Q₀ + 2 ∧
      ∀ a : F, Nat.card {x : Fin (m + 1) → F // Q x = a} =
        Nat.card {y : Fin m → F // Q₀ y = a} + (Fintype.card F - 1) * Fintype.card F ^ (m - 1) := by
  classical
  intro Q
  have hex : ∃ w ∈ Q₀.radical, L w = 1 := by
    by_contra hnone; push Not at hnone
    apply hL; ext ⟨w, hw⟩; by_cases h0 : L w = 0
    · exact h0
    · exact False.elim (hnone ((L w)⁻¹ • w) (Q₀.radical.smul_mem _ hw)
        (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h0]))
  obtain ⟨w, hw_rad, hwL⟩ := hex
  have hQw : Q₀ w = 0 := (QuadraticMap.mem_radical_iff'.mp hw_rad).1
  have hQadd_w : ∀ y (t : F), Q₀ (y + t • w) = Q₀ y := fun y t ↦ by
    have hmem := Q₀.radical.smul_mem t hw_rad
    simpa [QuadraticMap.mem_radical_iff'.mp hmem, add_comm] using
      (QuadraticMap.mem_radical_iff'.mp hmem).2 y
  have hrad_iff : ∀ y z, Fin.snoc y z ∈ Q.radical ↔ z = 0 ∧ y ∈ Q₀.radical ∧ L y = 0 := by
    intro y z
    rw [QuadraticMap.mem_radical_iff']
    refine ⟨fun ⟨hQyz, hpol⟩ ↦ ?_, fun ⟨hz0, hyrad, hyL⟩ ↦ ?_⟩
    · have hz0 : z = 0 := by
        have hp := hpol (Fin.snoc w 0)
        rw [snoc_add_snoc, add_zero, snocDecompEquiv_symm_apply_snoc,
          snocDecompEquiv_symm_apply_snoc,
          show y + w = y + (1 : F) • w by simp, hQadd_w, map_add, one_smul, hwL, hQw, zero_add,
          mul_zero, zero_pow (by omega : 2 ≠ 0), mul_zero, add_zero] at hp
        rw [snocDecompEquiv_symm_apply_snoc] at hQyz
        linear_combination hp - hQyz
      subst hz0
      have hQyz' : Q₀ y = 0 := by simpa [Q, snocDecompEquiv_symm_apply_snoc] using hQyz
      have hyL : L y = 0 := by
        have hp := hpol (Fin.snoc (0 : Fin m → F) (1 : F))
        rw [snoc_add_snoc, add_zero, zero_add, snocDecompEquiv_symm_apply_snoc,
          snocDecompEquiv_symm_apply_snoc, mul_one, one_pow, mul_one, QuadraticMap.map_zero,
          map_zero, zero_mul, zero_add, zero_add] at hp
        linear_combination hp - hQyz'
      have hyrad : y ∈ Q₀.radical := by
        rw [QuadraticMap.mem_radical_iff']
        refine ⟨hQyz', fun y' ↦ ?_⟩
        have hp := hpol (Fin.snoc y' 0)
        rw [snoc_add_snoc, add_zero, snocDecompEquiv_symm_apply_snoc,
          snocDecompEquiv_symm_apply_snoc] at hp
        simpa using hp
      exact ⟨rfl, hyrad, hyL⟩
    · subst hz0
      refine ⟨by simpa [Q, snocDecompEquiv_symm_apply_snoc] using
          (QuadraticMap.mem_radical_iff'.mp hyrad).1, fun x ↦ ?_⟩
      have hL_add : L (y + Fin.init x) = L y + L (Fin.init x) := map_add L y (Fin.init x)
      conv_rhs => rw [← Fin.snoc_init_self x]
      rw [← Fin.snoc_init_self x, snoc_add_snoc, zero_add, snocDecompEquiv_symm_apply_snoc,
        snocDecompEquiv_symm_apply_snoc, hL_add, hyL, zero_add,
        (QuadraticMap.mem_radical_iff'.mp hyrad).2 (Fin.init x)]
      simp
  let Krad : Submodule F Q₀.radical := LinearMap.ker (L.domRestrict Q₀.radical)
  have hKrad_dim : Module.finrank F Krad + 1 = Module.finrank F Q₀.radical := by
    have hsurj : Function.Surjective (L.domRestrict Q₀.radical) := fun r ↦
      ⟨⟨r • w, Q₀.radical.smul_mem r hw_rad⟩, by simp [hwL]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker (L.domRestrict Q₀.radical)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, add_comm] at hrn
    exact hrn
  let ψ : Q.radical ≃ₗ[F] Krad :=
    { toFun := fun ⟨x, hx⟩ ↦
        let hx' := (hrad_iff (Fin.init x) (x (Fin.last m))).mp (by rwa [Fin.snoc_init_self])
        ⟨⟨Fin.init x, hx'.2.1⟩, hx'.2.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p ↦ ⟨Fin.snoc p.1.1 0, (hrad_iff p.1.1 0).mpr ⟨rfl, p.1.2, p.2⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        have hx' := (hrad_iff (Fin.init x) (x (Fin.last m))).mp (by rwa [Fin.snoc_init_self])
        change Fin.snoc (Fin.init x) 0 = x
        rw [← hx'.1, Fin.snoc_init_self]
      right_inv := fun ⟨⟨y, _⟩, _⟩ ↦ Subtype.ext <| Subtype.ext (by simp) }
  have hrank : quadRank Q = quadRank Q₀ + 2 := by
    have h1 := finrank_radical_add_quadRank Q
    have h0 := finrank_radical_add_quadRank Q₀
    rw [Module.finrank_fin_fun] at h1 h0
    rw [ψ.finrank_eq] at h1
    omega
  refine ⟨hrank, fun a ↦ ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  have hbij_tot : #(Finset.univ.filter fun x : Fin (m + 1) → F ↦ Q x = a) =
      #(Finset.univ.filter fun p : (Fin m → F) × F ↦ Q (Fin.snoc p.1 p.2) = a) := by
    refine Finset.card_bij (fun x _ ↦ (Fin.init x, x (Fin.last m)))
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [Fin.snoc_init_self] using (Finset.mem_filter.mp hx).2⟩)
      (fun x₁ _ x₂ _ h ↦ by
        rw [← Fin.snoc_init_self x₁, ← Fin.snoc_init_self x₂]
        exact congrArg₂ Fin.snoc (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2)
      (fun p hp ↦ ⟨Fin.snoc p.1 p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hp).2⟩, Prod.ext (by simp) (by simp)⟩)
  have hpart : #(Finset.univ.filter fun p : (Fin m → F) × F ↦ Q (Fin.snoc p.1 p.2) = a) =
      ∑ z : F, #(Finset.univ.filter fun y : Fin m → F ↦ Q (Fin.snoc y z) = a) := by
    have hbi : #(Finset.univ.filter fun p : (Fin m → F) × F ↦ Q (Fin.snoc p.1 p.2) = a) =
        ∑ z : F, #(Finset.univ.filter fun p : (Fin m → F) × F ↦
          p.2 = z ∧ Q (Fin.snoc p.1 z) = a) := by
      rw [← Finset.card_biUnion (fun z₁ _ z₂ _ hne ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1))]
      congr 1; ext ⟨y, z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h ↦ ⟨z, rfl, h⟩, fun ⟨z', hz', h⟩ ↦ by subst hz'; exact h⟩
    rw [hbi]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩)
      (fun p₁ h₁ p₂ h₂ h ↦ Prod.ext h
        ((Finset.mem_filter.mp h₁).2.1.trans (Finset.mem_filter.mp h₂).2.1.symm))
      (fun y hy ↦ ⟨(y, z), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hy).2⟩, rfl⟩)
  have hz0 : #(Finset.univ.filter fun y : Fin m → F ↦ Q (Fin.snoc y 0) = a) =
      #(Finset.univ.filter fun y : Fin m → F ↦ Q₀ y = a) := by
    congr 1; ext y; simp [Q, snocDecompEquiv_symm_apply_snoc]
  have hznz : ∀ z : F, z ≠ 0 →
      #(Finset.univ.filter fun y : Fin m → F ↦ Q (Fin.snoc y z) = a) =
        Fintype.card F ^ (m - 1) := fun z hz ↦ by
    let kerL := LinearMap.ker L
    have hsurjL : Function.Surjective L := fun r ↦ ⟨r • w, by simp [hwL]⟩
    have hdimK : Module.finrank F kerL + 1 = m := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      rw [LinearMap.range_eq_top.mpr hsurjL, finrank_top, Module.finrank_self,
        Module.finrank_fin_fun, add_comm] at hrn
      exact hrn
    let φL : (Fin m → F) ≃ₗ[F] kerL × F :=
      { toFun := fun y ↦ (⟨y - L y • w, by simp [kerL, hwL]⟩, L y)
        map_add' := fun y₁ y₂ ↦ by ext <;> simp [sub_add_sub_comm, add_smul]
        map_smul' := fun r y ↦ by ext <;> simp [smul_sub, smul_smul]
        invFun := fun p ↦ (p.1 : Fin m → F) + p.2 • w
        left_inv := fun y ↦ by dsimp only; rw [sub_add_cancel]
        right_inv := fun ⟨⟨k, hk⟩, t⟩ ↦ Prod.ext (Subtype.ext <| by
          change k + t • w - L (k + t • w) • w = k
          rw [map_add, LinearMap.mem_ker.mp hk, map_smul, hwL, smul_eq_mul, mul_one, zero_add,
            add_sub_cancel_right]) (by
          change L (k + t • w) = t
          rw [map_add, LinearMap.mem_ker.mp hk, map_smul, hwL, smul_eq_mul, mul_one, zero_add]) }
    have hbijK : #(Finset.univ.filter fun y : Fin m → F ↦ Q (Fin.snoc y z) = a) =
        #(Finset.univ.filter fun k : kerL ↦ True) := by
      refine Finset.card_bij (fun y _ ↦ (φL y).1) (fun _ _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, trivial⟩)
        (fun y₁ h₁ y₂ h₂ h ↦ φL.injective (Prod.ext h ?_))
        (fun k _ ↦ ?_)
      · have he1 : Q (Fin.snoc y₁ z) = a := (Finset.mem_filter.mp h₁).2
        have he2 : Q (Fin.snoc y₂ z) = a := (Finset.mem_filter.mp h₂).2
        have hy_eq : ∀ y : Fin m → F, Q (Fin.snoc y z) =
            Q₀ (φL y).1 + L y * z + c * z ^ 2 := fun y ↦ by
          rw [snocDecompEquiv_symm_apply_snoc]
          have hQy : Q₀ y = Q₀ (φL y).1 := by
            conv_lhs => rw [(sub_add_cancel y (L y • w)).symm, hQadd_w]
            rfl
          rw [hQy]
        rw [hy_eq y₁, h] at he1; rw [hy_eq y₂] at he2
        have hmul : (L y₁ - L y₂) * z = 0 := by linear_combination he1 - he2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hz)
      · let t : F := (a - Q₀ (k : Fin m → F) - c * z ^ 2) * z⁻¹
        refine ⟨(k : Fin m → F) + t • w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [snocDecompEquiv_symm_apply_snoc, hQadd_w, map_add,
            LinearMap.mem_ker.mp k.2, map_smul, hwL, smul_eq_mul, mul_one, zero_add]
          dsimp only [t]; rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]; ring
        · ext i; simp [φL, LinearMap.mem_ker.mp k.2, hwL]
    rw [hbijK, Finset.filter_true, Finset.card_univ, ← Nat.card_eq_fintype_card (α := kerL),
      natCard_eq_card_pow_finrank F kerL, show Module.finrank F kerL = m - 1 by omega]
  rw [hbij_tot, hpart, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)), hz0,
    Finset.sum_congr rfl fun z hz ↦ hznz z (Finset.mem_erase.mp hz).1,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    smul_eq_mul]

/-- Extending `Q₀ = 0` by `(L, c)` with `L ≠ 0` yields `IsEvenSignedForm 1 1`. -/
theorem isEvenSignedForm_snoc_of_zero {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {Q₀ : QuadraticForm F (Fin m → F)} (hQ₀ : Q₀ = 0) {L : (Fin m → F) →ₗ[F] F}
    (hL : L ≠ 0) (c : F) :
    IsEvenSignedForm 1 1 ((snocDecompEquiv F m).symm (Q₀, L, c)) := by
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    subst hm'
    have : Subsingleton (Fin 0 → F) := inferInstance
    exact hL (LinearMap.ext fun y ↦ by rw [Subsingleton.elim y 0, map_zero]; rfl)
  subst hQ₀
  have hrad_top : (0 : QuadraticForm F (Fin m → F)).radical = ⊤ := by
    ext x; simp [QuadraticMap.mem_radical_iff']
  have hLrad : L.domRestrict (0 : QuadraticForm F (Fin m → F)).radical ≠ 0 := fun h0 ↦
    hL <| LinearMap.ext fun y ↦ congrArg (fun f ↦ f ⟨y, hrad_top ▸ Submodule.mem_top⟩) h0
  obtain ⟨hr, hfib⟩ := quadRank_snoc_of_domRestrict_ne_zero 0 hLrad c
  rw [quadRank_zero, zero_add] at hr
  have hz0 : Nat.card {y : Fin m → F // (0 : QuadraticForm F (Fin m → F)) y = 0} =
      Fintype.card F ^ m := by
    have : ∀ y : Fin m → F, (0 : QuadraticForm F (Fin m → F)) y = 0 := fun _ ↦ rfl
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv this), natCard_eq_card_pow_finrank F (Fin m → F),
      Module.finrank_fin_fun]
  have hnz0 : ∀ a : F, a ≠ 0 →
      Nat.card {y : Fin m → F // (0 : QuadraticForm F (Fin m → F)) y = a} = 0 := fun a ha ↦ by
    have hempty : IsEmpty {y : Fin m → F // (0 : QuadraticForm F (Fin m → F)) y = a} :=
      ⟨fun ⟨_, hy⟩ ↦ ha hy.symm⟩
    exact Nat.card_eq_zero.mpr (Or.inl hempty)
  have hpow : (Fintype.card F : ℤ) * (Fintype.card F : ℤ) ^ (m - 1) =
      (Fintype.card F : ℤ) ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  refine (isEvenSignedForm_iff 1 1 ((snocDecompEquiv F m).symm (0, L, c))).mpr
    ⟨le_rfl, Or.inl rfl, hr, ?_, fun a ha ↦ ?_⟩
  · have hfa := congrArg (Nat.cast : ℕ → ℤ) (hfib 0)
    rw [hz0] at hfa; push_cast at hfa
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hfa
    rw [show m + 1 - 1 = m by omega]
    linear_combination hfa
  · have hfa := congrArg (Nat.cast : ℕ → ℤ) (hfib a)
    rw [hnz0 a ha, zero_add] at hfa; push_cast at hfa
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hfa
    rw [show m + 1 - 1 = m by omega]
    linear_combination hfa + hpow

/-- If `Q₀` has odd radical corank `2 * ℓ + 1` with midpoint zero count `q ^ (m - 1)` and
`L.domRestrict Q₀.radical ≠ 0`, then extending by `(L, c)` yields odd radical corank
`2 * (ℓ + 1) + 1` and midpoint zero count `q ^ m`. -/
theorem quadRank_snoc_odd_of_domRestrict_ne_zero {F : Type*} [Field F] [Fintype F] {m ℓ : ℕ}
    {Q₀ : QuadraticForm F (Fin m → F)} (hr₀ : quadRank Q₀ = 2 * ℓ + 1)
    (hz₀ : Nat.card {y : Fin m → F // Q₀ y = 0} = Fintype.card F ^ (m - 1))
    {L : (Fin m → F) →ₗ[F] F} (hL : L.domRestrict Q₀.radical ≠ 0) (c : F) :
    let Q := (snocDecompEquiv F m).symm (Q₀, L, c)
    quadRank Q = 2 * (ℓ + 1) + 1 ∧
      Nat.card {x : Fin (m + 1) → F // Q x = 0} = Fintype.card F ^ m := by
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    subst hm'
    have hle := quadRank_le_finrank Q₀
    rw [Module.finrank_fin_fun] at hle; omega
  obtain ⟨hr, hfib⟩ := quadRank_snoc_of_domRestrict_ne_zero Q₀ hL c
  refine ⟨by omega, ?_⟩
  rw [hfib 0, hz₀]
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  calc Fintype.card F ^ (m - 1) + (Fintype.card F - 1) * Fintype.card F ^ (m - 1)
      = (1 + (Fintype.card F - 1)) * Fintype.card F ^ (m - 1) := by ring
    _ = Fintype.card F * Fintype.card F ^ (m - 1) := by rw [Nat.add_sub_cancel' hq1]
    _ = Fintype.card F ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]

/-- If `IsEvenSignedForm τ j Q₀` and `L.domRestrict Q₀.radical ≠ 0`, then extending `Q₀` by
`(L, c)` yields `IsEvenSignedForm τ (j + 1)`. -/
theorem isEvenSignedForm_snoc_of_domRestrict_ne_zero {F : Type*} [Field F] [Fintype F]
    {m j : ℕ} {τ : ℤ} {Q₀ : QuadraticForm F (Fin m → F)} (hQ₀ : IsEvenSignedForm τ j Q₀)
    {L : (Fin m → F) →ₗ[F] F} (hL : L.domRestrict Q₀.radical ≠ 0) (c : F) :
    IsEvenSignedForm τ (j + 1) ((snocDecompEquiv F m).symm (Q₀, L, c)) := by
  obtain ⟨hj1, hτ, hr₀, hz₀, hnz₀⟩ := (isEvenSignedForm_iff τ j Q₀).mp hQ₀
  have hm_ge : 2 * j + 1 ≤ m := by
    have hsum := finrank_radical_add_quadRank Q₀
    rw [Module.finrank_fin_fun, hr₀] at hsum
    have hdim_pos : 0 < Module.finrank F Q₀.radical := by
      by_contra h0
      have hbot : Q₀.radical = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      exact hL <| LinearMap.ext fun ⟨w, hw⟩ ↦ by rw [hbot, Submodule.mem_bot] at hw; subst hw; simp
    omega
  have hm1 : 1 ≤ m := by omega
  have hpow : (Fintype.card F : ℤ) * (Fintype.card F : ℤ) ^ (m - 1) =
      (Fintype.card F : ℤ) ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm1]
  obtain ⟨hr, hfib⟩ := quadRank_snoc_of_domRestrict_ne_zero Q₀ hL c
  refine (isEvenSignedForm_iff τ (j + 1) _).mpr ⟨by omega, hτ, by omega, ?_, fun a ha ↦ ?_⟩
  · have hfa := congrArg (Nat.cast : ℕ → ℤ) (hfib 0)
    push_cast at hfa
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one, hz₀] at hfa
    rw [show m + 1 - 1 = m by omega, show m + 1 - (j + 1) - 1 = m - j - 1 by omega]
    linear_combination hfa + hpow
  · have hfa := congrArg (Nat.cast : ℕ → ℤ) (hfib a)
    push_cast at hfa
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one, hnz₀ a ha] at hfa
    rw [show m + 1 - 1 = m by omega, show m + 1 - (j + 1) - 1 = m - j - 1 by omega]
    linear_combination hfa + hpow

/-- Decompose `Fin m → F` as `Q₀.radical ⊕ U₁` (`(Q₀.restrict U₁).radical = ⊥`) and express
every `L.domRestrict Q₀.radical = 0` extension orthogonally over `Q₀.radical × (U₁ × F)`. -/
theorem exists_ortho_snoc_complement_iso {F : Type*} [Field F] {m : ℕ}
    (Q₀ : QuadraticForm F (Fin m → F)) :
    ∃ U₁ : Submodule F (Fin m → F), IsCompl Q₀.radical U₁ ∧
      (Q₀.restrict U₁).radical = ⊥ ∧ Module.finrank F U₁ = quadRank Q₀ ∧
      Nonempty (Q₀.IsometryEquiv ((0 : QuadraticForm F Q₀.radical).prod (Q₀.restrict U₁))) ∧
      (∀ (L : (Fin m → F) →ₗ[F] F) (c : F), L.domRestrict Q₀.radical = 0 →
        Nonempty (((snocDecompEquiv F m).symm (Q₀, L, c)).IsometryEquiv
          ((0 : QuadraticForm F Q₀.radical).prod
            (QuadraticMap.prod (Q₀.restrict U₁) (c • QuadraticMap.sq) +
              QuadraticMap.linMulLin
                ((L.domRestrict U₁).comp (LinearMap.fst F U₁ F))
                (LinearMap.snd F U₁ F))))) := by
  obtain ⟨U₁, hcompl⟩ := Submodule.exists_isCompl Q₀.radical
  let ψ := Submodule.prodEquivOfIsCompl Q₀.radical U₁ hcompl
  have hrad_res : (Q₀.restrict U₁).radical = ⊥ := by
    ext ⟨u, hu⟩; simp only [Submodule.mem_bot]
    refine ⟨fun hmem ↦ Subtype.ext ?_, fun h0 ↦ by rw [h0]; exact zero_mem _⟩
    obtain ⟨hQu, hpolU⟩ := QuadraticMap.mem_radical_iff'.mp hmem
    have hmemU : u ∈ Q₀.radical := by
      rw [QuadraticMap.mem_radical_iff']; refine ⟨hQu, fun y ↦ ?_⟩
      obtain ⟨w, hw, u', hu', rfl⟩ :=
        Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ Submodule.mem_top : y ∈ Q₀.radical ⊔ U₁)
      have hwrad := QuadraticMap.mem_radical_iff'.mp hw
      have h1 : Q₀ (u + u') = Q₀ u' := hpolU ⟨u', hu'⟩
      have h2 : Q₀ (w + (u + u')) = Q₀ (u + u') := hwrad.2 (u + u')
      have h3 : Q₀ (w + u') = Q₀ u' := hwrad.2 u'
      calc Q₀ (u + (w + u')) = Q₀ (w + (u + u')) := by
              rw [add_comm u (w + u'), add_assoc, add_comm u' u]
        _ = Q₀ (u + u') := h2
        _ = Q₀ u' := h1
        _ = Q₀ (w + u') := h3.symm
    have hbot : u ∈ Q₀.radical ⊓ U₁ := ⟨hmemU, hu⟩
    rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot
  have hdim : Module.finrank F U₁ = quadRank Q₀ := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hcompl
    have h2 := finrank_radical_add_quadRank Q₀
    omega
  have he₁ : Q₀.IsometryEquiv ((0 : QuadraticForm F Q₀.radical).prod (Q₀.restrict U₁)) :=
    { toLinearEquiv := ψ.symm
      map_app' := fun y ↦ by
        have hy : y = ((ψ.symm y).1 : Fin m → F) + ((ψ.symm y).2 : Fin m → F) :=
          (ψ.apply_symm_apply y).symm
        change (0 : F) + Q₀ (ψ.symm y).2 = Q₀ y
        have hwrad := QuadraticMap.mem_radical_iff'.mp (ψ.symm y).1.2
        conv_rhs => rw [hy, hwrad.2 ((ψ.symm y).2 : Fin m → F)]
        ring }
  refine ⟨U₁, hcompl, hrad_res, hdim, ⟨he₁⟩, fun L c hL ↦ ?_⟩
  let φ : (Fin (m + 1) → F) ≃ₗ[F] Q₀.radical × (U₁ × F) :=
    ({ toFun := fun x ↦ (Fin.init x, x (Fin.last m))
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl
       invFun := fun p ↦ Fin.snoc p.1 p.2
       left_inv := fun x ↦ Fin.snoc_init_self x
       right_inv := fun _ ↦ Prod.ext (by simp) (by simp) } :
      (Fin (m + 1) → F) ≃ₗ[F] (Fin m → F) × F).trans
      ((LinearEquiv.prodCongr ψ.symm (LinearEquiv.refl F F)).trans
        (LinearEquiv.prodAssoc F Q₀.radical U₁ F))
  refine ⟨{ toLinearEquiv := φ, map_app' := fun x ↦ ?_ }⟩
  let p := ψ.symm (Fin.init x)
  have hp : Fin.init x = (p.1 : Fin m → F) + (p.2 : Fin m → F) := (ψ.apply_symm_apply _).symm
  have hwrad := QuadraticMap.mem_radical_iff'.mp p.1.2
  have hLw : L (p.1 : Fin m → F) = 0 := congrArg (fun f ↦ f p.1) hL
  change 0 + (Q₀ p.2 + c * (x (Fin.last m) * x (Fin.last m)) +
      L p.2 * x (Fin.last m)) = (snocDecompEquiv F m).symm (Q₀, L, c) x
  conv_rhs => rw [← Fin.snoc_init_self x, snocDecompEquiv_symm_apply_snoc, hp,
    hwrad.2 (p.2 : Fin m → F), map_add, hLw, zero_add]
  ring

/-- Completing the square / polar shift when `Q₁` is nondegenerate on an even-dimensional space
`U₁`: for each `L₁ : U₁ →ₗ[F] F`, there exists `v : U₁` such that for all `c : F`,
`Q₁.prod (c • sq) + linMulLin L₁ snd` is isometric to `Q₁.prod ((c - Q₁ v) • sq)`. -/
theorem exists_ortho_shift_even {F U₁ : Type*} [Field F] [Finite F]
    [AddCommGroup U₁] [Module F U₁] [FiniteDimensional F U₁]
    {Q₁ : QuadraticForm F U₁} (hQ₁ : Q₁.radical = ⊥) {j : ℕ}
    (hdim : Module.finrank F U₁ = 2 * j) (L₁ : U₁ →ₗ[F] F) :
    ∃ v : U₁, ∀ c : F, let d := c - Q₁ v
      Nonempty ((QuadraticMap.prod Q₁ (c • QuadraticMap.sq) +
        QuadraticMap.linMulLin (L₁.comp (LinearMap.fst F U₁ F))
          (LinearMap.snd F U₁ F)).IsometryEquiv
          (Q₁.prod (d • QuadraticMap.sq))) := by
  have hker : Q₁.polarBilin.ker = ⊥ := ker_polarBilin_eq_bot_of_even hQ₁ ⟨j, by omega⟩
  have hinj : Function.Injective Q₁.polarBilin := LinearMap.ker_eq_bot.mp hker
  have hsurj : Function.Surjective Q₁.polarBilin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp hinj
  obtain ⟨v, hv⟩ := hsurj L₁
  refine ⟨v, fun c ↦ ⟨?_⟩⟩
  let φ : (U₁ × F) ≃ₗ[F] (U₁ × F) :=
    { toFun := fun p ↦ (p.1 + p.2 • v, p.2)
      map_add' := fun _ _ ↦ Prod.ext (by simp [add_smul]; abel) rfl
      map_smul' := fun _ _ ↦ Prod.ext (by simp [smul_smul]) rfl
      invFun := fun q ↦ (q.1 - q.2 • v, q.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }
  refine { toLinearEquiv := φ, map_app' := fun ⟨u, z⟩ ↦ ?_ }
  change Q₁ (u + z • v) + (c - Q₁ v) * (z * z) = Q₁ u + c * (z * z) + L₁ u * z
  have hpol : QuadraticMap.polar Q₁ u (z • v) = L₁ u * z := by
    rw [QuadraticMap.polar_comm, QuadraticMap.polar_smul_left, smul_eq_mul,
      ← QuadraticMap.polarBilin_apply_apply, hv, mul_comm]
  rw [QuadraticMap.map_add Q₁ u (z • v), QuadraticMap.map_smul, smul_eq_mul, hpol]
  ring

/-- Adding `d • sq` (`d ≠ 0`) to a signed even-corank form `Q₁` of corank `2 * j` (`1 ≤ j`)
produces radical corank `2 * j + 1` and midpoint zero count `|F| ^ m`. -/
theorem quadRank_odd_prod_sq {F U₁ W : Type*} [Field F] [Fintype F]
    [AddCommGroup U₁] [Module F U₁] [FiniteDimensional F U₁]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {Q₁ : QuadraticForm F U₁} (hQ₁ : Q₁.radical = ⊥) {j : ℕ} (hj : 1 ≤ j)
    (hdim : Module.finrank F U₁ = 2 * j) {τ : ℤ}
    (hz1 : (Nat.card {u : U₁ // Q₁ u = 0} : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * j - 1) +
        τ * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (j - 1))
    (hnz1 : ∀ b : F, b ≠ 0 → (Nat.card {u : U₁ // Q₁ u = b} : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * j - 1) - τ * (Fintype.card F : ℤ) ^ (j - 1))
    {m : ℕ} (hdimW : Module.finrank F W + 2 * j = m) {d : F} (hd : d ≠ 0) :
    let Q := (0 : QuadraticForm F W).prod (Q₁.prod (d • QuadraticMap.sq))
    quadRank Q = 2 * j + 1 ∧
      Nat.card {x : W × (U₁ × F) // Q x = 0} = Fintype.card F ^ m := by
  intro Q
  have hker : Q₁.polarBilin.ker = ⊥ := ker_polarBilin_eq_bot_of_even hQ₁ ⟨j, by omega⟩
  have hrankP : quadRank (Q₁.prod (d • QuadraticMap.sq)) = 2 * j + 1 := by
    rw [quadRank_prod_of_ker_polarBilin_eq_bot hker, hdim, quadRank_smul_sq hd]
  refine ⟨(quadRank_zero_prod _).trans hrankP, ?_⟩
  have hconv := natCard_fiber_prod_even (d • QuadraticMap.sq : QuadraticForm F F) hz1 hnz1 hj 0
  rw [Module.finrank_self, pow_one, natCard_zero_smul_sq hd, Nat.cast_one, mul_one] at hconv
  have hpow : (Fintype.card F : ℤ) * (Fintype.card F : ℤ) ^ (j - 1) =
      (Fintype.card F : ℤ) ^ j := by
    rw [← pow_succ', Nat.sub_add_cancel hj]
  have hcardP : Nat.card {p : U₁ × F // (Q₁.prod (d • QuadraticMap.sq)) p = 0} =
      Fintype.card F ^ (2 * j) := by
    have hZ : (Nat.card {p : U₁ × F // (Q₁.prod (d • QuadraticMap.sq)) p = 0} : ℤ) =
        (Fintype.card F : ℤ) ^ (2 * j) := by
      rw [hconv]
      have hp2 : (Fintype.card F : ℤ) ^ (2 * j - 1) * (Fintype.card F : ℤ) =
          (Fintype.card F : ℤ) ^ (2 * j) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      linear_combination hp2 - τ * hpow
    exact_mod_cast hZ
  rw [natCard_fiber_zero_prod F, hcardP, ← pow_add, hdimW]

/-- Adding a dummy zero coordinate to a nondegenerate signed even-corank form preserves `quadRank`
and scales fiber counts to dimension `m + 1` (`Module.finrank F W + 2 * j = m`). -/
theorem isEvenSignedForm_prod_zero_right {F U W : Type*} [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {Q₁ : QuadraticForm F U} {m j : ℕ} {τ : ℤ}
    (h1 : 1 ≤ j) (_hτ : τ = 1 ∨ τ = -1) (hr : quadRank Q₁ = 2 * j)
    (hz1 : (Nat.card {u : U // Q₁ u = 0} : ℤ) = (Fintype.card F : ℤ) ^ (2 * j - 1) +
      τ * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (j - 1))
    (hnz1 : ∀ a : F, a ≠ 0 → (Nat.card {u : U // Q₁ u = a} : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * j - 1) - τ * (Fintype.card F : ℤ) ^ (j - 1))
    (hdim : Module.finrank F W + 2 * j = m) :
    let P := (0 : QuadraticForm F W).prod (Q₁.prod (0 : QuadraticForm F F))
    quadRank P = 2 * j ∧
      (Nat.card {p : W × (U × F) // P p = 0} : ℤ) = (Fintype.card F : ℤ) ^ m +
        τ * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (m - j) ∧
      ∀ a : F, a ≠ 0 → (Nat.card {p : W × (U × F) // P p = a} : ℤ) =
        (Fintype.card F : ℤ) ^ m - τ * (Fintype.card F : ℤ) ^ (m - j) := by
  intro P
  have hm : 2 * j ≤ m := by omega
  let eSwap : (Q₁.prod (0 : QuadraticForm F F)).IsometryEquiv ((0 : QuadraticForm F F).prod Q₁) :=
    { toLinearEquiv := LinearEquiv.prodComm F U F
      map_app' := fun ⟨_, _⟩ ↦ add_comm _ _ }
  have hrank : quadRank P = 2 * j := by
    rw [quadRank_zero_prod, quadRank_eq_of_isometryEquiv eSwap, quadRank_zero_prod, hr]
  refine ⟨hrank, ?_, fun a ha ↦ ?_⟩
  · have eZ : {p : W × (U × F) // P p = 0} ≃ (W × F) × {u : U // Q₁ u = 0} :=
      { toFun := fun ⟨⟨w, u, z⟩, h⟩ ↦ ⟨(w, z), ⟨u, by simpa [P, QuadraticMap.prod_apply] using h⟩⟩
        invFun := fun ⟨(w, z), ⟨u, hu⟩⟩ ↦
          ⟨(w, u, z), by simpa [P, QuadraticMap.prod_apply] using hu⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    rw [Nat.card_congr eZ, Nat.card_prod, Nat.card_prod, natCard_eq_card_pow_finrank F W,
      natCard_eq_card_pow_finrank F F, Module.finrank_self, pow_one]
    push_cast; rw [hz1]
    have h1pow : (Fintype.card F : ℤ) ^ Module.finrank F W * (Fintype.card F : ℤ) *
        (Fintype.card F : ℤ) ^ (2 * j - 1) = (Fintype.card F : ℤ) ^ m := by
      rw [mul_assoc, ← pow_succ', ← pow_add,
        show Module.finrank F W + (2 * j - 1 + 1) = m by omega]
    have h2pow : (Fintype.card F : ℤ) ^ Module.finrank F W * (Fintype.card F : ℤ) *
        (Fintype.card F : ℤ) ^ (j - 1) = (Fintype.card F : ℤ) ^ (m - j) := by
      rw [mul_assoc, ← pow_succ', ← pow_add,
        show Module.finrank F W + (j - 1 + 1) = m - j by omega]
    linear_combination h1pow + τ * ((Fintype.card F : ℤ) - 1) * h2pow
  · have eZ : {p : W × (U × F) // P p = a} ≃ (W × F) × {u : U // Q₁ u = a} :=
      { toFun := fun ⟨⟨w, u, z⟩, h⟩ ↦ ⟨(w, z), ⟨u, by simpa [P, QuadraticMap.prod_apply] using h⟩⟩
        invFun := fun ⟨(w, z), ⟨u, hu⟩⟩ ↦
          ⟨(w, u, z), by simpa [P, QuadraticMap.prod_apply] using hu⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    rw [Nat.card_congr eZ, Nat.card_prod, Nat.card_prod, natCard_eq_card_pow_finrank F W,
      natCard_eq_card_pow_finrank F F, Module.finrank_self, pow_one]
    push_cast; rw [hnz1 a ha]
    have h1pow : (Fintype.card F : ℤ) ^ Module.finrank F W * (Fintype.card F : ℤ) *
        (Fintype.card F : ℤ) ^ (2 * j - 1) = (Fintype.card F : ℤ) ^ m := by
      rw [mul_assoc, ← pow_succ', ← pow_add,
        show Module.finrank F W + (2 * j - 1 + 1) = m by omega]
    have h2pow : (Fintype.card F : ℤ) ^ Module.finrank F W * (Fintype.card F : ℤ) *
        (Fintype.card F : ℤ) ^ (j - 1) = (Fintype.card F : ℤ) ^ (m - j) := by
      rw [mul_assoc, ← pow_succ', ← pow_add,
        show Module.finrank F W + (j - 1 + 1) = m - j by omega]
    linear_combination h1pow - τ * h2pow

/-- Orthogonal splitting and binary-tail parametrization for a nondegenerate odd-dimensional
quadratic form `Q₁` (`dim U₁ = 2 * ℓ + 1`): isolates a nondegenerate `2 * ℓ`-dimensional subspace
`U₀` and nonzero `a`, decomposes `U₁ →ₗ[F] F ≃ (U₀ →ₗ[F] F) × F`, and shifts `Q₁.prod (c • sq)`
plus the linear cross-term into `(Q₁.restrict U₀).prod (binaryForm a b (c - Q₁ v))`. -/
theorem exists_ortho_split_odd_hyperplane {F U₁ : Type*} [Field F] [Finite F]
    [AddCommGroup U₁] [Module F U₁] [FiniteDimensional F U₁]
    {Q₁ : QuadraticForm F U₁} (hQ₁ : Q₁.radical = ⊥) {ℓ : ℕ}
    (hdim : Module.finrank F U₁ = 2 * ℓ + 1) :
    ∃ (U₀ : Submodule F U₁) (a : F), a ≠ 0 ∧ Module.finrank F U₀ = 2 * ℓ ∧
      (Q₁.restrict U₀).radical = ⊥ ∧
      Nonempty (((Q₁.restrict U₀).prod (a • QuadraticMap.sq)).IsometryEquiv Q₁) ∧
      ∃ (L₁_split : (U₁ →ₗ[F] F) ≃ (U₀ →ₗ[F] F) × F),
        ∀ L₀ : U₀ →ₗ[F] F, ∃ v : U₀, ∀ b c : F, Nonempty
          ((QuadraticMap.prod Q₁ (c • QuadraticMap.sq) +
              QuadraticMap.linMulLin ((L₁_split.symm (L₀, b)).comp (LinearMap.fst F U₁ F))
                (LinearMap.snd F U₁ F)).IsometryEquiv
            ((Q₁.restrict U₀).prod (binaryForm a b (c - Q₁ v)))) := by
  obtain ⟨U₀, a, ha, hdimU₀, hradU₀, ⟨esplit⟩⟩ := exists_ortho_split_of_odd hQ₁ hdim
  have hker₀ : (Q₁.restrict U₀).polarBilin.ker = ⊥ :=
    ker_polarBilin_eq_bot_of_even hradU₀ ⟨ℓ, by omega⟩
  have hinj₀ : Function.Injective (Q₁.restrict U₀).polarBilin := LinearMap.ker_eq_bot.mp hker₀
  have hsurj₀ : Function.Surjective (Q₁.restrict U₀).polarBilin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp
      hinj₀
  let φU : U₁ ≃ₗ[F] U₀ × F := esplit.symm.toLinearEquiv
  let L₁_split : (U₁ →ₗ[F] F) ≃ (U₀ →ₗ[F] F) × F :=
    { toFun := fun L₁ ↦
        (L₁.comp (φU.symm.toLinearMap.comp (LinearMap.inl F U₀ F)), L₁ (φU.symm (0, 1)))
      invFun := fun p ↦ (p.1.comp (LinearMap.fst F U₀ F) +
        (LinearMap.smulRight (LinearMap.id (R := F) (M := F)) p.2).comp
          (LinearMap.snd F U₀ F)).comp φU.toLinearMap
      left_inv := fun L₁ ↦ LinearMap.ext fun u ↦ by
        have hdecomp : u = φU.symm ((φU u).1, 0) + (φU u).2 • φU.symm (0, 1) := by
          apply φU.injective
          change φU u = φU (φU.symm ((φU u).1, 0) + (φU u).2 • φU.symm (0, 1))
          rw [map_add, map_smul, φU.apply_symm_apply, φU.apply_symm_apply]
          ext <;> simp
        conv_rhs => rw [hdecomp]
        simp [map_add, map_smul, smul_eq_mul]
      right_inv := fun ⟨L₀, b⟩ ↦ Prod.ext (LinearMap.ext fun u₀ ↦ by simp) (by simp) }
  refine ⟨U₀, a, ha, hdimU₀, hradU₀, ⟨esplit⟩, L₁_split, fun L₀ ↦ ?_⟩
  obtain ⟨v, hv⟩ := hsurj₀ L₀
  refine ⟨v, fun b c ↦ ⟨?_⟩⟩
  let L₁ := L₁_split.symm (L₀, b)
  let ψ : (U₁ × F) ≃ₗ[F] U₀ × (Fin 2 → F) :=
    { toFun := fun ⟨u, z⟩ ↦ ((φU u).1 + z • v, ![(φU u).2, z])
      map_add' := fun ⟨u₁, z₁⟩ ⟨u₂, z₂⟩ ↦ Prod.ext (by simp [add_smul]; abel) (by
        ext i; fin_cases i <;> simp)
      map_smul' := fun r ⟨u, z⟩ ↦ Prod.ext (by simp [smul_smul]) (by
        ext i; fin_cases i <;> simp)
      invFun := fun ⟨u₀, y⟩ ↦ (φU.symm (u₀ - y 1 • v, y 0), y 1)
      left_inv := fun ⟨u, z⟩ ↦ Prod.ext (by simp) rfl
      right_inv := fun ⟨u₀, y⟩ ↦ Prod.ext (by simp) (by ext i; fin_cases i <;> simp) }
  refine { toLinearEquiv := ψ, map_app' := fun ⟨u, z⟩ ↦ ?_ }
  change Q₁.restrict U₀ ((φU u).1 + z • v) + binaryForm a b (c - Q₁ v) ![(φU u).2, z] =
    Q₁ u + c * (z * z) + L₁ u * z
  have hQu : Q₁ u = Q₁.restrict U₀ (φU u).1 + a * ((φU u).2 * (φU u).2) := by
    have hmap := (esplit.map_app (φU u)).symm
    have happ : esplit (φU u) = u := esplit.apply_symm_apply u
    rw [happ] at hmap
    simpa [QuadraticMap.prod_apply, QuadraticMap.sq_apply, smul_eq_mul] using hmap.symm
  have hLu : L₁ u = L₀ (φU u).1 + b * (φU u).2 := by
    change ((L₀.comp (LinearMap.fst F U₀ F) +
      (LinearMap.smulRight (LinearMap.id (R := F) (M := F)) b).comp
        (LinearMap.snd F U₀ F)).comp φU.toLinearMap) u = _
    simp [mul_comm]
  have hpol : QuadraticMap.polar (Q₁.restrict U₀) (φU u).1 (z • v) = L₀ (φU u).1 * z := by
    rw [QuadraticMap.polar_comm, QuadraticMap.polar_smul_left, smul_eq_mul,
      ← QuadraticMap.polarBilin_apply_apply, hv, mul_comm]
  rw [QuadraticMap.map_add (Q₁.restrict U₀) _ (z • v), QuadraticMap.map_smul, smul_eq_mul, hpol,
    binaryForm_apply, hQu, hLu]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    QuadraticMap.restrict_apply]
  ring

/-- Classifying `(0 : QuadraticForm F W).prod (Q₀'.prod P)` (ambient dimension `m + 1`) where `Q₀'`
has dimension `2 * ℓ` and `P` is a binary quadratic form on `Fin 2 → F`: a degenerate binary form
preserves odd corank `2 * ℓ + 1` with midpoint zero count `|F| ^ m`, while a signed binary form
produces signed even-corank fiber counts of half-corank `ℓ + 1` in dimension `m + 1` with sign
`τ = τ₁` (when `ℓ = 0`) or `τ = τ₀ * τ₁` (when `1 ≤ ℓ`). -/
theorem fibers_odd_prod_binary {F U₀ W : Type*} [Field F] [Fintype F]
    [AddCommGroup U₀] [Module F U₀] [FiniteDimensional F U₀]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {Q₀' : QuadraticForm F U₀} (hQ₀' : Q₀'.radical = ⊥) {ℓ : ℕ}
    (hdimU₀ : Module.finrank F U₀ = 2 * ℓ)
    (hIH : ℓ = 0 ∨ ∃ τ₀ : ℤ, (τ₀ = 1 ∨ τ₀ = -1) ∧
      (Nat.card {u : U₀ // Q₀' u = 0} : ℤ) = (Fintype.card F : ℤ) ^ (2 * ℓ - 1) +
        τ₀ * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (ℓ - 1) ∧
      ∀ b : F, b ≠ 0 → (Nat.card {u : U₀ // Q₀' u = b} : ℤ) =
        (Fintype.card F : ℤ) ^ (2 * ℓ - 1) - τ₀ * (Fintype.card F : ℤ) ^ (ℓ - 1))
    {m : ℕ} (hdimW : Module.finrank F W + (2 * ℓ + 1) = m)
    (P : QuadraticForm F (Fin 2 → F)) :
    let Q := (0 : QuadraticForm F W).prod (Q₀'.prod P)
    (quadRank P = 1 ∧ Nat.card {x : Fin 2 → F // P x = 0} = Fintype.card F →
      quadRank Q = 2 * ℓ + 1 ∧ Nat.card {x : W × (U₀ × (Fin 2 → F)) // Q x = 0} =
        Fintype.card F ^ m) ∧
    (∀ τ₁ : ℤ, IsEvenSignedForm τ₁ 1 P → ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧
      quadRank Q = 2 * (ℓ + 1) ∧
      (Nat.card {x : W × (U₀ × (Fin 2 → F)) // Q x = 0} : ℤ) =
        (Fintype.card F : ℤ) ^ m +
          τ * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (m - ℓ - 1) ∧
      (∀ c' : F, c' ≠ 0 → (Nat.card {x : W × (U₀ × (Fin 2 → F)) // Q x = c'} : ℤ) =
        (Fintype.card F : ℤ) ^ m - τ * (Fintype.card F : ℤ) ^ (m - ℓ - 1)) ∧
      (ℓ = 0 → τ = τ₁) ∧
      (∀ τ₀ : ℤ, (Nat.card {u : U₀ // Q₀' u = 0} : ℤ) = (Fintype.card F : ℤ) ^ (2 * ℓ - 1) +
        τ₀ * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (ℓ - 1) →
        1 ≤ ℓ → (τ₀ = 1 ∨ τ₀ = -1) → τ = τ₀ * τ₁)) := by
  intro Q
  have hker : Q₀'.polarBilin.ker = ⊥ := ker_polarBilin_eq_bot_of_even hQ₀' ⟨ℓ, by omega⟩
  have hrankQ : quadRank Q = 2 * ℓ + quadRank P := by
    rw [quadRank_zero_prod, quadRank_prod_of_ker_polarBilin_eq_bot hker P, hdimU₀]
  have hdim_pos : 1 ≤ m := by omega
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have _ : Finite U₀ := Finite.of_equiv _ (Module.finBasis F U₀).equivFun.symm.toEquiv
  have hU₀_zero_of_eq0 : ℓ = 0 → Nonempty ((Q₀'.prod P).IsometryEquiv P) := fun h0 ↦ by
    have hdim0 : Module.finrank F U₀ = 0 := by omega
    have hsub : Subsingleton U₀ := Module.finrank_zero_iff.mp hdim0
    have hQ0 : Q₀' = 0 := by
      ext u; rw [Subsingleton.elim u 0, QuadraticMap.map_zero, zero_apply]
    let φ : (U₀ × (Fin 2 → F)) ≃ₗ[F] (Fin 2 → F) :=
      { toFun := Prod.snd
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun y ↦ (0, y)
        left_inv := fun ⟨u, _⟩ ↦ Prod.ext (Subsingleton.elim 0 u) rfl
        right_inv := fun _ ↦ rfl }
    exact ⟨{ toLinearEquiv := φ, map_app' := fun ⟨u, y⟩ ↦ (by
      change P y = Q₀' u + P y
      rw [hQ0, zero_apply, zero_add]) }⟩
  have hℓ_ge_one : ∀ (τ₀ : ℤ), (τ₀ = 1 ∨ τ₀ = -1) →
      (Nat.card {u : U₀ // Q₀' u = 0} : ℤ) = (Fintype.card F : ℤ) ^ (2 * ℓ - 1) +
        τ₀ * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (ℓ - 1) → 1 ≤ ℓ := by
    intro τ₀ hτ₀ hzU₀
    by_contra h0
    have hℓ0 : ℓ = 0 := by omega
    subst hℓ0
    have hdim0 : Module.finrank F U₀ = 0 := by omega
    have hsub : Subsingleton U₀ := Module.finrank_zero_iff.mp hdim0
    have hcard_eq1 : Nat.card {u : U₀ // Q₀' u = 0} = 1 := by
      have : Unique {u : U₀ // Q₀' u = 0} :=
        { default := ⟨0, QuadraticMap.map_zero _⟩
          uniq := fun ⟨u, _⟩ ↦ Subtype.ext (Subsingleton.elim u 0) }
      exact Nat.card_unique
    rw [hcard_eq1, Nat.cast_one, Nat.mul_zero, Nat.zero_sub, pow_zero, mul_one] at hzU₀
    rcases hτ₀ with rfl | rfl <;> omega
  refine ⟨fun ⟨hrP, hzP⟩ ↦ ⟨by rw [hrankQ, hrP], ?_⟩, fun τ₁ hP ↦ ?_⟩
  · rw [natCard_fiber_zero_prod F]
    rcases hIH with rfl | ⟨τ₀, hτ₀, hzU₀, hnzU₀⟩
    · obtain ⟨heP⟩ := hU₀_zero_of_eq0 rfl
      rw [natCard_fiber_congr heP 0, hzP, show Module.finrank F W = m - 1 by omega, ← pow_succ,
        Nat.sub_add_cancel hdim_pos]
    · have hℓ := hℓ_ge_one τ₀ hτ₀ hzU₀
      have hconv := natCard_fiber_prod_even P hzU₀ hnzU₀ hℓ 0
      rw [Module.finrank_fin_fun, hzP] at hconv
      have hcard_prod : Nat.card {p : U₀ × (Fin 2 → F) // (Q₀'.prod P) p = 0} =
          Fintype.card F ^ (2 * ℓ + 1) := by
        have hZ : (Nat.card {p : U₀ × (Fin 2 → F) // (Q₀'.prod P) p = 0} : ℤ) =
            (Fintype.card F : ℤ) ^ (2 * ℓ + 1) := by
          rw [hconv]
          have hp1 : (Fintype.card F : ℤ) ^ (2 * ℓ - 1) * (Fintype.card F : ℤ) ^ 2 =
              (Fintype.card F : ℤ) ^ (2 * ℓ + 1) := by
            rw [← pow_add, show 2 * ℓ - 1 + 2 = 2 * ℓ + 1 by omega]
          have hp2 : (Fintype.card F : ℤ) ^ (ℓ - 1) * (Fintype.card F : ℤ) ^ 2 =
              (Fintype.card F : ℤ) ^ ℓ * (Fintype.card F : ℤ) := by
            rw [← pow_add, ← pow_succ, show ℓ - 1 + 2 = ℓ + 1 by omega]
          linear_combination hp1 - τ₀ * hp2
        exact_mod_cast hZ
      rw [hcard_prod, ← pow_add, hdimW]
  · obtain ⟨_, hτ₁_sgn, hrP, hzP, hnzP⟩ := (isEvenSignedForm_iff τ₁ 1 P).mp hP
    rcases hIH with hℓ0 | ⟨τ₀, hτ₀, hzU₀, hnzU₀⟩
    · subst hℓ0
      obtain ⟨heP⟩ := hU₀_zero_of_eq0 rfl
      have hdimW' : Module.finrank F W = m - 1 := by omega
      have hp : (Fintype.card F : ℤ) ^ (m - 1) * (Fintype.card F : ℤ) =
          (Fintype.card F : ℤ) ^ m := by
        rw [← pow_succ, Nat.sub_add_cancel hdim_pos]
      refine ⟨τ₁, hτ₁_sgn, by rw [hrankQ, hrP], ?_, fun c' hc' ↦ ?_, fun _ ↦ rfl,
        fun _ _ h1 _ ↦ by omega⟩
      · rw [natCard_fiber_zero_prod F, natCard_fiber_congr heP 0, hdimW', Nat.cast_mul,
          Nat.cast_pow, hzP]
        simp only [Nat.reduceSub, pow_one, pow_zero, Nat.sub_zero]
        linear_combination hp
      · rw [natCard_fiber_zero_prod F, natCard_fiber_congr heP c', hdimW', Nat.cast_mul,
          Nat.cast_pow, hnzP c' hc']
        simp only [Nat.reduceSub, pow_one, pow_zero, Nat.sub_zero]
        linear_combination hp
    · have hℓ := hℓ_ge_one τ₀ hτ₀ hzU₀
      have hconv := fun c' ↦ natCard_fiber_prod_even P hzU₀ hnzU₀ hℓ c'
      have hτ_sgn : τ₀ * τ₁ = 1 ∨ τ₀ * τ₁ = -1 := by
        rcases hτ₀ with rfl | rfl <;> rcases hτ₁_sgn with rfl | rfl <;> simp
      have hm_ge_exp : 2 * ℓ + 1 ≤ m := by omega
      have hW_exp1 : Module.finrank F W + (2 * ℓ - 1) + 2 = m := by omega
      have hW_exp2 : Module.finrank F W + ℓ = m - ℓ - 1 := by omega
      have hz_eq : (Nat.card {x : W × (U₀ × (Fin 2 → F)) // Q x = 0} : ℤ) =
          (Fintype.card F : ℤ) ^ m +
            τ₀ * τ₁ * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (m - ℓ - 1) := by
        rw [natCard_fiber_zero_prod F, Nat.cast_mul, Nat.cast_pow, hconv 0,
          Module.finrank_fin_fun, hzP]
        simp only [Nat.reduceSub, pow_one, pow_zero]
        have hpow_m1 : (Fintype.card F : ℤ) ^ Module.finrank F W *
            ((Fintype.card F : ℤ) ^ (2 * ℓ - 1) * (Fintype.card F : ℤ) ^ 2) =
            (Fintype.card F : ℤ) ^ m := by
          rw [← mul_assoc, ← pow_add, ← pow_add, hW_exp1]
        have hpow_m2 : (Fintype.card F : ℤ) ^ Module.finrank F W *
            ((Fintype.card F : ℤ) ^ (ℓ - 1) * (Fintype.card F : ℤ) ^ 2) =
            (Fintype.card F : ℤ) ^ Module.finrank F W * ((Fintype.card F : ℤ) ^ ℓ *
              (Fintype.card F : ℤ)) := by
          rw [← pow_add, ← pow_succ, show ℓ - 1 + 2 = ℓ + 1 by omega]
        have hpow_m3 : (Fintype.card F : ℤ) ^ Module.finrank F W * (Fintype.card F : ℤ) ^ ℓ =
            (Fintype.card F : ℤ) ^ (m - ℓ - 1) := by
          rw [← pow_add, hW_exp2]
        linear_combination hpow_m1 - τ₀ * hpow_m2 +
          τ₀ * τ₁ * ((Fintype.card F : ℤ) - 1) * hpow_m3
      have hnz_eq : ∀ c' : F, c' ≠ 0 →
          (Nat.card {x : W × (U₀ × (Fin 2 → F)) // Q x = c'} : ℤ) =
            (Fintype.card F : ℤ) ^ m -
              τ₀ * τ₁ * (Fintype.card F : ℤ) ^ (m - ℓ - 1) := fun c' hc' ↦ by
        rw [natCard_fiber_zero_prod F, Nat.cast_mul, Nat.cast_pow, hconv c',
          Module.finrank_fin_fun, hnzP c' hc']
        simp only [Nat.reduceSub, pow_one, pow_zero]
        have hpow_m1 : (Fintype.card F : ℤ) ^ Module.finrank F W *
            ((Fintype.card F : ℤ) ^ (2 * ℓ - 1) * (Fintype.card F : ℤ) ^ 2) =
            (Fintype.card F : ℤ) ^ m := by
          rw [← mul_assoc, ← pow_add, ← pow_add, hW_exp1]
        have hpow_m2 : (Fintype.card F : ℤ) ^ Module.finrank F W *
            ((Fintype.card F : ℤ) ^ (ℓ - 1) * (Fintype.card F : ℤ) ^ 2) =
            (Fintype.card F : ℤ) ^ Module.finrank F W * ((Fintype.card F : ℤ) ^ ℓ *
              (Fintype.card F : ℤ)) := by
          rw [← pow_add, ← pow_succ, show ℓ - 1 + 2 = ℓ + 1 by omega]
        have hpow_m3 : (Fintype.card F : ℤ) ^ Module.finrank F W * (Fintype.card F : ℤ) ^ ℓ =
            (Fintype.card F : ℤ) ^ (m - ℓ - 1) := by
          rw [← pow_add, hW_exp2]
        linear_combination hpow_m1 - τ₀ * hpow_m2 - τ₀ * τ₁ * hpow_m3
      refine ⟨τ₀ * τ₁, hτ_sgn, by rw [hrankQ, hrP]; ring, hz_eq, hnz_eq, fun h0 ↦ by omega,
        fun τ₀' hz' _ _ ↦ ?_⟩
      have heq : (τ₀' - τ₀) *
          (((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (ℓ - 1)) = 0 := by
        rw [hzU₀] at hz'
        linear_combination -hz'
      have hpos1 : ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (ℓ - 1) ≠ 0 :=
        ne_of_gt (mul_pos (by omega) (pow_pos (by omega) _))
      have hτ_eq : τ₀' = τ₀ := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hpos1)
      subst hτ_eq; rfl

end QuadraticForm
