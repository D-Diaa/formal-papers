module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Polar Rank, Zhou–Ding Character Sums, and Characteristic-2 Quadratic Walsh Spectra

This module develops the radical-complement geometry and exact character-sum / Walsh-spectrum
evaluations of quadratic forms over prime finite fields in both odd characteristic and
characteristic `2`:

1. **Polar radical and rank**: `PaperLib.InformationTheory.Coding.polarRadical`,
   `PaperLib.InformationTheory.Coding.polarRank`, pairwise-polar sum additivity, and complement
   nondegeneracy (`PaperLib.InformationTheory.Coding.nondegenerate_polarBilin_comp_of_isCompl`).
2. **Odd-characteristic Zhou–Ding character sums**: orthogonal diagonalization on a radical
   complement with 1D quadratic Gauss sums over `ZMod p` (`p ≠ 2`).
3. **Characteristic-2 quadratic Walsh spectrum**: symplectic basis factorization of `quadWalsh Q φ`
   into `{0, ±2^(m - k)}` and exact Walsh-value multiplicities.

## Main definitions

* `PaperLib.InformationTheory.Coding.polarRadical`: the polar radical
  `{x : M | ∀ y, polar Q x y = 0}` of a quadratic form `Q`.
* `PaperLib.InformationTheory.Coding.polarRank`: the polar rank
  `finrank K V - finrank K (polarRadical Q)` of a quadratic form `Q` over a field `K`.
* `PaperLib.InformationTheory.Coding.quadWalsh`: the linear-functional Walsh transform
  `∑ v : V, (-1)^(Q v + φ v).val` of a quadratic form over `ZMod 2`.

## Main results

* `PaperLib.InformationTheory.Coding.mem_polarRadical`,
  `PaperLib.InformationTheory.Coding.map_add_of_mem_polarRadical_left`,
  `PaperLib.InformationTheory.Coding.map_eq_zero_of_mem_polarRadical`,
  `PaperLib.InformationTheory.Coding.map_sum_of_pairwise_polar_eq_zero`,
  `PaperLib.InformationTheory.Coding.finrank_polarRadical_add_polarRank`,
  `PaperLib.InformationTheory.Coding.finrank_eq_polarRank_of_isCompl`,
  `PaperLib.InformationTheory.Coding.nondegenerate_polarBilin_comp_of_isCompl`.
* `PaperLib.InformationTheory.Coding.sum_stdAddChar_mul_eq_zero_of_odd_polarRank`,
  `PaperLib.InformationTheory.Coding.exists_sign_sum_stdAddChar_mul_of_even_polarRank`.
* `PaperLib.InformationTheory.Coding.even_polarRank_zmod_two`,
  `PaperLib.InformationTheory.Coding.quadWalsh_mem_spectrum`,
  `PaperLib.InformationTheory.Coding.natCard_quadWalsh_eq_zero`,
  `PaperLib.InformationTheory.Coding.natCard_quadWalsh_eq_pos`,
  `PaperLib.InformationTheory.Coding.natCard_quadWalsh_eq_neg`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1996,
  DOI `10.1017/cbo9780511525926`.
* C. Carlet, *Boolean Functions for Cryptography and Coding Theory*, Cambridge University Press,
  2021, DOI `10.1017/9781108606806`.
* P. Charpin, E. Pasalic, and C. Tavernier, *On Bent and Semi-Bent Quadratic Boolean Functions*,
  IEEE Trans. Inform. Theory 51(12) (2005), 4286–4298, DOI `10.1109/tit.2005.858929`.
* Z. Zhou and C. Ding, *A class of three-weight cyclic codes*, Finite Fields Appl. 25 (2014),
  79–93.

## Tags

quadratic form, polar radical, polar rank, character sum, Gauss sum, Walsh transform, symplectic
basis, finite fields, coding theory
-/

public section

namespace PaperLib.InformationTheory.Coding

open Finset QuadraticMap

/-! ### 1. Polar Radical, Polar Rank, and Complement Nondegeneracy -/

section PolarRadical

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The polar radical `{x : M | ∀ y, polar Q x y = 0}` of a quadratic form `Q`. -/
def polarRadical (Q : QuadraticForm R M) : Submodule R M :=
  LinearMap.ker Q.polarBilin

/-- Definitional unfolding of `PaperLib.InformationTheory.Coding.polarRadical`. -/
theorem polarRadical_def (Q : QuadraticForm R M) :
    polarRadical Q = LinearMap.ker Q.polarBilin := by
  rfl

/-- Membership in `PaperLib.InformationTheory.Coding.polarRadical`. -/
@[simp, grind =]
theorem mem_polarRadical {Q : QuadraticForm R M} {x : M} :
    x ∈ polarRadical Q ↔ ∀ y : M, polar Q x y = 0 := by
  rw [polarRadical_def, LinearMap.mem_ker, LinearMap.ext_iff]
  rfl

/-- Adding an element of `polarRadical Q` splits additively under `Q`. -/
theorem map_add_of_mem_polarRadical_left {Q : QuadraticForm R M} {v : M}
    (hv : v ∈ polarRadical Q) (w : M) :
    Q (v + w) = Q v + Q w := by
  have hp : Q (v + w) - Q v - Q w = 0 := mem_polarRadical.mp hv w
  linear_combination hp

/-- When `2` is invertible in `R`, `Q` vanishes identically on `polarRadical Q`. -/
theorem map_eq_zero_of_mem_polarRadical [Invertible (2 : R)] {Q : QuadraticForm R M} {v : M}
    (hv : v ∈ polarRadical Q) :
    Q v = 0 := by
  have hp : Q (v + v) - Q v - Q v = 0 := mem_polarRadical.mp hv v
  have h2v : Q (v + v) = 4 * Q v := by
    have hsmul : v + v = (2 : R) • v := (two_smul R v).symm
    rw [hsmul, Q.map_smul]
    ring
  rw [h2v] at hp
  have h2 : (2 : R) * Q v = 0 := by linear_combination hp
  calc Q v = ⅟(2 : R) * ((2 : R) * Q v) := by rw [← mul_assoc, invOf_mul_self, one_mul]
    _ = 0 := by rw [h2, mul_zero]

/-- Universal pairwise-polar sum rule: if `polar Q (f i) (f j) = 0` for distinct indices in `s`,
then `Q (∑ i ∈ s, f i) = ∑ i ∈ s, Q (f i)`. -/
theorem map_sum_of_pairwise_polar_eq_zero {ι : Type*} (Q : QuadraticForm R M) (s : Finset ι)
    (f : ι → M) (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → polar Q (f i) (f j) = 0) :
    Q (∑ i ∈ s, f i) = ∑ i ∈ s, Q (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have hpol : polar Q (f a) (∑ i ∈ s, f i) = 0 := by
      change Q.polarBilin (f a) (∑ i ∈ s, f i) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun i hi ↦
        horth a (Finset.mem_cons_self a s) i (Finset.mem_cons.mpr (.inr hi))
          (fun h ↦ ha (h ▸ hi))
    have hstep : Q (f a + ∑ i ∈ s, f i) - Q (f a) - Q (∑ i ∈ s, f i) = 0 := hpol
    have hrec := ih fun i hi j hj hij ↦
      horth i (Finset.mem_cons.mpr (.inr hi)) j (Finset.mem_cons.mpr (.inr hj)) hij
    linear_combination hstep + hrec

end PolarRadical

section PolarRank

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The polar rank `finrank K V - finrank K (polarRadical Q)` of a quadratic form `Q` over `K`. -/
noncomputable def polarRank (Q : QuadraticForm K V) : ℕ :=
  Module.finrank K V - Module.finrank K (polarRadical Q)

/-- Definitional unfolding of `PaperLib.InformationTheory.Coding.polarRank`. -/
theorem polarRank_def (Q : QuadraticForm K V) :
    polarRank Q = Module.finrank K V - Module.finrank K (polarRadical Q) := by
  rfl

/-- Dimension decomposition `finrank K (polarRadical Q) + polarRank Q = finrank K V`. -/
theorem finrank_polarRadical_add_polarRank [FiniteDimensional K V] (Q : QuadraticForm K V) :
    Module.finrank K (polarRadical Q) + polarRank Q = Module.finrank K V := by
  have hle := Submodule.finrank_le (polarRadical Q)
  rw [polarRank_def]
  omega

/-- Any complement `W` to `polarRadical Q` has dimension equal to `polarRank Q`. -/
theorem finrank_eq_polarRank_of_isCompl [FiniteDimensional K V] {Q : QuadraticForm K V}
    {W : Submodule K V} (hW : IsCompl (polarRadical Q) W) :
    Module.finrank K W = polarRank Q := by
  have h1 := Submodule.finrank_add_eq_of_isCompl hW
  have h2 := finrank_polarRadical_add_polarRank Q
  omega

/-- On any subspace `W` complementary to `polarRadical Q`, `(Q.comp W.subtype).polarBilin` is
nondegenerate. -/
theorem nondegenerate_polarBilin_comp_of_isCompl {Q : QuadraticForm K V} {W : Submodule K V}
    (hW : IsCompl (polarRadical Q) W) :
    (Q.comp W.subtype).polarBilin.Nondegenerate := by
  have hleft : ∀ w : W, (∀ u : W, (Q.comp W.subtype).polarBilin w u = 0) → w = 0 := by
    intro w hw
    have hmem : w.1 ∈ polarRadical Q := by
      rw [mem_polarRadical]
      intro x
      let e := Submodule.prodEquivOfIsCompl (polarRadical Q) W hW
      obtain ⟨⟨v, u⟩, hvu⟩ := e.surjective x
      have hx : v.1 + u.1 = x := hvu
      rw [← hx]
      change Q.polarBilin w.1 (v.1 + u.1) = 0
      rw [map_add]
      have hv0 : Q.polarBilin w.1 v.1 = 0 := by
        change polar Q w.1 v.1 = 0
        rw [polar_comm]
        exact mem_polarRadical.mp v.2 w.1
      have hu0 : Q.polarBilin w.1 u.1 = 0 := hw u
      rw [hv0, hu0, add_zero]
    have hbot : w.1 ∈ (⊥ : Submodule K V) := hW.inf_eq_bot ▸ Submodule.mem_inf.mpr ⟨hmem, w.2⟩
    exact Subtype.ext (by simpa using hbot)
  refine ⟨hleft, fun w hw ↦ hleft w fun u ↦ ?_⟩
  change polar Q w.1 u.1 = 0
  rw [polar_comm]
  exact hw u

end PolarRank

/-! ### 2. Zhou–Ding Odd-Characteristic Quadratic Character Sums -/

section OddCharacteristic

private theorem addChar_map_sum {ι R S : Type*} [AddCommMonoid R] [CommMonoid S]
    (ψ : AddChar R S) (s : Finset ι) (g : ι → R) :
    ψ (∑ i ∈ s, g i) = ∏ i ∈ s, ψ (g i) := by
  induction s using Finset.cons_induction with
  | empty => simp [ψ.map_zero_eq_one]
  | cons a s _ ih => rw [Finset.sum_cons, ψ.map_add_eq_mul, Finset.prod_cons, ih]

private theorem sum_stdAddChar_mul_sq {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {a : ZMod p} (ha : a ≠ 0) :
    ∑ c : ZMod p, ZMod.stdAddChar (a * c ^ 2) =
      (quadraticChar (ZMod p) a : ℂ) *
        gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar := by
  have hch : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have hfib : ∑ c : ZMod p, ZMod.stdAddChar (a * c ^ 2) =
      ∑ t : ZMod p, (#{c : ZMod p | c ^ 2 = t} : ℂ) * ZMod.stdAddChar (a * t) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun c : ZMod p ↦ c ^ 2)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2], Finset.sum_const,
      nsmul_eq_mul]
  rw [hfib]
  have hsqrts : ∀ t : ZMod p,
      (#{c : ZMod p | c ^ 2 = t} : ℂ) = (quadraticChar (ZMod p) t : ℂ) + 1 := by
    intro t
    have hq := quadraticChar_card_sqrts hch t
    have hfin : {c : ZMod p | c ^ 2 = t}.toFinset =
        Finset.univ.filter (fun c : ZMod p ↦ c ^ 2 = t) := by
      ext c
      simp
    rw [hfin] at hq
    exact_mod_cast hq
  simp_rw [hsqrts]
  let u_equiv : ZMod p ≃ ZMod p :=
    { toFun := fun t ↦ a * t
      invFun := fun u ↦ a⁻¹ * u
      left_inv := fun t ↦ inv_mul_cancel_left₀ ha t
      right_inv := fun u ↦ mul_inv_cancel_left₀ ha u }
  have hbij : ∑ t : ZMod p, ((quadraticChar (ZMod p) t : ℂ) + 1) * ZMod.stdAddChar (a * t) =
      ∑ u : ZMod p, ((quadraticChar (ZMod p) (a⁻¹ * u) : ℂ) + 1) * ZMod.stdAddChar u := by
    refine Fintype.sum_equiv u_equiv _ _ fun t ↦ ?_
    simp [u_equiv, inv_mul_cancel_left₀ ha]
  rw [hbij]
  have hexp : ∀ u : ZMod p,
      ((quadraticChar (ZMod p) (a⁻¹ * u) : ℂ) + 1) * ZMod.stdAddChar u =
        (quadraticChar (ZMod p) a⁻¹ : ℂ) *
          ((quadraticChar (ZMod p) u : ℂ) * ZMod.stdAddChar u) + ZMod.stdAddChar u := by
    intro u
    rw [map_mul, Int.cast_mul]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum0 : ∑ u : ZMod p, ZMod.stdAddChar u = 0 := by
    simpa using AddChar.sum_mulShift 1 (ZMod.isPrimitive_stdAddChar p)
  have hainv : quadraticChar (ZMod p) a⁻¹ = quadraticChar (ZMod p) a := by
    have hmul : quadraticChar (ZMod p) a * quadraticChar (ZMod p) a⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    have hpm : quadraticChar (ZMod p) a = 1 ∨ quadraticChar (ZMod p) a = -1 :=
      sq_eq_one_iff.mp (quadraticChar_sq_one ha)
    rcases hpm with h1 | h1 <;> rw [h1] at hmul ⊢ <;> linarith
  rw [hsum0, add_zero, hainv]
  rfl

private theorem single_sum_stdAddChar_odd {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (Q : QuadraticForm (ZMod p) V) :
    ∃ d : Fin (polarRank Q) → ZMod p, (∀ i, d i ≠ 0) ∧
      ∀ y : ZMod p, y ≠ 0 →
        ∑ v : V, ZMod.stdAddChar (y * Q v) =
          (p : ℂ) ^ (Module.finrank (ZMod p) V - polarRank Q) *
            (quadraticChar (ZMod p) y : ℂ) ^ polarRank Q *
            (∏ i : Fin (polarRank Q), (quadraticChar (ZMod p) (d i) : ℂ)) *
            gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ))
              ZMod.stdAddChar ^ polarRank Q := by
  classical
  have hch : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  let instInv2 : Invertible (2 : ZMod p) := invertibleOfNonzero (Ring.two_ne_zero hch)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (polarRadical Q)
  have hr : Module.finrank (ZMod p) W = polarRank Q := finrank_eq_polarRank_of_isCompl hW
  let B : LinearMap.BilinForm (ZMod p) W := (Q.comp W.subtype).polarBilin
  have hBsymm : LinearMap.IsSymm B := ⟨fun x y ↦ polar_comm Q x.1 y.1⟩
  obtain ⟨b₀, hb₀⟩ := LinearMap.BilinForm.exists_orthogonal_basis hBsymm
  let b : Module.Basis (Fin (polarRank Q)) (ZMod p) W := b₀.reindex (finCongr hr)
  have hb_orth : ∀ i j : Fin (polarRank Q), i ≠ j → polar Q (b i).1 (b j).1 = 0 := by
    intro i j hij
    have hij' : (finCongr hr).symm i ≠ (finCongr hr).symm j :=
      (finCongr hr).symm.injective.ne hij
    have ho : polar Q (b₀ ((finCongr hr).symm i)).1 (b₀ ((finCongr hr).symm j)).1 = 0 := hb₀ hij'
    simpa [b] using ho
  have hnd := nondegenerate_polarBilin_comp_of_isCompl hW
  have hd_ne : ∀ i : Fin (polarRank Q), Q (b i).1 ≠ 0 := by
    intro i hQi
    refine (b.ne_zero i) (hnd.1 (b i) fun w ↦ ?_)
    rw [← b.sum_repr w, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have hself : B (b i) (b i) = (2 : ZMod p) * Q (b i).1 := by
        change Q ((b i).1 + (b i).1) - Q (b i).1 - Q (b i).1 = _
        have h2 : (b i).1 + (b i).1 = (2 : ZMod p) • (b i).1 := (two_smul _ _).symm
        rw [h2, Q.map_smul]
        ring
      rw [hself, hQi, mul_zero, mul_zero]
    · change (b.repr w) j * polar Q (b i).1 (b j).1 = 0
      rw [hb_orth i j hij, mul_zero]
  refine ⟨fun i ↦ Q (b i).1, hd_ne, ?_⟩
  intro y hy
  let eV : (polarRadical Q × (Fin (polarRank Q) → ZMod p)) ≃ₗ[ZMod p] V :=
    (LinearEquiv.prodCongr (LinearEquiv.refl _ _) b.equivFun.symm).trans
      (Submodule.prodEquivOfIsCompl (polarRadical Q) W hW)
  have hsplit : ∑ v : V, ZMod.stdAddChar (y * Q v) =
      ∑ p₀ : polarRadical Q × (Fin (polarRank Q) → ZMod p),
        ZMod.stdAddChar (y * Q (b.equivFun.symm p₀.2).1) := by
    refine Fintype.sum_equiv eV.symm.toEquiv _ _ fun v ↦ ?_
    obtain ⟨⟨rad, c⟩, rfl⟩ := eV.surjective v
    change ZMod.stdAddChar (y * Q (eV (rad, c))) =
      ZMod.stdAddChar (y * Q (b.equivFun.symm (eV.symm (eV (rad, c))).2).1)
    rw [eV.symm_apply_apply]
    have hev : eV (rad, c) = rad.1 + (b.equivFun.symm c).1 := rfl
    rw [hev, map_add_of_mem_polarRadical_left rad.2, map_eq_zero_of_mem_polarRadical rad.2,
      zero_add]
  rw [hsplit, Fintype.sum_prod_type]
  have hcard_rad : (Fintype.card (polarRadical Q) : ℂ) =
      (p : ℂ) ^ (Module.finrank (ZMod p) V - polarRank Q) := by
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := polarRadical Q)
    rw [ZMod.card] at hc
    have hdim := finrank_polarRadical_add_polarRank Q
    have hfr : Module.finrank (ZMod p) (polarRadical Q) =
        Module.finrank (ZMod p) V - polarRank Q := by omega
    rw [hfr] at hc
    exact_mod_cast hc
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_rad]
  have hdiag : ∀ c : Fin (polarRank Q) → ZMod p,
      ZMod.stdAddChar (y * Q (b.equivFun.symm c).1) =
        ∏ i : Fin (polarRank Q), ZMod.stdAddChar (y * Q (b i).1 * c i ^ 2) := by
    intro c
    have hrepr : (b.equivFun.symm c).1 = ∑ i : Fin (polarRank Q), c i • (b i).1 := by
      rw [b.equivFun_symm_apply, Submodule.coe_sum]
      rfl
    have hQsum : Q (∑ i : Fin (polarRank Q), c i • (b i).1) =
        ∑ i : Fin (polarRank Q), Q (b i).1 * c i ^ 2 := by
      rw [map_sum_of_pairwise_polar_eq_zero Q Finset.univ (fun i ↦ c i • (b i).1)]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Q.map_smul, smul_eq_mul]
        ring
      · intro i _ j _ hij
        rw [polar_smul_left, polar_smul_right, hb_orth i j hij, smul_zero, smul_zero]
    rw [hrepr, hQsum, Finset.mul_sum, addChar_map_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring_nf
  simp_rw [hdiag]
  rw [(Fintype.prod_sum (fun (i : Fin (polarRank Q)) (a : ZMod p) ↦
    ZMod.stdAddChar (y * Q (b i).1 * a ^ 2))).symm]
  have h1d : ∀ i : Fin (polarRank Q),
      ∑ a : ZMod p, ZMod.stdAddChar (y * Q (b i).1 * a ^ 2) =
        (quadraticChar (ZMod p) y : ℂ) * (quadraticChar (ZMod p) (Q (b i).1) : ℂ) *
          gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ))
            ZMod.stdAddChar := by
    intro i
    rw [sum_stdAddChar_mul_sq hp2 (mul_ne_zero hy (hd_ne i)), map_mul, Int.cast_mul, mul_assoc]
  simp_rw [h1d, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- **Zhou–Ding character sum theorem (odd polar rank)**: over an odd prime field `ZMod p`, if
`Odd (polarRank Q)`, then `∑_{y ≠ 0} ∑_{v : V} e_p(y * Q v) = 0`. -/
theorem sum_stdAddChar_mul_eq_zero_of_odd_polarRank {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (Q : QuadraticForm (ZMod p) V) (hodd : Odd (polarRank Q)) :
    ∑ y ∈ Finset.univ.erase (0 : ZMod p), ∑ v : V, ZMod.stdAddChar (y * Q v) = 0 := by
  obtain ⟨d, _, hform⟩ := single_sum_stdAddChar_odd hp2 Q
  obtain ⟨k, hr⟩ := hodd
  have hterm : ∀ y ∈ Finset.univ.erase (0 : ZMod p),
      ∑ v : V, ZMod.stdAddChar (y * Q v) =
        (quadraticChar (ZMod p) y : ℂ) *
          ((p : ℂ) ^ (Module.finrank (ZMod p) V - polarRank Q) *
            (∏ i : Fin (polarRank Q), (quadraticChar (ZMod p) (d i) : ℂ)) *
            gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ))
              ZMod.stdAddChar ^ polarRank Q) := by
    intro y hy
    have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
    rw [hform y hy0]
    have hpow : (quadraticChar (ZMod p) y : ℂ) ^ polarRank Q = quadraticChar (ZMod p) y := by
      have hsq : (quadraticChar (ZMod p) y : ℂ) ^ 2 = 1 := by
        exact_mod_cast quadraticChar_sq_one hy0
      rw [hr, pow_add, pow_mul, hsq, one_pow, pow_one, one_mul]
    rw [hpow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hch : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have hsum_chi : ∑ y ∈ Finset.univ.erase (0 : ZMod p), (quadraticChar (ZMod p) y : ℂ) = 0 := by
    have htot : ∑ y : ZMod p, quadraticChar (ZMod p) y = 0 := quadraticChar_sum_zero hch
    rw [← Finset.insert_erase (Finset.mem_univ (0 : ZMod p)),
      Finset.sum_insert (Finset.notMem_erase _ _), quadraticChar_zero, zero_add] at htot
    exact_mod_cast htot
  rw [hsum_chi, zero_mul]

/-- **Zhou–Ding character sum theorem (even polar rank)**: over an odd prime field `ZMod p`, if
`polarRank Q = 2 * k`, there exists `ε ∈ {1, -1}` such that
`∑_{y ≠ 0} ∑_{v : V} e_p(y * Q v) = ε * (-1)^(((p - 1) / 2) * k) * (p - 1) * p^(m - k)`. -/
theorem exists_sign_sum_stdAddChar_mul_of_even_polarRank {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (Q : QuadraticForm (ZMod p) V) {k : ℕ} (heven : polarRank Q = 2 * k) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∑ y ∈ Finset.univ.erase (0 : ZMod p), ∑ v : V, ZMod.stdAddChar (y * Q v) =
        (ε : ℂ) * (-1 : ℂ) ^ (((p - 1) / 2) * k) * ((p : ℂ) - 1) *
          (p : ℂ) ^ (Module.finrank (ZMod p) V - k) := by
  obtain ⟨d, hd, hform⟩ := single_sum_stdAddChar_odd hp2 Q
  have hch : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  let χC : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hχ_ne : χC ≠ 1 := by
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hch
    rw [MulChar.ne_one_iff]
    refine ⟨a, ?_⟩
    change ((quadraticChar (ZMod p) a : ℤ) : ℂ) ≠ 1
    rw [ha]
    norm_num
  have hχ_quad : χC.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have hgs_sq : gaussSum χC ZMod.stdAddChar ^ 2 = (quadraticChar (ZMod p) (-1) : ℂ) * p := by
    have h := gaussSum_sq hχ_ne hχ_quad (ZMod.isPrimitive_stdAddChar p)
    simpa [χC, ZMod.card] using h
  let δ : ℤ := (∏ i : Fin (polarRank Q), quadraticChar (ZMod p) (d i)) *
    quadraticChar (ZMod p) (-1) ^ k
  have hδ_unit : δ * δ = 1 := by
    have h1 : (∏ i : Fin (polarRank Q), quadraticChar (ZMod p) (d i)) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ ↦ quadraticChar_sq_one (hd i)
    have h2 : (quadraticChar (ZMod p) (-1) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm k 2, pow_mul,
        quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero), one_pow]
    calc δ * δ = (∏ i, quadraticChar (ZMod p) (d i)) ^ 2 *
          (quadraticChar (ZMod p) (-1) ^ k) ^ 2 := by ring
      _ = 1 := by rw [h1, h2, mul_one]
  let sgn : ℤ := (-1 : ℤ) ^ (((p - 1) / 2) * k)
  have hsgn_sq : sgn * sgn = 1 := by
    dsimp [sgn]
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  refine ⟨δ * sgn, ?_, ?_⟩
  · have hsq : (δ * sgn) ^ 2 = 1 := by
      calc (δ * sgn) ^ 2 = (δ * δ) * (sgn * sgn) := by ring
        _ = 1 := by rw [hδ_unit, hsgn_sq, mul_one]
    exact sq_eq_one_iff.mp hsq
  · have hle : 2 * k ≤ Module.finrank (ZMod p) V := by
      have h := finrank_polarRadical_add_polarRank Q
      omega
    have hterm : ∀ y ∈ Finset.univ.erase (0 : ZMod p),
        ∑ v : V, ZMod.stdAddChar (y * Q v) =
          (δ : ℂ) * (p : ℂ) ^ (Module.finrank (ZMod p) V - k) := by
      intro y hy
      have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
      rw [hform y hy0]
      have hy_pow : (quadraticChar (ZMod p) y : ℂ) ^ polarRank Q = 1 := by
        have hsq : (quadraticChar (ZMod p) y : ℂ) ^ 2 = 1 := by
          exact_mod_cast quadraticChar_sq_one hy0
        rw [heven, pow_mul, hsq, one_pow]
      have hgs_pow : gaussSum χC ZMod.stdAddChar ^ polarRank Q =
          (quadraticChar (ZMod p) (-1) : ℂ) ^ k * (p : ℂ) ^ k := by
        rw [heven, pow_mul, hgs_sq, mul_pow]
      have hexp : Module.finrank (ZMod p) V - polarRank Q + k =
          Module.finrank (ZMod p) V - k := by omega
      change _ = (δ : ℂ) * _
      rw [hy_pow, mul_one, hgs_pow]
      push_cast [δ]
      calc (p : ℂ) ^ (Module.finrank (ZMod p) V - polarRank Q) *
            (∏ i : Fin (polarRank Q), (quadraticChar (ZMod p) (d i) : ℂ)) *
            ((quadraticChar (ZMod p) (-1) : ℂ) ^ k * (p : ℂ) ^ k)
          = ((∏ i : Fin (polarRank Q), (quadraticChar (ZMod p) (d i) : ℂ)) *
              (quadraticChar (ZMod p) (-1) : ℂ) ^ k) *
              ((p : ℂ) ^ (Module.finrank (ZMod p) V - polarRank Q) * (p : ℂ) ^ k) := by ring
        _ = ((∏ i : Fin (polarRank Q), (quadraticChar (ZMod p) (d i) : ℂ)) *
              (quadraticChar (ZMod p) (-1) : ℂ) ^ k) *
              (p : ℂ) ^ (Module.finrank (ZMod p) V - k) := by rw [← pow_add, hexp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    have hp1 : 1 ≤ p := hp.1.one_lt.le
    push_cast [hp1]
    have hsgnC : (sgn : ℂ) * (-1 : ℂ) ^ (((p - 1) / 2) * k) = 1 := by
      have h : (sgn : ℂ) * (sgn : ℂ) = 1 := by exact_mod_cast hsgn_sq
      simpa [sgn] using h
    linear_combination -((δ : ℂ) * ((p : ℂ) - 1) *
      (p : ℂ) ^ (Module.finrank (ZMod p) V - k)) * hsgnC

end OddCharacteristic

/-! ### 3. Characteristic-2 Symplectic Basis and Quadratic Walsh Spectrum -/

section CharacteristicTwo

private theorem isAlt_polarBilin_zmod_two {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    (Q : QuadraticForm (ZMod 2) U) : Q.polarBilin.IsAlt := fun u ↦ by
  change Q (u + u) - Q u - Q u = 0
  have hu2 : u + u = 0 := by
    rw [← two_smul (ZMod 2) u, show (2 : ZMod 2) = 0 by decide, zero_smul]
  have hsub : ∀ a : ZMod 2, -a - a = 0 := by decide
  rw [hu2, map_zero, zero_sub]
  exact hsub (Q u)

/-- Over `ZMod 2`, the polar rank of any quadratic form on a finite-dimensional space is even. -/
theorem even_polarRank_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (Q : QuadraticForm (ZMod 2) V) :
    Even (polarRank Q) := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (polarRadical Q)
  rw [← finrank_eq_polarRank_of_isCompl hW]
  exact LinearMap.BilinForm.IsAlt.even_finrank (isAlt_polarBilin_zmod_two _)
    (nondegenerate_polarBilin_comp_of_isCompl hW)

/-- Linear-functional Walsh transform `∑_{v : V} (-1)^(Q v + φ v).val` of a quadratic form over
`ZMod 2`. -/
def quadWalsh {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (Q : QuadraticForm (ZMod 2) V) (φ : Module.Dual (ZMod 2) V) : ℤ :=
  ∑ v : V, (-1 : ℤ) ^ (Q v + φ v).val

/-- Definitional unfolding of `PaperLib.InformationTheory.Coding.quadWalsh`. -/
theorem quadWalsh_def {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (Q : QuadraticForm (ZMod 2) V) (φ : Module.Dual (ZMod 2) V) :
    quadWalsh Q φ = ∑ v : V, (-1 : ℤ) ^ (Q v + φ v).val := by
  rfl

private theorem zmod_two_sign_add :
    ∀ a b : ZMod 2, (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by
  decide

private theorem exists_dual_apply_ne_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {v : V} (hv : v ≠ 0) :
    ∃ φ : Module.Dual (ZMod 2) V, φ v ≠ 0 := by
  let b := Module.finBasis (ZMod 2) V
  have hrepr : b.repr v ≠ 0 := fun h ↦ hv (b.repr.injective (h.trans (map_zero _).symm))
  have hnot : ¬ ∀ i, b.repr v i = 0 := fun hall ↦ hrepr (Finsupp.ext hall)
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  exact ⟨(Finsupp.lapply i).comp b.repr.toLinearMap, hi⟩

private theorem sum_linear_sign_zmod_two {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [Fintype U] [DecidableEq (Module.Dual (ZMod 2) U)] (L : Module.Dual (ZMod 2) U) :
    ∑ u : U, (-1 : ℤ) ^ (L u).val =
      if L = 0 then (2 : ℤ) ^ Module.finrank (ZMod 2) U else 0 := by
  have hcard : (Fintype.card U : ℤ) = (2 : ℤ) ^ Module.finrank (ZMod 2) U := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := U)
    rw [ZMod.card] at hc
    exact_mod_cast hc
  split_ifs with hL
  · subst hL; simp [hcard]
  · have hnot : ¬ ∀ u : U, L u = 0 := fun hall ↦ hL (LinearMap.ext hall)
    push Not at hnot
    obtain ⟨u₀, hu₀⟩ := hnot
    have hu₀1 : L u₀ = 1 := by
      have h1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact h1 (L u₀) hu₀
    have hshift : ∑ u : U, (-1 : ℤ) ^ (L u).val = -(∑ u : U, (-1 : ℤ) ^ (L u).val) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight u₀)]
      have hstep : ∀ u : U, (-1 : ℤ) ^ (L (u + u₀)).val = -((-1 : ℤ) ^ (L u).val) := fun u ↦ by
        rw [map_add, zmod_two_sign_add, hu₀1, show (1 : ZMod 2).val = 1 from rfl]; ring
      simp_rw [Equiv.coe_addRight, hstep, Finset.sum_neg_distrib]
    linarith

private theorem sum_dual_sign_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] [Fintype (Module.Dual (ZMod 2) V)] [DecidableEq V] (v : V) :
    ∑ φ : Module.Dual (ZMod 2) V, (-1 : ℤ) ^ (φ v).val =
      if v = 0 then (2 : ℤ) ^ Module.finrank (ZMod 2) V else 0 := by
  classical
  let ev : Module.Dual (ZMod 2) (Module.Dual (ZMod 2) V) := LinearMap.applyₗ v
  have hsum := sum_linear_sign_zmod_two ev
  rw [Subspace.dual_finrank_eq] at hsum
  have hev0 : (ev = 0) ↔ v = 0 := by
    refine ⟨fun h ↦ ?_, fun hv ↦ by subst hv; ext φ; simp [ev]⟩
    by_contra hv
    obtain ⟨φ₀, hφ₀⟩ := exists_dual_apply_ne_zero hv
    exact hφ₀ (LinearMap.congr_fun h φ₀)
  rw [hev0] at hsum
  split_ifs at hsum ⊢ <;> exact hsum

private theorem sum_quadWalsh_eq_aux {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [Fintype (Module.Dual (ZMod 2) V)] (Q : QuadraticForm (ZMod 2) V) :
    ∑ φ : Module.Dual (ZMod 2) V, quadWalsh Q φ = (2 : ℤ) ^ Module.finrank (ZMod 2) V := by
  classical
  simp_rw [quadWalsh_def, zmod_two_sign_add]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_dual_sign_zmod_two]
  simp

private theorem sum_quadWalsh_sq_eq_aux {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [Fintype (Module.Dual (ZMod 2) V)] (Q : QuadraticForm (ZMod 2) V) :
    ∑ φ : Module.Dual (ZMod 2) V, quadWalsh Q φ ^ 2 =
      (2 : ℤ) ^ (2 * Module.finrank (ZMod 2) V) := by
  classical
  simp_rw [pow_two, quadWalsh_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ u : V,
      ∑ φ : Module.Dual (ZMod 2) V, ∑ v : V,
        (-1 : ℤ) ^ (Q u + φ u).val * (-1 : ℤ) ^ (Q v + φ v).val =
          (2 : ℤ) ^ Module.finrank (ZMod 2) V := by
    intro u
    rw [Finset.sum_comm]
    have hterm : ∀ v : V,
        ∑ φ : Module.Dual (ZMod 2) V,
          (-1 : ℤ) ^ (Q u + φ u).val * (-1 : ℤ) ^ (Q v + φ v).val =
            if u + v = 0 then (-1 : ℤ) ^ (Q u + Q v).val * (2 : ℤ) ^ Module.finrank (ZMod 2) V
            else 0 := by
      intro v
      have hrew : ∀ φ : Module.Dual (ZMod 2) V,
          (-1 : ℤ) ^ (Q u + φ u).val * (-1 : ℤ) ^ (Q v + φ v).val =
            (-1 : ℤ) ^ (Q u + Q v).val * (-1 : ℤ) ^ (φ (u + v)).val := by
        intro φ
        rw [map_add, zmod_two_sign_add (Q u), zmod_two_sign_add (Q v),
          zmod_two_sign_add (Q u) (Q v), zmod_two_sign_add (φ u) (φ v)]
        ring
      simp_rw [hrew, ← Finset.mul_sum, sum_dual_sign_zmod_two]
      split_ifs <;> ring
    simp_rw [hterm]
    have hu2 : u + u = 0 := by
      rw [← two_smul (ZMod 2) u, show (2 : ZMod 2) = 0 by decide, zero_smul]
    have huu : ∀ v : V, (u + v = 0) ↔ v = u := fun v ↦
      ⟨fun h ↦ by calc v = u + (u + v) := by rw [← add_assoc, hu2, zero_add]
        _ = u := by rw [h, add_zero], fun h ↦ h ▸ hu2⟩
    simp_rw [huu]
    have hite : (∑ v : V, if v = u then
        (-1 : ℤ) ^ (Q u + Q v).val * (2 : ℤ) ^ Module.finrank (ZMod 2) V else 0) =
      (-1 : ℤ) ^ (Q u + Q u).val * (2 : ℤ) ^ Module.finrank (ZMod 2) V := by
      rw [← Finset.insert_erase (Finset.mem_univ u), Finset.sum_insert (Finset.notMem_erase u _)]
      simp only [↓reduceIte]
      rw [Finset.sum_eq_zero (fun v hv ↦ by simp [Finset.ne_of_mem_erase hv]), add_zero]
    rw [hite]
    have hQ2 : ∀ a : ZMod 2, a + a = 0 := by decide
    have hv0 : (0 : ZMod 2).val = 0 := rfl
    rw [hQ2 (Q u), hv0, pow_zero, one_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun u _ ↦ hinner u]
  have hcard : (Fintype.card V : ℤ) = (2 : ℤ) ^ Module.finrank (ZMod 2) V := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := V)
    rw [ZMod.card] at hc
    exact_mod_cast hc
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, two_mul, pow_add]

private theorem sum_hyperbolic_plane_zmod_two :
    ∀ α β : ZMod 2,
      ∑ p : ZMod 2 × ZMod 2, (-1 : ℤ) ^ (p.1 * p.2 + α * p.1 + β * p.2).val =
        2 * (-1 : ℤ) ^ (α * β).val := by
  decide

private theorem zmod_two_sign_sum (n : ℕ) (f : Fin n → ZMod 2) :
    (-1 : ℤ) ^ (∑ i : Fin n, f i).val = ∏ i : Fin n, (-1 : ℤ) ^ (f i).val := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_succ, Fin.prod_univ_succ, zmod_two_sign_add, ih]

/-- **Symplectic Walsh-value theorem**: if `polarRank Q = 2 * k`, then for every linear functional
`φ`, `quadWalsh Q φ ∈ {0, 2^(m - k), -2^(m - k)}`. -/
theorem quadWalsh_mem_spectrum {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (Q : QuadraticForm (ZMod 2) V) {k : ℕ} (heven : polarRank Q = 2 * k)
    (φ : Module.Dual (ZMod 2) V) :
    quadWalsh Q φ = 0 ∨
      quadWalsh Q φ = (2 : ℤ) ^ (Module.finrank (ZMod 2) V - k) ∨
      quadWalsh Q φ = -((2 : ℤ) ^ (Module.finrank (ZMod 2) V - k)) := by
  classical
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (polarRadical Q)
  have hrW : Module.finrank (ZMod 2) W = 2 * k :=
    (finrank_eq_polarRank_of_isCompl hW).trans heven
  have hnd := nondegenerate_polarBilin_comp_of_isCompl hW
  obtain ⟨k', b₀, hb₀⟩ :=
    LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J (isAlt_polarBilin_zmod_two _) hnd
  have hk' : k' = k := by
    have hcard := Module.finrank_eq_card_basis b₀
    rw [Fintype.card_sum, Fintype.card_fin, hrW] at hcard
    omega
  subst k'
  have hbJ : ∀ x y : Fin k ⊕ Fin k, polar Q (b₀ x).1 (b₀ y).1 = Matrix.J (Fin k) (ZMod 2) x y := by
    intro x y
    rw [← hb₀, LinearMap.BilinForm.toMatrix_apply]
    rfl
  let pairEquiv : (Fin k ⊕ Fin k → ZMod 2) ≃ (Fin k → ZMod 2 × ZMod 2) :=
    { toFun := fun c i ↦ (c (Sum.inl i), c (Sum.inr i))
      invFun := fun p x ↦ Sum.casesOn x (fun i ↦ (p i).1) (fun i ↦ (p i).2)
      left_inv := fun c ↦ by ext (i | i) <;> rfl
      right_inv := fun p ↦ by ext i <;> rfl }
  let eV : (polarRadical Q × (Fin k → ZMod 2 × ZMod 2)) ≃ V :=
    ((Equiv.refl (polarRadical Q)).prodCongr (pairEquiv.symm.trans b₀.equivFun.symm.toEquiv)).trans
      (Submodule.prodEquivOfIsCompl (polarRadical Q) W hW).toEquiv
  have hsplit : quadWalsh Q φ =
      (∑ u : polarRadical Q, (-1 : ℤ) ^ (Q u.1 + φ u.1).val) *
        (∑ p : Fin k → ZMod 2 × ZMod 2,
          (-1 : ℤ) ^ (Q (b₀.equivFun.symm (pairEquiv.symm p)).1 +
            φ (b₀.equivFun.symm (pairEquiv.symm p)).1).val) := by
    rw [quadWalsh_def, ← Fintype.sum_equiv eV _ _ (fun _ ↦ rfl), Fintype.sum_prod_type,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hev : eV (u, p) = u.1 + (b₀.equivFun.symm (pairEquiv.symm p)).1 := rfl
    rw [hev, map_add_of_mem_polarRadical_left u.2, map_add, ← zmod_two_sign_add]
    congr 2
    ring
  rw [hsplit]
  let Lrad : Module.Dual (ZMod 2) (polarRadical Q) :=
    { toFun := fun u ↦ Q u.1 + φ u.1
      map_add' := fun u₁ u₂ ↦ by
        simp only [Submodule.coe_add, map_add_of_mem_polarRadical_left u₁.2, map_add]
        ring
      map_smul' := fun c u ↦ by
        have hc2_all : ∀ a : ZMod 2, a * a = a := by decide
        have hc2 : c * c = c := hc2_all c
        simp only [SetLike.val_smul, Q.map_smul, map_smul, smul_eq_mul, hc2, RingHom.id_apply]
        ring }
  have hrad := sum_linear_sign_zmod_two Lrad
  have hrad' : (∑ u : polarRadical Q, (-1 : ℤ) ^ (Q u.1 + φ u.1).val) =
      if Lrad = 0 then (2 : ℤ) ^ Module.finrank (ZMod 2) (polarRadical Q) else 0 := hrad
  rw [hrad']
  split_ifs with hL0
  · have hWsum : ∑ p : Fin k → ZMod 2 × ZMod 2,
        (-1 : ℤ) ^ (Q (b₀.equivFun.symm (pairEquiv.symm p)).1 +
          φ (b₀.equivFun.symm (pairEquiv.symm p)).1).val =
        ∏ i : Fin k, (2 * (-1 : ℤ) ^
          ((Q (b₀ (Sum.inl i)).1 + φ (b₀ (Sum.inl i)).1) *
            (Q (b₀ (Sum.inr i)).1 + φ (b₀ (Sum.inr i)).1)).val) := by
      have hdecomp : ∀ p : Fin k → ZMod 2 × ZMod 2,
          (b₀.equivFun.symm (pairEquiv.symm p)).1 =
            ∑ i : Fin k, ((p i).1 • (b₀ (Sum.inl i)).1 + (p i).2 • (b₀ (Sum.inr i)).1) := by
        intro p
        rw [b₀.equivFun_symm_apply, Submodule.coe_sum, Fintype.sum_sum_type,
          ← Finset.sum_add_distrib]
        rfl
      have hQterm : ∀ p : Fin k → ZMod 2 × ZMod 2,
          Q (b₀.equivFun.symm (pairEquiv.symm p)).1 +
            φ (b₀.equivFun.symm (pairEquiv.symm p)).1 =
            ∑ i : Fin k, ((p i).1 * (p i).2 +
              (Q (b₀ (Sum.inl i)).1 + φ (b₀ (Sum.inl i)).1) * (p i).1 +
              (Q (b₀ (Sum.inr i)).1 + φ (b₀ (Sum.inr i)).1) * (p i).2) := by
        intro p
        rw [hdecomp p, map_sum φ, map_sum_of_pairwise_polar_eq_zero Q Finset.univ
          (fun i ↦ (p i).1 • (b₀ (Sum.inl i)).1 + (p i).2 • (b₀ (Sum.inr i)).1),
          ← Finset.sum_add_distrib]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hpol_i : polar Q ((p i).1 • (b₀ (Sum.inl i)).1)
              ((p i).2 • (b₀ (Sum.inr i)).1) = (p i).1 * (p i).2 := by
            rw [polar_smul_left, polar_smul_right, hbJ]
            have hJ : Matrix.J (Fin k) (ZMod 2) (Sum.inl i) (Sum.inr i) = 1 := by
              simp only [Matrix.J, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.one_apply_eq]
              decide
            rw [hJ, smul_eq_mul, smul_eq_mul, mul_one]
          have hexp_i : Q ((p i).1 • (b₀ (Sum.inl i)).1 + (p i).2 • (b₀ (Sum.inr i)).1) =
              Q ((p i).1 • (b₀ (Sum.inl i)).1) + Q ((p i).2 • (b₀ (Sum.inr i)).1) +
                (p i).1 * (p i).2 := by
            have hp0 : Q ((p i).1 • (b₀ (Sum.inl i)).1 + (p i).2 • (b₀ (Sum.inr i)).1) -
                Q ((p i).1 • (b₀ (Sum.inl i)).1) - Q ((p i).2 • (b₀ (Sum.inr i)).1) =
                  (p i).1 * (p i).2 := hpol_i
            linear_combination hp0
          have hsq2 : ∀ a : ZMod 2, a * a = a := by decide
          rw [hexp_i, Q.map_smul, Q.map_smul, map_add, map_smul, map_smul]
          simp only [smul_eq_mul, hsq2]
          ring
        · intro i _ j _ hij
          change Q.polarBilin _ _ = 0
          simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
            polarBilin_apply_apply, hbJ, Matrix.J, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
            Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, hij, ↓reduceIte,
            neg_zero, smul_zero, add_zero]
      simp_rw [hQterm, zmod_two_sign_sum k]
      rw [(Fintype.prod_sum (fun (i : Fin k) (q : ZMod 2 × ZMod 2) ↦
        (-1 : ℤ) ^ (q.1 * q.2 +
          (Q (b₀ (Sum.inl i)).1 + φ (b₀ (Sum.inl i)).1) * q.1 +
          (Q (b₀ (Sum.inr i)).1 + φ (b₀ (Sum.inr i)).1) * q.2).val)).symm]
      refine Finset.prod_congr rfl fun i _ ↦ sum_hyperbolic_plane_zmod_two _ _
    rw [hWsum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hle : 2 * k ≤ Module.finrank (ZMod 2) V := by
      have := finrank_polarRadical_add_polarRank Q
      omega
    have hfr_rad :
        Module.finrank (ZMod 2) (polarRadical Q) = Module.finrank (ZMod 2) V - 2 * k := by
      have := finrank_polarRadical_add_polarRank Q
      omega
    rw [hfr_rad]
    have hexp : Module.finrank (ZMod 2) V - 2 * k + k = Module.finrank (ZMod 2) V - k := by omega
    let s : ℤ := ∏ i : Fin k, (-1 : ℤ) ^
      ((Q (b₀ (Sum.inl i)).1 + φ (b₀ (Sum.inl i)).1) *
        (Q (b₀ (Sum.inr i)).1 + φ (b₀ (Sum.inr i)).1)).val
    have hs : s = 1 ∨ s = -1 := by
      have hsq : s ^ 2 = 1 := by
        dsimp [s]
        rw [← Finset.prod_pow]
        refine Finset.prod_eq_one fun i _ ↦ ?_
        rw [← pow_mul, mul_comm _ 2, pow_mul]
        norm_num
      exact sq_eq_one_iff.mp hsq
    have hprod : (2 : ℤ) ^ (Module.finrank (ZMod 2) V - 2 * k) * ((2 : ℤ) ^ k * s) =
        s * (2 : ℤ) ^ (Module.finrank (ZMod 2) V - k) := by
      calc (2 : ℤ) ^ (Module.finrank (ZMod 2) V - 2 * k) * ((2 : ℤ) ^ k * s)
          = s * ((2 : ℤ) ^ (Module.finrank (ZMod 2) V - 2 * k) * (2 : ℤ) ^ k) := by ring
        _ = s * (2 : ℤ) ^ (Module.finrank (ZMod 2) V - k) := by rw [← pow_add, hexp]
    change (2 : ℤ) ^ (Module.finrank (ZMod 2) V - 2 * k) * ((2 : ℤ) ^ k * s) = 0 ∨ _
    rw [hprod]
    rcases hs with hs1 | hs1
    · right; left; simp [hs1]
    · right; right; simp [hs1]
  · left
    simp

private theorem quadWalsh_counts_aux {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (Q : QuadraticForm (ZMod 2) V) {k : ℕ} (hk : 1 ≤ k) (heven : polarRank Q = 2 * k) :
    Nat.card {φ : Module.Dual (ZMod 2) V // quadWalsh Q φ = 0} =
        2 ^ Module.finrank (ZMod 2) V - 2 ^ (2 * k) ∧
      Nat.card {φ : Module.Dual (ZMod 2) V //
          quadWalsh Q φ = (2 : ℤ) ^ (Module.finrank (ZMod 2) V - k)} =
        2 ^ (2 * k - 1) + 2 ^ (k - 1) ∧
      Nat.card {φ : Module.Dual (ZMod 2) V //
          quadWalsh Q φ = -((2 : ℤ) ^ (Module.finrank (ZMod 2) V - k))} =
        2 ^ (2 * k - 1) - 2 ^ (k - 1) := by
  classical
  have hfin_dual : Finite (Module.Dual (ZMod 2) V) :=
    Finite.of_injective (fun φ : Module.Dual (ZMod 2) V ↦ (φ : V → ZMod 2)) DFunLike.coe_injective
  have : Fintype (Module.Dual (ZMod 2) V) := Fintype.ofFinite _
  let m := Module.finrank (ZMod 2) V
  have hle : 2 * k ≤ m := by
    have := finrank_polarRadical_add_polarRank Q
    omega
  let A : ℤ := (2 : ℤ) ^ (m - k)
  have hA_pos : 0 < A := by positivity
  let S0 := Finset.univ.filter fun φ : Module.Dual (ZMod 2) V ↦ quadWalsh Q φ = 0
  let Sp := Finset.univ.filter fun φ : Module.Dual (ZMod 2) V ↦ quadWalsh Q φ = A
  let Sm := Finset.univ.filter fun φ : Module.Dual (ZMod 2) V ↦ quadWalsh Q φ = -A
  have hdisj0p : Disjoint S0 Sp := Finset.disjoint_left.mpr fun φ h0 hp ↦ by
    linarith [(Finset.mem_filter.mp h0).2, (Finset.mem_filter.mp hp).2]
  have hdisj0m : Disjoint S0 Sm := Finset.disjoint_left.mpr fun φ h0 hm ↦ by
    linarith [(Finset.mem_filter.mp h0).2, (Finset.mem_filter.mp hm).2]
  have hdisjpm : Disjoint Sp Sm := Finset.disjoint_left.mpr fun φ hp hm ↦ by
    linarith [(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hm).2]
  have hunion : S0 ∪ (Sp ∪ Sm) = Finset.univ := by
    ext φ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      S0, Sp, Sm, A]
    exact quadWalsh_mem_spectrum Q heven φ
  have hcard_dual : Fintype.card (Module.Dual (ZMod 2) V) = 2 ^ m := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := Module.Dual (ZMod 2) V)
    rw [ZMod.card, Subspace.dual_finrank_eq] at hc
    exact hc
  have hdisj_all : Disjoint S0 (Sp ∪ Sm) := Finset.disjoint_union_right.mpr ⟨hdisj0p, hdisj0m⟩
  have heq0 : (#S0 : ℤ) + (#Sp : ℤ) + (#Sm : ℤ) = (2 : ℤ) ^ m := by
    have hc : #(S0 ∪ (Sp ∪ Sm)) = #S0 + (#Sp + #Sm) := by
      rw [Finset.card_union_of_disjoint hdisj_all, Finset.card_union_of_disjoint hdisjpm]
    rw [hunion, Finset.card_univ, hcard_dual] at hc
    zify at hc
    linarith
  have heq1 : A * ((#Sp : ℤ) - (#Sm : ℤ)) = (2 : ℤ) ^ m := by
    have hs := sum_quadWalsh_eq_aux Q
    rw [← hunion, Finset.sum_union hdisj_all, Finset.sum_union hdisjpm] at hs
    have hs0 : ∑ φ ∈ S0, quadWalsh Q φ = 0 :=
      Finset.sum_eq_zero fun φ hφ ↦ (Finset.mem_filter.mp hφ).2
    have hsp : ∑ φ ∈ Sp, quadWalsh Q φ = (#Sp : ℤ) * A := by
      rw [Finset.sum_congr rfl fun φ hφ ↦ (Finset.mem_filter.mp hφ).2, Finset.sum_const,
        nsmul_eq_mul]
    have hsm : ∑ φ ∈ Sm, quadWalsh Q φ = (#Sm : ℤ) * (-A) := by
      rw [Finset.sum_congr rfl fun φ hφ ↦ (Finset.mem_filter.mp hφ).2, Finset.sum_const,
        nsmul_eq_mul]
    rw [hs0, hsp, hsm] at hs
    linarith
  have heq2 : A ^ 2 * ((#Sp : ℤ) + (#Sm : ℤ)) = (2 : ℤ) ^ (2 * m) := by
    have hs := sum_quadWalsh_sq_eq_aux Q
    rw [← hunion, Finset.sum_union hdisj_all, Finset.sum_union hdisjpm] at hs
    have hs0 : ∑ φ ∈ S0, quadWalsh Q φ ^ 2 = 0 :=
      Finset.sum_eq_zero fun φ hφ ↦ by simp [(Finset.mem_filter.mp hφ).2]
    have hsp : ∑ φ ∈ Sp, quadWalsh Q φ ^ 2 = (#Sp : ℤ) * A ^ 2 := by
      rw [Finset.sum_congr rfl fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2],
        Finset.sum_const, nsmul_eq_mul]
    have hsm : ∑ φ ∈ Sm, quadWalsh Q φ ^ 2 = (#Sm : ℤ) * A ^ 2 := by
      rw [Finset.sum_congr rfl fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2, neg_sq],
        Finset.sum_const, nsmul_eq_mul]
    rw [hs0, hsp, hsm] at hs
    linarith
  have hdiff : (#Sp : ℤ) - (#Sm : ℤ) = (2 : ℤ) ^ k := by
    have hpow : (2 : ℤ) ^ m = A * (2 : ℤ) ^ k := by
      dsimp [A]
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow] at heq1
    exact mul_left_cancel₀ hA_pos.ne' heq1
  have hsum_pm : (#Sp : ℤ) + (#Sm : ℤ) = (2 : ℤ) ^ (2 * k) := by
    have hpow : (2 : ℤ) ^ (2 * m) = A ^ 2 * (2 : ℤ) ^ (2 * k) := by
      dsimp [A]
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [hpow] at heq2
    exact mul_left_cancel₀ (pow_ne_zero 2 hA_pos.ne') heq2
  have h2k : (2 : ℤ) ^ (2 * k) = 2 * (2 : ℤ) ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ']
  have hk1 : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hSp : (#Sp : ℤ) = (2 : ℤ) ^ (2 * k - 1) + (2 : ℤ) ^ (k - 1) := by linarith
  have hSm : (#Sm : ℤ) = (2 : ℤ) ^ (2 * k - 1) - (2 : ℤ) ^ (k - 1) := by linarith
  have hS0 : (#S0 : ℤ) = (2 : ℤ) ^ m - (2 : ℤ) ^ (2 * k) := by linarith
  have hle_k : 2 ^ (k - 1) ≤ 2 ^ (2 * k - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hle_m : 2 ^ (2 * k) ≤ 2 ^ m :=
    Nat.pow_le_pow_right (by omega) hle
  have hc0 : Nat.card {φ : Module.Dual (ZMod 2) V // quadWalsh Q φ = 0} = #S0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcp : Nat.card {φ : Module.Dual (ZMod 2) V // quadWalsh Q φ = A} = #Sp := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcm : Nat.card {φ : Module.Dual (ZMod 2) V // quadWalsh Q φ = -A} = #Sm := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hc0, hcp, hcm]
  refine ⟨?_, ?_, ?_⟩
  · have hle_m' : 2 ^ (2 * k) ≤ 2 ^ Module.finrank (ZMod 2) V := hle_m
    zify [hle_m']; exact hS0
  · zify; exact hSp
  · zify [hle_k]; exact hSm

/-- **Zero-Walsh multiplicity of a quadratic form over `ZMod 2`**:
if `polarRank Q = 2 * k`, then `Nat.card {φ | quadWalsh Q φ = 0} = 2^m - 2^(2k)`. -/
theorem natCard_quadWalsh_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (Q : QuadraticForm (ZMod 2) V) {k : ℕ} (heven : polarRank Q = 2 * k) :
    Nat.card {φ : Module.Dual (ZMod 2) V // quadWalsh Q φ = 0} =
      2 ^ Module.finrank (ZMod 2) V - 2 ^ (2 * k) := by
  classical
  have hfin_dual : Finite (Module.Dual (ZMod 2) V) :=
    Finite.of_injective (fun φ : Module.Dual (ZMod 2) V ↦ (φ : V → ZMod 2)) DFunLike.coe_injective
  have : Fintype (Module.Dual (ZMod 2) V) := Fintype.ofFinite _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    let m := Module.finrank (ZMod 2) V
    have hrad_top : polarRadical Q = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have h := finrank_polarRadical_add_polarRank Q
      omega
    have hcard_dual : Fintype.card (Module.Dual (ZMod 2) V) = 2 ^ m := by
      have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := Module.Dual (ZMod 2) V)
      rw [ZMod.card, Subspace.dual_finrank_eq] at hc
      exact hc
    let LQ : Module.Dual (ZMod 2) V :=
      { toFun := fun v ↦ Q v
        map_add' := fun u v ↦
          map_add_of_mem_polarRadical_left (hrad_top ▸ Submodule.mem_top) v
        map_smul' := fun c v ↦ by
          have hc2_all : ∀ a : ZMod 2, a * a = a := by decide
          have hc2 : c * c = c := hc2_all c
          simp [Q.map_smul, smul_eq_mul, hc2] }
    have hadd_zero : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
    have hself_zero : ∀ a : ZMod 2, a + a = 0 := by decide
    have hval : ∀ φ : Module.Dual (ZMod 2) V,
        quadWalsh Q φ = if φ = LQ then (2 : ℤ) ^ m else 0 := by
      intro φ
      have hsum := sum_linear_sign_zmod_two (LQ + φ)
      have heq : (LQ + φ = 0) ↔ φ = LQ := by
        constructor <;> intro h
        · ext v
          exact hadd_zero (LQ v) (φ v) (LinearMap.congr_fun h v)
        · subst h
          ext v
          exact hself_zero (LQ v)
      rw [heq] at hsum
      exact hsum
    simp_rw [hval]
    have hpos : (2 : ℤ) ^ m ≠ 0 := by positivity
    have hfilt : (Finset.univ.filter fun φ : Module.Dual (ZMod 2) V ↦
        (if φ = LQ then (2 : ℤ) ^ m else 0) = 0) = Finset.univ.erase LQ := by
      ext φ
      by_cases hφ : φ = LQ <;> simp [hφ, hpos]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ LQ), Finset.card_univ, hcard_dual]
    rfl
  · exact (quadWalsh_counts_aux Q hk heven).1

/-- **Positive-Walsh multiplicity of a quadratic form over `ZMod 2`**:
if `polarRank Q = 2 * k` with `1 ≤ k`, then
`Nat.card {φ | quadWalsh Q φ = 2^(m - k)} = 2^(2k - 1) + 2^(k - 1)`. -/
theorem natCard_quadWalsh_eq_pos {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (Q : QuadraticForm (ZMod 2) V) {k : ℕ} (hk : 1 ≤ k) (heven : polarRank Q = 2 * k) :
    Nat.card {φ : Module.Dual (ZMod 2) V //
        quadWalsh Q φ = (2 : ℤ) ^ (Module.finrank (ZMod 2) V - k)} =
      2 ^ (2 * k - 1) + 2 ^ (k - 1) := by
  exact (quadWalsh_counts_aux Q hk heven).2.1

/-- **Negative-Walsh multiplicity of a quadratic form over `ZMod 2`**:
if `polarRank Q = 2 * k` with `1 ≤ k`, then
`Nat.card {φ | quadWalsh Q φ = -2^(m - k)} = 2^(2k - 1) - 2^(k - 1)`. -/
theorem natCard_quadWalsh_eq_neg {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (Q : QuadraticForm (ZMod 2) V) {k : ℕ} (hk : 1 ≤ k) (heven : polarRank Q = 2 * k) :
    Nat.card {φ : Module.Dual (ZMod 2) V //
        quadWalsh Q φ = -((2 : ℤ) ^ (Module.finrank (ZMod 2) V - k))} =
      2 ^ (2 * k - 1) - 2 ^ (k - 1) := by
  exact (quadWalsh_counts_aux Q hk heven).2.2

/-- Non-degeneracy witness: the hyperbolic quadratic form `(x, y) ↦ x * y` on `ZMod 2 × ZMod 2`
lives on a `[Nontrivial]` carrier and achieves polar rank `2`. -/
private theorem witness_hyperbolic_zmod_two :
    Nontrivial (ZMod 2 × ZMod 2) ∧
      ∃ Q : QuadraticForm (ZMod 2) (ZMod 2 × ZMod 2), polarRank Q = 2 ∧ quadWalsh Q 0 = 2 := by
  refine ⟨inferInstance, ?_⟩
  let Q : QuadraticForm (ZMod 2) (ZMod 2 × ZMod 2) :=
    QuadraticMap.linMulLin (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))
      (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))
  refine ⟨Q, ?_, ?_⟩
  · have hrad : polarRadical Q = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro p hp
      have h10 : polar Q p (1, 0) = 0 := mem_polarRadical.mp hp (1, 0)
      have h01 : polar Q p (0, 1) = 0 := mem_polarRadical.mp hp (0, 1)
      have h10' : (p.1 + 1) * p.2 - p.1 * p.2 = 0 := by
        simpa [Q, polar, LinearMap.fst_apply, LinearMap.snd_apply] using h10
      have h01' : p.1 * (p.2 + 1) - p.1 * p.2 = 0 := by
        simpa [Q, polar, LinearMap.fst_apply, LinearMap.snd_apply] using h01
      have hp1 : p.1 = 0 := by linear_combination h01'
      have hp2 : p.2 = 0 := by linear_combination h10'
      exact Prod.ext hp1 hp2
    have hfr : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 := by
      simp [Module.finrank_prod]
    rw [polarRank_def, hrad, finrank_bot, hfr]
  · rw [quadWalsh_def]
    decide

end CharacteristicTwo

end PaperLib.InformationTheory.Coding
