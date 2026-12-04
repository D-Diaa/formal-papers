module

public import PaperLib.AlgebraicGeometry.ArtinModuli.HenselPolyRing
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation

import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Weierstrass Division Lift and Hensel–Newton Approximation Step

This module provides the core inductive lifting machinery for Artin's (1969) approximation theorem
over `henselPolyRing V n`: elementary congruence and distinguished-polynomial helpers, transport of
`ArtinApproxAt` to `Finite`-indexed systems, unit-Jacobian Hensel–Newton approximation, and the
Weierstrass division inductive lifting step `n → n + 1`.

## Main declarations

- Congruence and local helpers: `TauCeti.AlgebraicGeometry.hom_eval₂Hom`,
  `TauCeti.AlgebraicGeometry.eval_map_eq_eval₂Hom`,
  `TauCeti.AlgebraicGeometry.eval₂Hom_sub_eval₂Hom_mem_ideal`,
  `TauCeti.AlgebraicGeometry.finSuccEquiv_polyToSeries`,
  `TauCeti.AlgebraicGeometry.isDistinguishedAt_pow`,
  `TauCeti.AlgebraicGeometry.powerSeries_mem_pow_of_forall_coeff_mem_pow`,
  `TauCeti.AlgebraicGeometry.isUnit_add_mem_maximalIdeal`,
  `TauCeti.AlgebraicGeometry.map_maximalIdeal_pow_ringEquiv`.
- Inductive approximation and lifting: `TauCeti.AlgebraicGeometry.ArtinApproxAt`,
  `TauCeti.AlgebraicGeometry.artin_approx_fintype`,
  `TauCeti.AlgebraicGeometry.hensel_newton_unit_det`,
  `TauCeti.AlgebraicGeometry.hensel_step_weierstrass_lift`.
-/

@[expose] public section

open IsLocalRing

universe u

namespace TauCeti.AlgebraicGeometry

section BasicCongruence

/-- Naturality of `MvPolynomial.eval₂Hom` under postcomposition by a ring homomorphism. -/
theorem hom_eval₂Hom {R S T σ : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : S →+* T) (g : R →+* S) (x : σ → S) (p : MvPolynomial σ R) :
    f (MvPolynomial.eval₂Hom g x p) = MvPolynomial.eval₂Hom (f.comp g) (fun i ↦ f (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, MvPolynomial.eval₂Hom_X', hp]

/-- Evaluates a mapped multivariate polynomial as `MvPolynomial.eval₂Hom`. -/
theorem eval_map_eq_eval₂Hom {R S σ : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (w : σ → S) (p : MvPolynomial σ R) :
    MvPolynomial.eval w (MvPolynomial.map f p) = MvPolynomial.eval₂Hom f w p :=
  MvPolynomial.eval_map f w p

/-- If `a ν - b ν ∈ I` for every variable `ν`, then `eval₂Hom φ a P - eval₂Hom φ b P ∈ I`
for every multivariate polynomial `P`. -/
theorem eval₂Hom_sub_eval₂Hom_mem_ideal {R S σ : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (I : Ideal S) {a b : σ → S} (hab : ∀ ν, a ν - b ν ∈ I)
    (P : MvPolynomial σ R) :
    MvPolynomial.eval₂Hom φ a P - MvPolynomial.eval₂Hom φ b P ∈ I := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
    have hEq : MvPolynomial.eval₂Hom φ a (p + q) - MvPolynomial.eval₂Hom φ b (p + q) =
        (MvPolynomial.eval₂Hom φ a p - MvPolynomial.eval₂Hom φ b p) +
        (MvPolynomial.eval₂Hom φ a q - MvPolynomial.eval₂Hom φ b q) := by
      simp only [map_add]; ring
    rw [hEq]
    exact I.add_mem hp hq
  | mul_X p j hp =>
    have hEq : MvPolynomial.eval₂Hom φ a (p * MvPolynomial.X j) -
          MvPolynomial.eval₂Hom φ b (p * MvPolynomial.X j) =
        (MvPolynomial.eval₂Hom φ a p - MvPolynomial.eval₂Hom φ b p) * a j +
        MvPolynomial.eval₂Hom φ b p * (a j - b j) := by
      simp only [map_mul, MvPolynomial.eval₂Hom_X']; ring
    rw [hEq]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hab j))

/-- Compatibility of `MvPowerSeries.finSuccEquiv` with `polyToSeries`. -/
theorem finSuccEquiv_polyToSeries {V Λ : Type u} [CommRing V] [IsLocalRing V]
    [CommRing Λ] [IsLocalRing Λ] [Algebra V Λ] [IsLocalHom (algebraMap V Λ)]
    [IsAdicComplete (maximalIdeal Λ) Λ] {n : ℕ} (p : MvPolynomial (Fin (n + 1)) V) :
    MvPowerSeries.finSuccEquiv Λ n (polyToSeries V Λ (n + 1) p) =
      (((MvPolynomial.finSuccEquiv V n p).map (polyToSeries V Λ n)) :
        PowerSeries (MvPowerSeries (Fin n) Λ)) := by
  rw [← henselToSeries_polyToHensel V Λ, ← henselPolyStepEval_finSuccEquiv V p,
    finSuccEquiv_henselToSeries_henselPolyStepEval V, Polynomial.map_map,
    henselToSeries_comp_polyToHensel]

/-- Any natural power of a distinguished polynomial is distinguished. -/
theorem isDistinguishedAt_pow {R : Type*} [CommRing R] {I : Ideal R}
    {w : Polynomial R} (hw : w.IsDistinguishedAt I) (k : ℕ) :
    (w ^ k).IsDistinguishedAt I := by
  induction k with
  | zero =>
    refine ⟨⟨fun {i} hi ↦ ?_⟩, Polynomial.monic_one⟩
    simp at hi
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hw

/-- If every coefficient of `f : PowerSeries R` lies in `maximalIdeal R ^ c`, then `f` lies in
`maximalIdeal (PowerSeries R) ^ c`. -/
theorem powerSeries_mem_pow_of_forall_coeff_mem_pow {R : Type u} [CommRing R] [IsLocalRing R]
    (c : ℕ) (f : PowerSeries R) (hf : ∀ j : ℕ, PowerSeries.coeff j f ∈ maximalIdeal R ^ c) :
    f ∈ maximalIdeal (PowerSeries R) ^ c :=
  mem_pow_maximalIdeal_of_coeff_mem c f fun j _ ↦
    Ideal.pow_le_pow_right (Nat.sub_le c j) (hf j)

/-- Adding an element of the maximal ideal to a unit in a local ring yields a unit. -/
theorem isUnit_add_mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    {u m : R} (hu : IsUnit u) (hm : m ∈ maximalIdeal R) : IsUnit (u + m) := by
  by_contra hnot
  have hmem : u + m ∈ maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).mpr hnot
  have hu_mem : u ∈ maximalIdeal R := by
    have hsub := Ideal.sub_mem _ hmem hm
    rwa [add_sub_cancel_right] at hsub
  exact ((IsLocalRing.mem_maximalIdeal _).mp hu_mem) hu

/-- A ring equivalence between local rings preserves all powers of the maximal ideal. -/
theorem map_maximalIdeal_pow_ringEquiv {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (e : R ≃+* S) (c : ℕ) (x : R) :
    x ∈ maximalIdeal R ^ c ↔ e x ∈ maximalIdeal S ^ c := by
  have hmap : (maximalIdeal R).map e.toRingHom = maximalIdeal S := by
    apply IsLocalRing.eq_maximalIdeal
    exact Ideal.IsMaximal.map_of_surjective_of_ker_le e.surjective (by
      intro a ha
      rw [RingHom.mem_ker] at ha
      have h0 : a = 0 := e.injective (by simpa using ha)
      rw [h0]; exact Ideal.zero_mem _)
  rw [← hmap, ← Ideal.map_pow]
  constructor
  · intro hx
    exact Ideal.mem_map_of_mem e.toRingHom hx
  · intro hx
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hx
    rcases hx with ⟨y, hy, hyx⟩
    have hEq : y = x := e.injective hyx
    rwa [← hEq]

/-- Artin approximation statement at dimension `n` for `henselPolyRing V n`. -/
def ArtinApproxAt (V Λ : Type u) [CommRing V] [IsLocalRing V]
    [CommRing Λ] [IsLocalRing Λ] [Algebra V Λ] [IsLocalHom (algebraMap V Λ)]
    [IsAdicComplete (maximalIdeal Λ) Λ] (n : ℕ) : Prop :=
  ∀ {m N : ℕ} (F : Fin m → MvPolynomial (Fin N) (henselPolyRing V n))
    (yHat : Fin N → MvPowerSeries (Fin n) Λ)
    (_hF : ∀ i, MvPolynomial.eval₂Hom (henselToSeries V Λ n) yHat (F i) = 0)
    (c : ℕ),
    ∃ y : Fin N → henselPolyRing V n,
      (∀ i, MvPolynomial.eval y (F i) = 0) ∧
      ∀ j, henselToSeries V Λ n (y j) - yHat j ∈ maximalIdeal (MvPowerSeries (Fin n) Λ) ^ c

/-- Transports `ArtinApproxAt V Λ n` from `Fin`-indexed systems to arbitrary `Finite`-indexed
systems. -/
theorem artin_approx_fintype {V Λ : Type u} [CommRing V] [IsLocalRing V]
    [CommRing Λ] [IsLocalRing Λ] [Algebra V Λ] [IsLocalHom (algebraMap V Λ)]
    [IsAdicComplete (maximalIdeal Λ) Λ] {n : ℕ} (hApprox : ArtinApproxAt V Λ n)
    {κ ι : Type*} [Finite κ] [Finite ι]
    (F : κ → MvPolynomial ι (henselPolyRing V n))
    (yHat : ι → MvPowerSeries (Fin n) Λ)
    (hF : ∀ i, MvPolynomial.eval₂Hom (henselToSeries V Λ n) yHat (F i) = 0)
    (c : ℕ) :
    ∃ y : ι → henselPolyRing V n,
      (∀ i, MvPolynomial.eval y (F i) = 0) ∧
      ∀ j, henselToSeries V Λ n (y j) - yHat j ∈ maximalIdeal (MvPowerSeries (Fin n) Λ) ^ c := by
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : Fintype ι := Fintype.ofFinite ι
  let eκ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let F' : Fin (Fintype.card κ) → MvPolynomial (Fin (Fintype.card ι)) (henselPolyRing V n) :=
    fun i ↦ MvPolynomial.rename eι (F (eκ.symm i))
  let yHat' : Fin (Fintype.card ι) → MvPowerSeries (Fin n) Λ := fun j ↦ yHat (eι.symm j)
  have hF' : ∀ i, MvPolynomial.eval₂Hom (henselToSeries V Λ n) yHat' (F' i) = 0 := by
    intro i
    change MvPolynomial.eval₂Hom (henselToSeries V Λ n) yHat'
      (MvPolynomial.rename eι (F (eκ.symm i))) = 0
    rw [MvPolynomial.eval₂Hom_rename]
    have hcomp : yHat' ∘ eι = yHat := by
      funext j
      simp [yHat']
    rw [hcomp]
    exact hF (eκ.symm i)
  obtain ⟨y', hy'_eq, hy'_mod⟩ := hApprox F' yHat' hF' c
  refine ⟨fun j ↦ y' (eι j), ?_, ?_⟩
  · intro i
    have h1 := hy'_eq (eκ i)
    change MvPolynomial.eval y' (MvPolynomial.rename eι (F (eκ.symm (eκ i)))) = 0 at h1
    rw [eκ.symm_apply_apply, MvPolynomial.eval_rename] at h1
    exact h1
  · intro j
    have h1 := hy'_mod (eι j)
    simpa [yHat'] using h1

end BasicCongruence

section HenselUnitNewton

/-- **Unit-Jacobian Hensel–Newton Approximation**: if a polynomial system `g` over
`MvPolynomial (Fin n) V` has a formal solution `z : Fin M → MvPowerSeries (Fin n) Λ` at which the
Jacobian minor on `σ` is a unit in `MvPowerSeries (Fin n) Λ`, then `z` can be approximated modulo
`𝔪 ^ c` by an exact solution `w : Fin M → henselPolyRing V n`. -/
theorem hensel_newton_unit_det {V Λ : Type u} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    [Algebra V Λ] [IsLocalHom (algebraMap V Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    (ϖ : V) (hϖ : Irreducible ϖ) (hϖΛ : Irreducible (algebraMap V Λ ϖ))
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap V Λ)))
    {n M h : ℕ} (σ : Fin h ↪ Fin M)
    (g : Fin h → MvPolynomial (Fin M) (MvPolynomial (Fin n) V))
    (z : Fin M → MvPowerSeries (Fin n) Λ)
    (hg : ∀ i, MvPolynomial.eval₂Hom (polyToSeries V Λ n) z (g i) = 0)
    (hdet : IsUnit (MvPolynomial.eval₂Hom (polyToSeries V Λ n) z
      (Matrix.det (Matrix.of fun i j : Fin h ↦ MvPolynomial.pderiv (σ j) (g i)))))
    (c : ℕ) :
    ∃ w : Fin M → henselPolyRing V n,
      (∀ i, MvPolynomial.eval₂Hom (polyToHensel V n) w (g i) = 0) ∧
      ∀ ν, henselToSeries V Λ n (w ν) - z ν ∈ maximalIdeal (MvPowerSeries (Fin n) Λ) ^ c := by
  classical
  let A := henselPolyRing V n
  let S := MvPowerSeries (Fin n) Λ
  have : IsDomain A := isDomain_henselPolyRing ϖ hϖ hϖΛ hres n
  let c' : ℕ := max c 1
  have hc'_pos : 1 ≤ c' := le_max_right c 1
  have hc'_ge : c ≤ c' := le_max_left c 1
  let gH : Fin h → MvPolynomial (Fin M) A := fun i ↦ MvPolynomial.map (polyToHensel V n) (g i)
  let detP : MvPolynomial (Fin M) (MvPolynomial (Fin n) V) :=
    Matrix.det (Matrix.of fun i j : Fin h ↦ MvPolynomial.pderiv (σ j) (g i))
  have hser_eval : ∀ (w : Fin M → A) (Q : MvPolynomial (Fin M) (MvPolynomial (Fin n) V)),
      henselToSeries V Λ n (MvPolynomial.eval w (MvPolynomial.map (polyToHensel V n) Q)) =
        MvPolynomial.eval₂Hom (polyToSeries V Λ n) (fun ν ↦ henselToSeries V Λ n (w ν)) Q := by
    intro w Q
    rw [eval_map_eq_eval₂Hom, hom_eval₂Hom, henselToSeries_comp_polyToHensel]
  choose w₀ hw₀ using fun ν : Fin M ↦
    exists_henselToSeries_sub_mem_pow ϖ hϖ hϖΛ hres (n := n) (k := c') (z ν)
  let d₀ : A := Matrix.det (Matrix.of fun i j : Fin h ↦
    MvPolynomial.eval w₀ (MvPolynomial.pderiv (σ j) (gH i)))
  have hd₀_eq : d₀ = MvPolynomial.eval w₀ (MvPolynomial.map (polyToHensel V n) detP) := by
    change Matrix.det (Matrix.of fun i j : Fin h ↦
        MvPolynomial.eval w₀ (MvPolynomial.pderiv (σ j) (gH i))) =
      MvPolynomial.eval w₀ (MvPolynomial.map (polyToHensel V n) detP)
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    simp [gH, MvPolynomial.pderiv_map]
  have hd₀_ser_sub :
      henselToSeries V Λ n d₀ - MvPolynomial.eval₂Hom (polyToSeries V Λ n) z detP ∈
        maximalIdeal S ^ c' := by
    rw [hd₀_eq, hser_eval]
    exact eval₂Hom_sub_eval₂Hom_mem_ideal (polyToSeries V Λ n) (maximalIdeal S ^ c') hw₀ detP
  have hd₀_ser_unit : IsUnit (henselToSeries V Λ n d₀) := by
    have hsplit : henselToSeries V Λ n d₀ =
        MvPolynomial.eval₂Hom (polyToSeries V Λ n) z detP +
        (henselToSeries V Λ n d₀ - MvPolynomial.eval₂Hom (polyToSeries V Λ n) z detP) := by ring
    rw [hsplit]
    exact isUnit_add_mem_maximalIdeal hdet
      (Ideal.pow_le_self (by omega) hd₀_ser_sub)
  have hd₀_unit : IsUnit d₀ := isUnit_of_map_unit (henselToSeries V Λ n) d₀ hd₀_ser_unit
  have hd₀_ne : d₀ ≠ 0 := hd₀_unit.ne_zero
  have hg₀ : ∀ i : Fin h, ∃ a ∈ maximalIdeal A ^ c',
      MvPolynomial.eval w₀ (gH i) = d₀ ^ 2 * a := by
    intro i
    have hmemS : henselToSeries V Λ n (MvPolynomial.eval w₀ (gH i)) ∈ maximalIdeal S ^ c' := by
      have h1 : henselToSeries V Λ n (MvPolynomial.eval w₀ (gH i)) =
          MvPolynomial.eval₂Hom (polyToSeries V Λ n) (fun ν ↦ henselToSeries V Λ n (w₀ ν)) (g i) -
            MvPolynomial.eval₂Hom (polyToSeries V Λ n) z (g i) := by
        rw [hg i, sub_zero]
        exact hser_eval w₀ (g i)
      rw [h1]
      exact eval₂Hom_sub_eval₂Hom_mem_ideal (polyToSeries V Λ n) (maximalIdeal S ^ c') hw₀ (g i)
    have hmemA : MvPolynomial.eval w₀ (gH i) ∈ maximalIdeal A ^ c' :=
      (henselToSeries_mem_pow_iff ϖ hϖ hϖΛ hres _).mp hmemS
    let u := hd₀_unit.unit
    refine ⟨↑(u ^ 2)⁻¹ * MvPolynomial.eval w₀ (gH i), Ideal.mul_mem_left _ _ hmemA, ?_⟩
    have hu_eq : d₀ ^ 2 = (↑(u ^ 2) : A) := by simp [u]
    rw [hu_eq, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  obtain ⟨w, hw_eq, hw_mod⟩ := tougeron_hensel_newton gH σ w₀
    (J := maximalIdeal A ^ c') (Ideal.pow_le_self (by omega)) ⟨c', le_rfl⟩ hd₀_ne hg₀
  refine ⟨w, ?_, ?_⟩
  · intro i
    have h1 := hw_eq i
    rwa [MvPolynomial.eval_map] at h1
  · intro ν
    have hdiffA : w ν - w₀ ν ∈ maximalIdeal A ^ c' := Ideal.mul_le_right (hw_mod ν)
    have hdiffS : henselToSeries V Λ n (w ν) - henselToSeries V Λ n (w₀ ν) ∈
        maximalIdeal S ^ c' := by
      rw [← map_sub]
      exact (henselToSeries_mem_pow_iff ϖ hϖ hϖΛ hres _).mpr hdiffA
    have hsum : henselToSeries V Λ n (w ν) - z ν =
        (henselToSeries V Λ n (w ν) - henselToSeries V Λ n (w₀ ν)) +
        (henselToSeries V Λ n (w₀ ν) - z ν) := by ring
    rw [hsum]
    exact Ideal.pow_le_pow_right hc'_ge (Ideal.add_mem _ hdiffS (hw₀ ν))

end HenselUnitNewton

section WeierstrassInductiveStep

private abbrev LiftVar (d_ω M D_r h D_a D_v : ℕ) : Type :=
  Fin d_ω ⊕ (Fin M × Fin D_r) ⊕ (Fin h × Fin D_a) ⊕ Fin D_v

private abbrev LiftEq (h B_deg : ℕ) : Type := (Fin h × Fin B_deg) ⊕ Fin B_deg

private theorem finset_sum_coeff {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → Polynomial R) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m :=
  map_sum (Polynomial.lcoeff R m) f s

private theorem poly_eq_sum_fin {R : Type*} [CommRing R] (p : Polynomial R) {D : ℕ}
    (hD : p.natDegree < D) :
    p = ∑ t : Fin D, Polynomial.C (p.coeff t.1) * Polynomial.X ^ t.1 := by
  ext m
  rw [finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m < D
  · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin D)]
    · simp
    · intro b _ hne
      have hval : m ≠ b.1 := fun h ↦ hne (Fin.ext h.symm)
      simp [hval]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_zero]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hD (Nat.le_of_not_lt hm))
    · intro b _
      have hne : m ≠ b.1 := by omega
      simp [hne]

private theorem monic_poly_eq_X_pow_add_sum_fin {R : Type*} [CommRing R] (p : Polynomial R)
    (hp : p.Monic) :
    p = Polynomial.X ^ p.natDegree +
      ∑ t : Fin p.natDegree, Polynomial.C (p.coeff t.1) * Polynomial.X ^ t.1 := by
  ext m
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m < p.natDegree
  · have hne : m ≠ p.natDegree := ne_of_lt hm
    rw [ite_eq_right hne, zero_add, Finset.sum_eq_single (⟨m, hm⟩ : Fin p.natDegree)]
    · simp
    · intro b _ hne'
      have hval : m ≠ b.1 := fun h ↦ hne' (Fin.ext h.symm)
      simp [hval]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_zero]
    · rw [add_zero]
      by_cases heq : m = p.natDegree
      · subst heq; simp [hp.coeff_natDegree]
      · rw [ite_eq_right heq]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · intro b _
      have hne : m ≠ b.1 := by omega
      simp [hne]

private theorem pow_sub_pow_mem_ideal {R : Type*} [CommRing R] (I : Ideal R)
    {a b : R} (hab : a - b ∈ I) (k : ℕ) : a ^ k - b ^ k ∈ I := by
  obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow a b k
  rw [hq]
  exact Ideal.mul_mem_right q I hab

/-- **Weierstrass Inductive Lifting Step (`n → n + 1`)**: given `ArtinApproxAt V Λ n`, a polynomial
system `g` over `MvPolynomial (Fin (n + 1)) V`, a formal solution
`z : Fin M → MvPowerSeries (Fin (n + 1)) Λ`, and a Weierstrass factorization
`finSuccEquiv Λ n (det J(z)) = ω * u` with `ω` distinguished of degree `≥ 1` and `u` a unit,
constructs an exact solution `w : Fin M → henselPolyRing V (n + 1)` approximating `z` modulo
`maximalIdeal ^ c`. -/
theorem hensel_step_weierstrass_lift {V Λ : Type u} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    [Algebra V Λ] [IsLocalHom (algebraMap V Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    (ϖ : V) (hϖ : Irreducible ϖ) (hϖΛ : Irreducible (algebraMap V Λ ϖ))
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap V Λ)))
    {n : ℕ} (ih : ArtinApproxAt V Λ n)
    {M h : ℕ} (σ : Fin h ↪ Fin M)
    (g : Fin h → MvPolynomial (Fin M) (MvPolynomial (Fin (n + 1)) V))
    (z : Fin M → MvPowerSeries (Fin (n + 1)) Λ)
    (hg : ∀ i, MvPolynomial.eval₂Hom (polyToSeries V Λ (n + 1)) z (g i) = 0)
    (ω : Polynomial (MvPowerSeries (Fin n) Λ))
    (u : PowerSeries (MvPowerSeries (Fin n) Λ))
    (hω : ω.IsDistinguishedAt (maximalIdeal (MvPowerSeries (Fin n) Λ)))
    (hω_pos : 1 ≤ ω.natDegree)
    (hu : IsUnit u)
    (hfac : MvPowerSeries.finSuccEquiv Λ n
      (MvPolynomial.eval₂Hom (polyToSeries V Λ (n + 1)) z
        (Matrix.det (Matrix.of fun i j : Fin h ↦ MvPolynomial.pderiv (σ j) (g i)))) =
      (ω : PowerSeries (MvPowerSeries (Fin n) Λ)) * u)
    (c : ℕ) :
    ∃ w : Fin M → henselPolyRing V (n + 1),
      (∀ i, MvPolynomial.eval₂Hom (polyToHensel V (n + 1)) w (g i) = 0) ∧
      ∀ ν, henselToSeries V Λ (n + 1) (w ν) - z ν ∈
        maximalIdeal (MvPowerSeries (Fin (n + 1)) Λ) ^ c := by
  classical
  let A_n := henselPolyRing V n
  let A := henselPolyRing V (n + 1)
  let R_n := MvPowerSeries (Fin n) Λ
  let S := MvPowerSeries (Fin (n + 1)) Λ
  let P_S := PowerSeries R_n
  let eS := MvPowerSeries.finSuccEquiv Λ n
  have : IsDomain A := isDomain_henselPolyRing ϖ hϖ hϖΛ hres (n + 1)
  have : Nontrivial R_n := Function.Injective.nontrivial MvPowerSeries.C_injective
  have : IsDomain R_n := NoZeroDivisors.to_isDomain R_n
  have : IsAdicComplete (maximalIdeal R_n) R_n := isAdicComplete_mvPowerSeries_fin n
  let c' : ℕ := max c 1
  have hc'_pos : 1 ≤ c' := le_max_right c 1
  have hc'_ge : c ≤ c' := le_max_left c 1
  let k : ℕ := c' + 2
  let detP : MvPolynomial (Fin M) (MvPolynomial (Fin (n + 1)) V) :=
    Matrix.det (Matrix.of fun i j : Fin h ↦ MvPolynomial.pderiv (σ j) (g i))
  -- Step 1: Weierstrass division of `z₁ ν = eS (z ν)` by `ω ^ k`.
  have hωk : (ω ^ k).IsDistinguishedAt (maximalIdeal R_n) := isDistinguishedAt_pow hω k
  have hωk_res : ((ω ^ k : Polynomial R_n) : P_S).map (IsLocalRing.residue R_n) ≠ 0 := by
    have h1 : PowerSeries.constantCoeff (1 : P_S) ∉ maximalIdeal R_n := by
      rw [PowerSeries.constantCoeff_one]
      exact (Ideal.ne_top_iff_one (maximalIdeal R_n)).mp (Ideal.IsMaximal.ne_top inferInstance)
    exact hωk.map_ne_zero_of_eq_mul ((ω ^ k : Polynomial R_n) : P_S) 1 h1 (mul_one _).symm
  let z₁ : Fin M → P_S := fun ν ↦ eS (z ν)
  have hdiv : ∀ ν : Fin M, ∃ (q : P_S) (r : Polynomial R_n),
      z₁ ν = ((ω ^ k : Polynomial R_n) : P_S) * q + (r : P_S) := fun ν ↦ by
    obtain ⟨q, r, H⟩ := PowerSeries.exists_isWeierstrassDivision (z₁ ν) hωk_res
    exact ⟨q, r, H.eq_mul_add⟩
  choose q r hqr using hdiv
  -- Step 2: Descend `eval₂Hom φ_R r (g i)` and `eval₂Hom φ_R r detP` into `Polynomial R_n`.
  let φ_R : MvPolynomial (Fin (n + 1)) V →+* Polynomial R_n :=
    (Polynomial.mapRingHom (polyToSeries V Λ n)).comp (MvPolynomial.finSuccEquiv V n).toRingHom
  have hcoe_φR : ∀ p : MvPolynomial (Fin (n + 1)) V,
      ((φ_R p : Polynomial R_n) : P_S) = eS (polyToSeries V Λ (n + 1) p) := fun p ↦
    (finSuccEquiv_polyToSeries p).symm
  have hcoe_evalR : ∀ Q : MvPolynomial (Fin M) (MvPolynomial (Fin (n + 1)) V),
      ((MvPolynomial.eval₂Hom φ_R r Q : Polynomial R_n) : P_S) =
        MvPolynomial.eval₂Hom (eS.toRingHom.comp (polyToSeries V Λ (n + 1)))
          (fun ν ↦ (r ν : P_S)) Q := by
    intro Q
    change Polynomial.coeToPowerSeries.ringHom (MvPolynomial.eval₂Hom φ_R r Q) = _
    rw [hom_eval₂Hom]
    have hcomp : Polynomial.coeToPowerSeries.ringHom.comp φ_R =
        eS.toRingHom.comp (polyToSeries V Λ (n + 1)) := RingHom.ext hcoe_φR
    rw [hcomp]
    rfl
  have hr_sub_z₁ : ∀ ν : Fin M,
      (r ν : P_S) - z₁ ν ∈ Ideal.span {((ω ^ k : Polynomial R_n) : P_S)} := by
    intro ν
    rw [Ideal.mem_span_singleton]
    refine ⟨-q ν, ?_⟩
    rw [hqr ν]
    ring
  have ha_ex : ∀ i : Fin h, ∃ ai : Polynomial R_n, MvPolynomial.eval₂Hom φ_R r (g i) = ω ^ k * ai :=
    fun i ↦ by
      have hsub := eval₂Hom_sub_eval₂Hom_mem_ideal
        (eS.toRingHom.comp (polyToSeries V Λ (n + 1)))
        (Ideal.span {((ω ^ k : Polynomial R_n) : P_S)}) hr_sub_z₁ (g i)
      have hz₁_zero : MvPolynomial.eval₂Hom (eS.toRingHom.comp (polyToSeries V Λ (n + 1)))
          z₁ (g i) = 0 := by
        have hc : MvPolynomial.eval₂Hom (eS.toRingHom.comp (polyToSeries V Λ (n + 1)))
            z₁ (g i) = eS (MvPolynomial.eval₂Hom (polyToSeries V Λ (n + 1)) z (g i)) := by
          exact (hom_eval₂Hom eS.toRingHom (polyToSeries V Λ (n + 1)) z (g i)).symm
        rw [hc, hg i, map_zero]
      rw [← hcoe_evalR, hz₁_zero, sub_zero, Ideal.mem_span_singleton] at hsub
      exact dvd_of_coe_dvd_of_isDistinguishedAt hωk hsub
  choose a ha using ha_ex
  have hv_ex : ∃ v : Polynomial R_n, MvPolynomial.eval₂Hom φ_R r detP = ω * v ∧
      IsUnit (v.coeff 0) := by
    have hsub := eval₂Hom_sub_eval₂Hom_mem_ideal
      (eS.toRingHom.comp (polyToSeries V Λ (n + 1)))
      (Ideal.span {((ω ^ k : Polynomial R_n) : P_S)}) hr_sub_z₁ detP
    have hdet_z₁ : MvPolynomial.eval₂Hom (eS.toRingHom.comp (polyToSeries V Λ (n + 1)))
        z₁ detP = (ω : P_S) * u := by
      have hc : MvPolynomial.eval₂Hom (eS.toRingHom.comp (polyToSeries V Λ (n + 1)))
          z₁ detP = eS (MvPolynomial.eval₂Hom (polyToSeries V Λ (n + 1)) z detP) :=
        (hom_eval₂Hom eS.toRingHom (polyToSeries V Λ (n + 1)) z detP).symm
      rw [hc, hfac]
    rw [← hcoe_evalR, hdet_z₁, Ideal.mem_span_singleton] at hsub
    rcases hsub with ⟨s_det, hs_det⟩
    have hcoe_det : ((MvPolynomial.eval₂Hom φ_R r detP : Polynomial R_n) : P_S) =
        (ω : P_S) * (u + ((ω ^ (c' + 1) : Polynomial R_n) : P_S) * s_det) := by
      have hpow : ((ω ^ k : Polynomial R_n) : P_S) =
          (ω : P_S) * ((ω ^ (c' + 1) : Polynomial R_n) : P_S) := by
        change ((ω ^ (c' + 1 + 1) : Polynomial R_n) : P_S) = _
        rw [pow_succ', Polynomial.coe_mul]
      calc ((MvPolynomial.eval₂Hom φ_R r detP : Polynomial R_n) : P_S)
          = (ω : P_S) * u + ((ω ^ k : Polynomial R_n) : P_S) * s_det := by
            rw [← hs_det]; ring
        _ = (ω : P_S) * (u + ((ω ^ (c' + 1) : Polynomial R_n) : P_S) * s_det) := by
            rw [hpow]; ring
    obtain ⟨v, hv⟩ := dvd_of_coe_dvd_of_isDistinguishedAt hω ⟨_, hcoe_det⟩
    refine ⟨v, hv, ?_⟩
    have hω_ne : (ω : P_S) ≠ 0 := by
      intro h0
      have hc := congrArg (PowerSeries.coeff ω.natDegree) h0
      rw [Polynomial.coeff_coe, hω.monic.coeff_natDegree, map_zero] at hc
      exact one_ne_zero hc
    have hv_ser : (v : P_S) = u + ((ω ^ (c' + 1) : Polynomial R_n) : P_S) * s_det := by
      apply mul_left_cancel₀ hω_ne
      rw [← Polynomial.coe_mul, ← hv, hcoe_det]
    have hv0 : v.coeff 0 = PowerSeries.constantCoeff u +
        (ω.coeff 0) ^ (c' + 1) * PowerSeries.constantCoeff s_det := by
      have h0 := congrArg PowerSeries.constantCoeff hv_ser
      simpa [map_add, map_mul, Polynomial.coe_pow] using h0
    rw [hv0]
    have hω0_mem : ω.coeff 0 ∈ maximalIdeal R_n := hω.mem (by omega)
    have hpow_mem : (ω.coeff 0) ^ (c' + 1) * PowerSeries.constantCoeff s_det ∈ maximalIdeal R_n :=
      Ideal.mul_mem_right _ _ (Ideal.pow_le_self (by omega) (Ideal.pow_mem_pow hω0_mem (c' + 1)))
    exact isUnit_add_mem_maximalIdeal (hu.map PowerSeries.constantCoeff) hpow_mem
  obtain ⟨v, hv, hv_unit⟩ := hv_ex
  -- Step 3: Generic polynomial encoding of `(ω, r, a, v)` over `A_n` and application of `ih`.
  let d_ω : ℕ := ω.natDegree
  let D_r : ℕ := (Finset.univ.sup fun ν : Fin M ↦ (r ν).natDegree) + 1
  let D_a : ℕ := (Finset.univ.sup fun i : Fin h ↦ (a i).natDegree) + 1
  let D_v : ℕ := v.natDegree + 1
  let T := MvPolynomial (LiftVar d_ω M D_r h D_a D_v) A_n
  let Ω_gen : Polynomial T := Polynomial.X ^ d_ω +
    ∑ t : Fin d_ω, Polynomial.C (MvPolynomial.X (Sum.inl t)) * Polynomial.X ^ t.1
  let R_gen : Fin M → Polynomial T := fun ν ↦
    ∑ t : Fin D_r, Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inl (ν, t)))) * Polynomial.X ^ t.1
  let A_gen : Fin h → Polynomial T := fun i ↦
    ∑ t : Fin D_a, Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (i, t))))) *
      Polynomial.X ^ t.1
  let V_gen : Polynomial T :=
    ∑ t : Fin D_v, Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr t)))) *
      Polynomial.X ^ t.1
  let φ_T : MvPolynomial (Fin (n + 1)) V →+* Polynomial T :=
    (Polynomial.mapRingHom (MvPolynomial.C.comp (polyToHensel V n))).comp
      (MvPolynomial.finSuccEquiv V n).toRingHom
  let E_g : Fin h → Polynomial T := fun i ↦
    MvPolynomial.eval₂Hom φ_T R_gen (g i) - Ω_gen ^ k * A_gen i
  let E_det : Polynomial T := MvPolynomial.eval₂Hom φ_T R_gen detP - Ω_gen * V_gen
  let B_deg : ℕ := (max (Finset.univ.sup fun i : Fin h ↦ (E_g i).natDegree) E_det.natDegree) + 1
  let sys : LiftEq h B_deg → T := fun eq ↦ match eq with
    | Sum.inl (i, t) => (E_g i).coeff t.1
    | Sum.inr t => E_det.coeff t.1
  let valHat : LiftVar d_ω M D_r h D_a D_v → R_n := fun x ↦ match x with
    | Sum.inl t => ω.coeff t.1
    | Sum.inr (Sum.inl (ν, t)) => (r ν).coeff t.1
    | Sum.inr (Sum.inr (Sum.inl (i, t))) => (a i).coeff t.1
    | Sum.inr (Sum.inr (Sum.inr t)) => v.coeff t.1
  let evHat : T →+* R_n := MvPolynomial.eval₂Hom (henselToSeries V Λ n) valHat
  have hevHat_X : ∀ x : LiftVar d_ω M D_r h D_a D_v, evHat (MvPolynomial.X x) = valHat x :=
    fun x ↦ MvPolynomial.eval₂Hom_X' _ _ _
  have hΩ_hat : Ω_gen.map evHat = ω := by
    simp only [Ω_gen, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, hevHat_X]
    exact (monic_poly_eq_X_pow_add_sum_fin ω hω.monic).symm
  have hR_hat : ∀ ν : Fin M, (R_gen ν).map evHat = r ν := fun ν ↦ by
    simp only [R_gen, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, hevHat_X]
    have hlt : (r ν).natDegree < D_r :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun ν ↦ (r ν).natDegree) (Finset.mem_univ ν))
    exact (poly_eq_sum_fin (r ν) hlt).symm
  have hA_hat : ∀ i : Fin h, (A_gen i).map evHat = a i := fun i ↦ by
    simp only [A_gen, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, hevHat_X]
    have hlt : (a i).natDegree < D_a :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun i ↦ (a i).natDegree) (Finset.mem_univ i))
    exact (poly_eq_sum_fin (a i) hlt).symm
  have hV_hat : V_gen.map evHat = v := by
    simp only [V_gen, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, hevHat_X]
    exact (poly_eq_sum_fin v (Nat.lt_succ_self _)).symm
  have hmap_φT_hat : (Polynomial.mapRingHom evHat).comp φ_T = φ_R := by
    apply RingHom.ext
    intro p
    change ((MvPolynomial.finSuccEquiv V n p).map
        (MvPolynomial.C.comp (polyToHensel V n))).map evHat =
      (MvPolynomial.finSuccEquiv V n p).map (polyToSeries V Λ n)
    rw [Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro q
    change evHat (MvPolynomial.C (polyToHensel V n q)) = polyToSeries V Λ n q
    rw [MvPolynomial.eval₂Hom_C, henselToSeries_polyToHensel]
  have hEg_hat : ∀ i : Fin h, (E_g i).map evHat = 0 := fun i ↦ by
    change (Polynomial.mapRingHom evHat) (E_g i) = 0
    simp only [E_g, map_sub, map_mul, map_pow, hom_eval₂Hom, hmap_φT_hat]
    have hR : (fun ν ↦ (Polynomial.mapRingHom evHat) (R_gen ν)) = r := funext hR_hat
    have hΩ : (Polynomial.mapRingHom evHat) Ω_gen = ω := hΩ_hat
    have hA : (Polynomial.mapRingHom evHat) (A_gen i) = a i := hA_hat i
    rw [hR, hΩ, hA, ha i, sub_self]
  have hEdet_hat : E_det.map evHat = 0 := by
    change (Polynomial.mapRingHom evHat) E_det = 0
    simp only [E_det, map_sub, map_mul, hom_eval₂Hom, hmap_φT_hat]
    have hR : (fun ν ↦ (Polynomial.mapRingHom evHat) (R_gen ν)) = r := funext hR_hat
    have hΩ : (Polynomial.mapRingHom evHat) Ω_gen = ω := hΩ_hat
    have hV : (Polynomial.mapRingHom evHat) V_gen = v := hV_hat
    rw [hR, hΩ, hV, hv, sub_self]
  have hsys_hat : ∀ eq : LiftEq h B_deg, evHat (sys eq) = 0 := by
    rintro (⟨i, t⟩ | t)
    · change evHat ((E_g i).coeff t.1) = 0
      rw [← Polynomial.coeff_map, hEg_hat i, Polynomial.coeff_zero]
    · change evHat (E_det.coeff t.1) = 0
      rw [← Polynomial.coeff_map, hEdet_hat, Polynomial.coeff_zero]
  obtain ⟨val, hval_eq, hval_mod⟩ := artin_approx_fintype ih sys valHat hsys_hat c'
  -- Step 4: Reconstruct `(wTil, rTil, aTil, vTil)` over `A_n` and verify identities.
  let ev : T →+* A_n := MvPolynomial.eval val
  let wTil : Polynomial A_n := Ω_gen.map ev
  let rTil : Fin M → Polynomial A_n := fun ν ↦ (R_gen ν).map ev
  let aTil : Fin h → Polynomial A_n := fun i ↦ (A_gen i).map ev
  let vTil : Polynomial A_n := V_gen.map ev
  let φ_A : MvPolynomial (Fin (n + 1)) V →+* Polynomial A_n :=
    (Polynomial.mapRingHom (polyToHensel V n)).comp (MvPolynomial.finSuccEquiv V n).toRingHom
  have hmap_φT_A : (Polynomial.mapRingHom ev).comp φ_T = φ_A := by
    apply RingHom.ext
    intro p
    change ((MvPolynomial.finSuccEquiv V n p).map
        (MvPolynomial.C.comp (polyToHensel V n))).map ev =
      (MvPolynomial.finSuccEquiv V n p).map (polyToHensel V n)
    rw [Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro q
    change ev (MvPolynomial.C (polyToHensel V n q)) = polyToHensel V n q
    exact MvPolynomial.eval_C _
  have hEg_A : ∀ i : Fin h, (E_g i).map ev = 0 := fun i ↦ by
    ext t
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases ht : t < B_deg
    · exact hval_eq (Sum.inl (i, ⟨t, ht⟩))
    · have hdeg : (E_g i).natDegree < B_deg := by
        have h1 : (E_g i).natDegree ≤ Finset.univ.sup (fun j : Fin h ↦ (E_g j).natDegree) :=
          Finset.le_sup (f := fun j : Fin h ↦ (E_g j).natDegree) (Finset.mem_univ i)
        have h2 : Finset.univ.sup (fun j : Fin h ↦ (E_g j).natDegree) ≤
            max (Finset.univ.sup fun j : Fin h ↦ (E_g j).natDegree) E_det.natDegree :=
          le_max_left _ _
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hEdet_A : E_det.map ev = 0 := by
    ext t
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases ht : t < B_deg
    · exact hval_eq (Sum.inr ⟨t, ht⟩)
    · have hdeg : E_det.natDegree < B_deg := by
        have h1 : E_det.natDegree ≤
            max (Finset.univ.sup fun j : Fin h ↦ (E_g j).natDegree) E_det.natDegree :=
          le_max_right _ _
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have haTil_eq : ∀ i : Fin h, MvPolynomial.eval₂Hom φ_A rTil (g i) = wTil ^ k * aTil i :=
    fun i ↦ by
      have h1 : (Polynomial.mapRingHom ev) (E_g i) = 0 := hEg_A i
      simp only [E_g, map_sub, map_mul, map_pow, hom_eval₂Hom, hmap_φT_A] at h1
      exact sub_eq_zero.mp h1
  have hvTil_eq : MvPolynomial.eval₂Hom φ_A rTil detP = wTil * vTil := by
    have h1 : (Polynomial.mapRingHom ev) E_det = 0 := hEdet_A
    simp only [E_det, map_sub, map_mul, hom_eval₂Hom, hmap_φT_A] at h1
    exact sub_eq_zero.mp h1
  have hev_X : ∀ x : LiftVar d_ω M D_r h D_a D_v, ev (MvPolynomial.X x) = val x :=
    fun x ↦ MvPolynomial.eval_X x
  have hwTil_form : wTil = Polynomial.X ^ d_ω +
      ∑ t : Fin d_ω, Polynomial.C (val (Sum.inl t)) * Polynomial.X ^ t.1 := by
    simp only [wTil, Ω_gen, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, hev_X]
  have hwTil_coeff_lt : ∀ t : Fin d_ω, wTil.coeff t.1 = val (Sum.inl t) := fun t ↦ by
    rw [hwTil_form, Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right (ne_of_lt t.2),
      zero_add, finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single t]
    · simp
    · intro b _ hne
      have hval : t.1 ≠ b.1 := fun h ↦ hne (Fin.ext h.symm)
      simp [hval]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hwTil_coeff_d : wTil.coeff d_ω = 1 := by
    rw [hwTil_form, Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_left rfl,
      finset_sum_coeff, Finset.sum_eq_zero, add_zero]
    intro b _
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (ne_of_gt b.2), mul_zero]
  have hwTil_coeff_gt : ∀ m, d_ω < m → wTil.coeff m = 0 := fun m hm ↦ by
    rw [hwTil_form, Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right (ne_of_gt hm),
      zero_add, finset_sum_coeff, Finset.sum_eq_zero]
    intro b _
    have hne : m ≠ b.1 := by omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hne, mul_zero]
  have hwTil_mod : ∀ m : ℕ,
      (wTil.map (henselToSeries V Λ n) - ω).coeff m ∈ maximalIdeal R_n ^ c' := fun m ↦ by
    rw [Polynomial.coeff_sub, Polynomial.coeff_map]
    by_cases hm : m < d_ω
    · rw [hwTil_coeff_lt ⟨m, hm⟩]
      exact hval_mod (Sum.inl ⟨m, hm⟩)
    · by_cases heq : m = d_ω
      · subst heq
        rw [hwTil_coeff_d, map_one, hω.monic.coeff_natDegree, sub_self]
        exact Ideal.zero_mem _
      · rw [hwTil_coeff_gt m (by omega), map_zero,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
        exact Ideal.zero_mem _
  have hrTil_form : ∀ ν : Fin M, rTil ν =
      ∑ t : Fin D_r, Polynomial.C (val (Sum.inr (Sum.inl (ν, t)))) * Polynomial.X ^ t.1 :=
    fun ν ↦ by
      simp only [rTil, R_gen, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, hev_X]
  have hrTil_mod : ∀ (ν : Fin M) (m : ℕ),
      ((rTil ν).map (henselToSeries V Λ n) - r ν).coeff m ∈ maximalIdeal R_n ^ c' := by
    intro ν m
    rw [Polynomial.coeff_sub, Polynomial.coeff_map, hrTil_form ν, finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hm : m < D_r
    · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin D_r)]
      · simp only [↓reduceIte]
        exact hval_mod (Sum.inr (Sum.inl (ν, ⟨m, hm⟩)))
      · intro b _ hne
        have hval : m ≠ b.1 := fun h ↦ hne (Fin.ext h.symm)
        simp [hval]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · have hlt : (r ν).natDegree < D_r :=
          Nat.lt_succ_of_le (Finset.le_sup (f := fun ν ↦ (r ν).natDegree) (Finset.mem_univ ν))
        rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
        exact Ideal.zero_mem _
      · intro b _
        have hne : m ≠ b.1 := by omega
        simp [hne]
  have hvTil_coeff0 : vTil.coeff 0 = val (Sum.inr (Sum.inr (Sum.inr ⟨0, Nat.zero_lt_succ _⟩))) := by
    have hform : vTil = ∑ t : Fin D_v,
        Polynomial.C (val (Sum.inr (Sum.inr (Sum.inr t)))) * Polynomial.X ^ t.1 := by
      simp only [vTil, V_gen, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, hev_X]
    rw [hform, finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ _⟩ : Fin D_v)]
    · simp
    · intro b _ hne
      have hval : 0 ≠ b.1 := fun h ↦ hne (Fin.ext h.symm)
      simp [hval]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hvTil_unit : IsUnit (vTil.coeff 0) := by
    have hdiff : henselToSeries V Λ n (vTil.coeff 0) - v.coeff 0 ∈ maximalIdeal R_n := by
      rw [hvTil_coeff0]
      exact Ideal.pow_le_self (by omega) (hval_mod (Sum.inr (Sum.inr (Sum.inr ⟨0, _⟩))))
    have hser_unit : IsUnit (henselToSeries V Λ n (vTil.coeff 0)) := by
      have hsplit : henselToSeries V Λ n (vTil.coeff 0) =
          v.coeff 0 + (henselToSeries V Λ n (vTil.coeff 0) - v.coeff 0) := by ring
      rw [hsplit]
      exact isUnit_add_mem_maximalIdeal hv_unit hdiff
    exact isUnit_of_map_unit (henselToSeries V Λ n) (vTil.coeff 0) hser_unit
  have hwTil_mem_max : ∀ t : Fin d_ω, val (Sum.inl t) ∈ maximalIdeal A_n := fun t ↦ by
    have h1 : henselToSeries V Λ n (val (Sum.inl t)) - ω.coeff t.1 ∈ maximalIdeal R_n :=
      Ideal.pow_le_self (by omega) (hval_mod (Sum.inl t))
    have h2 : ω.coeff t.1 ∈ maximalIdeal R_n := hω.mem t.2
    have h3 : henselToSeries V Λ n (val (Sum.inl t)) ∈ maximalIdeal R_n := by
      have hsum := Ideal.add_mem _ h1 h2
      rwa [sub_add_cancel] at hsum
    have h4 : henselToSeries V Λ n (val (Sum.inl t)) ∈ maximalIdeal R_n ^ 1 := by
      rwa [pow_one]
    have h5 := (henselToSeries_mem_pow_iff ϖ hϖ hϖΛ hres _).mp h4
    rwa [pow_one] at h5
  -- Step 5: Apply `step := henselPolyStepEval V n` and run Tougeron–Hensel–Newton.
  let step : Polynomial A_n →+* A := henselPolyStepEval V n
  let ωA : A := step wTil
  have hωA_mem : ωA ∈ maximalIdeal A := by
    change step wTil ∈ maximalIdeal A
    rw [hwTil_form, map_add, map_pow, map_sum]
    refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun t _ ↦ ?_)
    · exact Ideal.pow_le_self (by omega)
        (Ideal.pow_mem_pow (henselPolyStepEval_X_mem_maximalIdeal V n) d_ω)
    · rw [map_mul, henselPolyStepEval_C]
      exact Ideal.mul_mem_right _ _
        (henselSuccMap_maps_maximalIdeal V n (Ideal.mem_map_of_mem _ (hwTil_mem_max t)))
  have hωA_ne : ωA ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x ↦ PowerSeries.coeff d_ω (eS (henselToSeries V Λ (n + 1) x))) h0
    rw [map_zero, map_zero, map_zero] at h1
    change PowerSeries.coeff d_ω (eS (henselToSeries V Λ (n + 1) (step wTil))) = 0 at h1
    rw [finSuccEquiv_henselToSeries_henselPolyStepEval V, Polynomial.coeff_coe,
      Polynomial.coeff_map, hwTil_coeff_d, map_one] at h1
    exact one_ne_zero h1
  have hstep_vTil_unit : IsUnit (step vTil) :=
    isUnit_henselPolyStepEval_of_isUnit_coeff_zero V vTil hvTil_unit
  have hstep_comp_φA : step.comp φ_A = polyToHensel V (n + 1) := by
    apply RingHom.ext
    intro p
    exact henselPolyStepEval_finSuccEquiv V p
  have hstep_eval : ∀ Q : MvPolynomial (Fin M) (MvPolynomial (Fin (n + 1)) V),
      step (MvPolynomial.eval₂Hom φ_A rTil Q) =
        MvPolynomial.eval₂Hom (polyToHensel V (n + 1)) (fun ν ↦ step (rTil ν)) Q := by
    intro Q
    rw [hom_eval₂Hom, hstep_comp_φA]
  choose qTil hqTil using fun ν : Fin M ↦
    exists_henselToSeries_sub_mem_pow ϖ hϖ hϖΛ hres (n := n + 1) (k := c') (eS.symm (q ν))
  let w₀ : Fin M → A := fun ν ↦ step (rTil ν) + ωA ^ k * qTil ν
  let gH : Fin h → MvPolynomial (Fin M) A :=
    fun i ↦ MvPolynomial.map (polyToHensel V (n + 1)) (g i)
  have hw₀_sub_r : ∀ ν : Fin M, w₀ ν - step (rTil ν) ∈ Ideal.span {ωA ^ k} := fun ν ↦ by
    rw [Ideal.mem_span_singleton]
    exact ⟨qTil ν, by simp [w₀]⟩
  have hgH_w₀ : ∀ i : Fin h, ∃ b : A, MvPolynomial.eval w₀ (gH i) = ωA ^ k * b := fun i ↦ by
    have hsub := eval₂Hom_sub_eval₂Hom_mem_ideal (polyToHensel V (n + 1))
      (Ideal.span {ωA ^ k}) hw₀_sub_r (g i)
    have h1 : MvPolynomial.eval₂Hom (polyToHensel V (n + 1)) (fun ν ↦ step (rTil ν)) (g i) ∈
        Ideal.span {ωA ^ k} := by
      rw [← hstep_eval, haTil_eq i, map_mul, map_pow, Ideal.mem_span_singleton]
      exact ⟨step (aTil i), rfl⟩
    have h2 : MvPolynomial.eval₂Hom (polyToHensel V (n + 1)) w₀ (g i) ∈ Ideal.span {ωA ^ k} := by
      have hsum := Ideal.add_mem _ hsub h1
      rwa [sub_add_cancel] at hsum
    rw [← eval_map_eq_eval₂Hom, Ideal.mem_span_singleton] at h2
    exact h2
  let d₀ : A := Matrix.det (Matrix.of fun i j : Fin h ↦
    MvPolynomial.eval w₀ (MvPolynomial.pderiv (σ j) (gH i)))
  have hd₀_eq : d₀ = MvPolynomial.eval₂Hom (polyToHensel V (n + 1)) w₀ detP := by
    rw [← eval_map_eq_eval₂Hom]
    change Matrix.det (Matrix.of fun i j : Fin h ↦
        MvPolynomial.eval w₀ (MvPolynomial.pderiv (σ j) (gH i))) =
      MvPolynomial.eval w₀ (MvPolynomial.map (polyToHensel V (n + 1)) detP)
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    simp [gH, MvPolynomial.pderiv_map]
  have hd₀_fac : ∃ uA : A, IsUnit uA ∧ d₀ = ωA * uA := by
    have hsub := eval₂Hom_sub_eval₂Hom_mem_ideal (polyToHensel V (n + 1))
      (Ideal.span {ωA ^ k}) hw₀_sub_r detP
    rw [← hd₀_eq, ← hstep_eval, hvTil_eq, map_mul, Ideal.mem_span_singleton] at hsub
    rcases hsub with ⟨c_det, hc_det⟩
    refine ⟨step vTil + ωA ^ (c' + 1) * c_det, ?_, ?_⟩
    · have hm : ωA ^ (c' + 1) * c_det ∈ maximalIdeal A :=
        Ideal.mul_mem_right _ _ (Ideal.pow_le_self (by omega) (Ideal.pow_mem_pow hωA_mem (c' + 1)))
      exact isUnit_add_mem_maximalIdeal hstep_vTil_unit hm
    · calc d₀ = ωA * step vTil + ωA ^ k * c_det := by rw [← hc_det]; ring
        _ = ωA * (step vTil + ωA ^ (c' + 1) * c_det) := by
            have hk : ωA ^ k = ωA * ωA ^ (c' + 1) := pow_succ' ωA (c' + 1)
            rw [hk]; ring
  obtain ⟨uA, huA_unit, hd₀_fac_eq⟩ := hd₀_fac
  have hd₀_ne : d₀ ≠ 0 := by
    rw [hd₀_fac_eq]
    exact mul_ne_zero hωA_ne huA_unit.ne_zero
  have hg₀ : ∀ i : Fin h, ∃ b ∈ maximalIdeal A ^ c',
      MvPolynomial.eval w₀ (gH i) = d₀ ^ 2 * b := fun i ↦ by
    obtain ⟨bi, hbi⟩ := hgH_w₀ i
    let uAu := huA_unit.unit
    refine ⟨ωA ^ c' * (↑(uAu ^ 2)⁻¹ * bi),
      Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hωA_mem c'), ?_⟩
    have hpow : ωA ^ k = ωA ^ 2 * ωA ^ c' := by
      change ωA ^ (c' + 2) = ωA ^ 2 * ωA ^ c'
      rw [pow_add, mul_comm]
    have hu_cancel : (uA ^ 2) * (↑(uAu ^ 2)⁻¹ : A) = 1 := by
      have hu2 : uA ^ 2 = (↑(uAu ^ 2) : A) := by simp [uAu]
      rw [hu2, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc MvPolynomial.eval w₀ (gH i)
        = ωA ^ 2 * ωA ^ c' * bi := by rw [hbi, hpow]
      _ = ωA ^ 2 * 1 * ωA ^ c' * bi := by ring
      _ = ωA ^ 2 * (uA ^ 2 * ↑(uAu ^ 2)⁻¹) * ωA ^ c' * bi := by rw [hu_cancel]
      _ = (ωA * uA) ^ 2 * (ωA ^ c' * (↑(uAu ^ 2)⁻¹ * bi)) := by ring
      _ = d₀ ^ 2 * (ωA ^ c' * (↑(uAu ^ 2)⁻¹ * bi)) := by rw [← hd₀_fac_eq]
  obtain ⟨w, hw_eq, hw_mod⟩ := tougeron_hensel_newton gH σ w₀
    (J := maximalIdeal A ^ c') (Ideal.pow_le_self (by omega)) ⟨c', le_rfl⟩ hd₀_ne hg₀
  -- Step 6: Verify exactness and congruence modulo `maximalIdeal S ^ c`.
  refine ⟨w, ?_, ?_⟩
  · intro i
    have h1 := hw_eq i
    rwa [MvPolynomial.eval_map] at h1
  · intro ν
    have hdiffA : w ν - w₀ ν ∈ maximalIdeal A ^ c' := Ideal.mul_le_right (hw_mod ν)
    have hdiff1 : henselToSeries V Λ (n + 1) (w ν) - henselToSeries V Λ (n + 1) (w₀ ν) ∈
        maximalIdeal S ^ c' := by
      rw [← map_sub]
      exact (henselToSeries_mem_pow_iff ϖ hϖ hϖΛ hres _).mpr hdiffA
    have hdiff2 : henselToSeries V Λ (n + 1) (w₀ ν) - z ν ∈ maximalIdeal S ^ c' := by
      rw [map_maximalIdeal_pow_ringEquiv eS.toRingEquiv c']
      have heS_split : eS (henselToSeries V Λ (n + 1) (w₀ ν) - z ν) =
          (((rTil ν).map (henselToSeries V Λ n) - r ν : Polynomial R_n) : P_S) +
          (((wTil.map (henselToSeries V Λ n) : Polynomial R_n) : P_S) ^ k - (ω : P_S) ^ k) *
            eS (henselToSeries V Λ (n + 1) (qTil ν)) +
          (ω : P_S) ^ k * (eS (henselToSeries V Λ (n + 1) (qTil ν)) - q ν) := by
        have hw₀_eS : eS (henselToSeries V Λ (n + 1) (w₀ ν)) =
            (((rTil ν).map (henselToSeries V Λ n) : Polynomial R_n) : P_S) +
            (((wTil.map (henselToSeries V Λ n) : Polynomial R_n) : P_S) ^ k) *
              eS (henselToSeries V Λ (n + 1) (qTil ν)) := by
          simp only [w₀, map_add, map_mul, map_pow]
          rw [finSuccEquiv_henselToSeries_henselPolyStepEval V (rTil ν),
            finSuccEquiv_henselToSeries_henselPolyStepEval V wTil]
        have hz_eS : eS (z ν) = (ω : P_S) ^ k * q ν + (r ν : P_S) := by
          simpa [z₁, Polynomial.coe_pow] using hqr ν
        rw [map_sub, hw₀_eS, hz_eS, Polynomial.coe_sub]
        ring
      change eS (henselToSeries V Λ (n + 1) (w₀ ν) - z ν) ∈ maximalIdeal P_S ^ c'
      rw [heS_split]
      have hterm1 : (((rTil ν).map (henselToSeries V Λ n) - r ν : Polynomial R_n) : P_S) ∈
          maximalIdeal P_S ^ c' :=
        powerSeries_mem_pow_of_forall_coeff_mem_pow c' _ fun j ↦ by
          rw [Polynomial.coeff_coe]; exact hrTil_mod ν j
      have hω_sub : (((wTil.map (henselToSeries V Λ n) : Polynomial R_n) : P_S) - (ω : P_S)) ∈
          maximalIdeal P_S ^ c' := by
        rw [← Polynomial.coe_sub]
        exact powerSeries_mem_pow_of_forall_coeff_mem_pow c' _ fun j ↦ by
          rw [Polynomial.coeff_coe]; exact hwTil_mod j
      have hterm2 :
          (((wTil.map (henselToSeries V Λ n) : Polynomial R_n) : P_S) ^ k - (ω : P_S) ^ k) *
          eS (henselToSeries V Λ (n + 1) (qTil ν)) ∈ maximalIdeal P_S ^ c' :=
        Ideal.mul_mem_right _ _ (pow_sub_pow_mem_ideal (maximalIdeal P_S ^ c') hω_sub k)
      have hq_diff : eS (henselToSeries V Λ (n + 1) (qTil ν)) - q ν ∈ maximalIdeal P_S ^ c' := by
        have h1 := (map_maximalIdeal_pow_ringEquiv eS.toRingEquiv c' _).mp (hqTil ν)
        simpa [map_sub] using h1
      have hterm3 : (ω : P_S) ^ k * (eS (henselToSeries V Λ (n + 1) (qTil ν)) - q ν) ∈
          maximalIdeal P_S ^ c' := Ideal.mul_mem_left _ _ hq_diff
      exact Ideal.add_mem _ (Ideal.add_mem _ hterm1 hterm2) hterm3
    have hsum : henselToSeries V Λ (n + 1) (w ν) - z ν =
        (henselToSeries V Λ (n + 1) (w ν) - henselToSeries V Λ (n + 1) (w₀ ν)) +
        (henselToSeries V Λ (n + 1) (w₀ ν) - z ν) := by ring
    rw [hsum]
    exact Ideal.pow_le_pow_right hc'_ge (Ideal.add_mem _ hdiff1 hdiff2)

end WeierstrassInductiveStep

end TauCeti.AlgebraicGeometry
