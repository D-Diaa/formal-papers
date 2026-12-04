module

public import PaperLib.AlgebraicGeometry.Curves.Hyperelliptic.WeierstrassDiscriminant
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# DVR Gauss Valuations and Pointed Multiplicities of Hyperelliptic Weierstrass Equations

This module develops the discrete-valuation-ring invariants of generalized hyperelliptic
Weierstrass equations $y^2 + Q(x) y = P(x)$ over a discrete valuation ring `R`:

1. **Weighted DVR Gauss valuations (`PaperLib.Polynomial.dvrGaussVal`)**: for any weight `n : ℕ`
   and `f : R[X]`, $\nu_{n, 0}(\sum_j a_j x^j) = \inf_j (\nu(a_j) + n j) \in \mathbb{N}_\infty$
   satisfies the ultrametric inequality, Gauss's lemma
   `dvrGaussVal R n (f * g) = dvrGaussVal R n f + dvrGaussVal R n g`, uniformizer scaling
   `dvrGaussVal R n (f.comp (C π * X)) = dvrGaussVal R (n + 1) f`, and the reduction criterion
   `1 ≤ dvrGaussVal R 0 f ↔ f.map (IsLocalRing.residue R) = 0`.
2. **Special-fiber reducedness and pointed multiplicities (`IsReducedSpecial`, `epsilon`,
   `lambda0`, `delta0`, `lambdaAtZero`, `lambdaAt`, `lambdaAtInfinity`)**:
   characteristic-independent special-fiber reducedness
   ($\nexists h \in k[x],\, \bar{Q} = 2h \land \bar{P} = -h^2$, with exact characterizations in
   residue characteristic `2` and `≠ 2`), equation-level multiplicities $\lambda_0, \delta_0$,
   finite boundedness (`BddAbove`) of $\{\lambda_0(y + H(x))\}$ whenever $g \ge 1$ and
   $\Delta_W \ne 0$, and attainment of the intrinsic multiplicity $\lambda(p_0)$.
3. **Pointed Weierstrass transition formulas (`addVal_discr_pointedStep`,
   `isReducedSpecial_pointedStep_iff`, `epsilon_pointedStep`)**: exact valuation identity
   $\nu(\Delta_{E_1}) + 2(2g + 1)(2r) = \nu(\Delta_E) + 2(2g + 1)(g + 1)$ and special-fiber
   reducedness parity theorem `E₁.IsReducedSpecial ↔ Even E.lambdaAtZero`, yielding
   $\varepsilon(E_1) = \lambda \bmod 2$.

## Main definitions

* `PaperLib.Polynomial.dvrGaussVal`.
* `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.modMaximalIdeal`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.IsReducedSpecial`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.epsilon`.
* `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.lambda0`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.delta0`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.lambdaAtZero`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.lambdaAt`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.lambdaAtInfinity`.

## Main results

* `PaperLib.Polynomial.le_dvrGaussVal_iff`, `PaperLib.Polynomial.min_le_dvrGaussVal_add`,
  `PaperLib.Polynomial.dvrGaussVal_mul`, `PaperLib.Polynomial.dvrGaussVal_comp_C_mul_X`,
  `PaperLib.Polynomial.one_le_dvrGaussVal_zero_iff`.
* `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.isReducedSpecial_iff_of_two_eq_zero`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.isReducedSpecial_iff_of_two_ne_zero`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.bddAbove_lambda0_nat_set`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.exists_changeY_lambda0_eq_lambdaAtZero`.
* `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.addVal_discr_pointedStep`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.isReducedSpecial_pointedStep_iff`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.epsilon_pointedStep`.

## References

* Q. Liu, *Modèles entiers de courbes hyperelliptiques sur un anneau de valuation discrète*,
  Trans. Amer. Math. Soc. 348 (1996), 4577--4610, Section 4, Lemme 9.
* Q. Liu, *Computing minimal Weierstrass equations of hyperelliptic curves*, Res. Number Theory 9
  (2023), Art. 76, Sections 3--4.
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

section DVRGaussValuation

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Weighted additive Gauss valuation $\nu_{n, 0}(\sum_j a_j X^j) = \inf_j (\nu(a_j) + nj)$
on `R[X]` over a discrete valuation ring `R`. For `n = 1`, this is the weight-`1` Gauss valuation
$\mu_0$; for `n = 0`, it is the content valuation of `f`. -/
noncomputable def dvrGaussVal (n : ℕ) (f : R[X]) : ℕ∞ :=
  f.support.inf (fun j ↦ IsDiscreteValuationRing.addVal R (f.coeff j) + (n * j : ℕ))

/-- Definitional unfolding of `PaperLib.Polynomial.dvrGaussVal`. -/
theorem dvrGaussVal_def (n : ℕ) (f : R[X]) :
    dvrGaussVal R n f =
      f.support.inf (fun j ↦ IsDiscreteValuationRing.addVal R (f.coeff j) + (n * j : ℕ)) := by
  rfl

@[simp]
theorem dvrGaussVal_zero (n : ℕ) : dvrGaussVal R n (0 : R[X]) = ⊤ := by
  simp [dvrGaussVal_def]

/-- Lower-bound characterization of `PaperLib.Polynomial.dvrGaussVal`: `m ≤ dvrGaussVal R n f` iff
`m ≤ addVal R (f.coeff j) + n * j` for every `j : ℕ`. -/
theorem le_dvrGaussVal_iff {n : ℕ} {f : R[X]} {m : ℕ∞} :
    m ≤ dvrGaussVal R n f ↔
      ∀ j : ℕ, m ≤ IsDiscreteValuationRing.addVal R (f.coeff j) + (n * j : ℕ) := by
  rw [dvrGaussVal_def, Finset.le_inf_iff]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ h j⟩
  by_cases hj : j ∈ f.support
  · exact h j hj
  · rw [notMem_support_iff.mp hj, IsDiscreteValuationRing.addVal_zero, top_add]
    exact le_top

theorem dvrGaussVal_le_coeff (n : ℕ) (f : R[X]) (j : ℕ) :
    dvrGaussVal R n f ≤ IsDiscreteValuationRing.addVal R (f.coeff j) + (n * j : ℕ) :=
  (le_dvrGaussVal_iff R).mp le_rfl j

@[simp]
theorem dvrGaussVal_C (n : ℕ) (r : R) :
    dvrGaussVal R n (C r) = IsDiscreteValuationRing.addVal R r := by
  refine le_antisymm ?_ ?_
  · simpa using dvrGaussVal_le_coeff R n (C r) 0
  · rw [le_dvrGaussVal_iff]
    intro j
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp [coeff_C, hj]

@[simp]
theorem dvrGaussVal_one (n : ℕ) : dvrGaussVal R n (1 : R[X]) = 0 := by
  simpa using dvrGaussVal_C R n (1 : R)

@[simp]
theorem dvrGaussVal_X (n : ℕ) : dvrGaussVal R n (X : R[X]) = (n : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · simpa using dvrGaussVal_le_coeff R n X 1
  · rw [le_dvrGaussVal_iff]
    intro j
    rcases eq_or_ne j 1 with rfl | hj
    · simp
    · simp [coeff_X, hj.symm]

@[simp]
theorem dvrGaussVal_eq_top_iff {n : ℕ} {f : R[X]} :
    dvrGaussVal R n f = ⊤ ↔ f = 0 := by
  constructor
  · intro htop
    ext j
    have hj := dvrGaussVal_le_coeff R n f j
    rw [htop, top_le_iff, ENat.add_eq_top] at hj
    rcases hj with h1 | h2
    · rw [coeff_zero, IsDiscreteValuationRing.addVal_eq_top_iff.mp h1]
    · exact absurd h2 (ENat.natCast_ne_top _)
  · rintro rfl
    exact dvrGaussVal_zero R n

/-- Ultrametric inequality for `PaperLib.Polynomial.dvrGaussVal`:
`min (dvrGaussVal R n f) (dvrGaussVal R n g) ≤ dvrGaussVal R n (f + g)`. -/
theorem min_le_dvrGaussVal_add (n : ℕ) (f g : R[X]) :
    min (dvrGaussVal R n f) (dvrGaussVal R n g) ≤ dvrGaussVal R n (f + g) := by
  rw [le_dvrGaussVal_iff]
  intro j
  rw [coeff_add]
  calc min (dvrGaussVal R n f) (dvrGaussVal R n g)
      ≤ min (IsDiscreteValuationRing.addVal R (f.coeff j) + (n * j : ℕ))
          (IsDiscreteValuationRing.addVal R (g.coeff j) + (n * j : ℕ)) :=
        min_le_min (dvrGaussVal_le_coeff R n f j) (dvrGaussVal_le_coeff R n g j)
    _ = min (IsDiscreteValuationRing.addVal R (f.coeff j))
          (IsDiscreteValuationRing.addVal R (g.coeff j)) + (n * j : ℕ) := by
        rcases le_total (IsDiscreteValuationRing.addVal R (f.coeff j))
          (IsDiscreteValuationRing.addVal R (g.coeff j)) with h | h
        · rw [min_eq_left (add_le_add h le_rfl), min_eq_left h]
        · rw [min_eq_right (add_le_add h le_rfl), min_eq_right h]
    _ ≤ IsDiscreteValuationRing.addVal R (f.coeff j + g.coeff j) + (n * j : ℕ) :=
        add_le_add IsDiscreteValuationRing.addVal_add le_rfl

private theorem addVal_add_eq_of_lt {a b : R}
    (h : IsDiscreteValuationRing.addVal R a < IsDiscreteValuationRing.addVal R b) :
    IsDiscreteValuationRing.addVal R (a + b) = IsDiscreteValuationRing.addVal R a := by
  apply le_antisymm
  · by_contra! hlt
    have h1 : min (IsDiscreteValuationRing.addVal R (a + b))
        (IsDiscreteValuationRing.addVal R (-b)) ≤
          IsDiscreteValuationRing.addVal R ((a + b) + (-b)) :=
      IsDiscreteValuationRing.addVal_add
    rw [AddValuation.map_neg, add_neg_cancel_right] at h1
    exact not_lt_of_ge h1 (lt_min hlt h)
  · exact (min_eq_left h.le) ▸ IsDiscreteValuationRing.addVal_add

/-- **Gauss's lemma for weighted DVR valuations**: `dvrGaussVal R n` is additive on products of
polynomials over a discrete valuation ring `R`. -/
theorem dvrGaussVal_mul (n : ℕ) (f g : R[X]) :
    dvrGaussVal R n (f * g) = dvrGaussVal R n f + dvrGaussVal R n g := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  rcases eq_or_ne g 0 with rfl | hg0
  · simp
  apply le_antisymm
  · have hf_ne : f.support.Nonempty := support_nonempty.mpr hf0
    have hg_ne : g.support.Nonempty := support_nonempty.mpr hg0
    obtain ⟨a₁, _, ha₁⟩ := Finset.exists_mem_eq_inf f.support hf_ne
      (fun j ↦ IsDiscreteValuationRing.addVal R (f.coeff j) + (n * j : ℕ))
    obtain ⟨b₁, _, hb₁⟩ := Finset.exists_mem_eq_inf g.support hg_ne
      (fun j ↦ IsDiscreteValuationRing.addVal R (g.coeff j) + (n * j : ℕ))
    have hex_f : ∃ a,
        IsDiscreteValuationRing.addVal R (f.coeff a) + (n * a : ℕ) = dvrGaussVal R n f :=
      ⟨a₁, ha₁.symm⟩
    have hex_g : ∃ b,
        IsDiscreteValuationRing.addVal R (g.coeff b) + (n * b : ℕ) = dvrGaussVal R n g :=
      ⟨b₁, hb₁.symm⟩
    classical
    let a₀ := Nat.find hex_f
    let b₀ := Nat.find hex_g
    have ha₀ : IsDiscreteValuationRing.addVal R (f.coeff a₀) + (n * a₀ : ℕ) = dvrGaussVal R n f :=
      Nat.find_spec hex_f
    have hb₀ : IsDiscreteValuationRing.addVal R (g.coeff b₀) + (n * b₀ : ℕ) = dvrGaussVal R n g :=
      Nat.find_spec hex_g
    have hvf_ne : dvrGaussVal R n f ≠ ⊤ := (dvrGaussVal_eq_top_iff R).not.mpr hf0
    have hvg_ne : dvrGaussVal R n g ≠ ⊤ := (dvrGaussVal_eq_top_iff R).not.mpr hg0
    have hfa_ne : IsDiscreteValuationRing.addVal R (f.coeff a₀) ≠ ⊤ := fun ht ↦
      hvf_ne (by rw [← ha₀, ht, top_add])
    have hgb_ne : IsDiscreteValuationRing.addVal R (g.coeff b₀) ≠ ⊤ := fun ht ↦
      hvg_ne (by rw [← hb₀, ht, top_add])
    obtain ⟨vf, hvf⟩ := ENat.ne_top_iff_exists.mp hfa_ne
    obtain ⟨vg, hvg⟩ := ENat.ne_top_iff_exists.mp hgb_ne
    have hstrict : ∀ x ∈ (Finset.antidiagonal (a₀ + b₀)).erase (a₀, b₀),
        IsDiscreteValuationRing.addVal R (f.coeff a₀ * g.coeff b₀) <
          IsDiscreteValuationRing.addVal R (f.coeff x.1 * g.coeff x.2) := by
      intro x hx
      obtain ⟨hx_ne, hx_mem⟩ := Finset.mem_erase.mp hx
      have hsum : x.1 + x.2 = a₀ + b₀ := Finset.mem_antidiagonal.mp hx_mem
      have hcmp : x.1 < a₀ ∨ x.2 < b₀ := by
        by_contra! hle
        exact hx_ne (Prod.ext (by omega) (by omega))
      have hlt_tot : dvrGaussVal R n f + dvrGaussVal R n g <
          (IsDiscreteValuationRing.addVal R (f.coeff x.1) + (n * x.1 : ℕ)) +
            (IsDiscreteValuationRing.addVal R (g.coeff x.2) + (n * x.2 : ℕ)) := by
        rcases hcmp with hxa | hxb
        · have hgt : dvrGaussVal R n f <
              IsDiscreteValuationRing.addVal R (f.coeff x.1) + (n * x.1 : ℕ) :=
            lt_of_le_of_ne (dvrGaussVal_le_coeff R n f x.1) (Ne.symm (Nat.find_min hex_f hxa))
          have hge := dvrGaussVal_le_coeff R n g x.2
          rw [← ha₀, ← hvf] at hgt
          rw [← ha₀, ← hb₀, ← hvf, ← hvg]
          rcases eq_or_ne (IsDiscreteValuationRing.addVal R (f.coeff x.1)) ⊤ with htx | htx
          · rw [htx, top_add, top_add]
            exact_mod_cast ENat.natCast_lt_top (vf + n * a₀ + (vg + n * b₀))
          rcases eq_or_ne (IsDiscreteValuationRing.addVal R (g.coeff x.2)) ⊤ with hty | hty
          · rw [hty, top_add, add_top]
            exact_mod_cast ENat.natCast_lt_top (vf + n * a₀ + (vg + n * b₀))
          obtain ⟨vfx, hvfx⟩ := ENat.ne_top_iff_exists.mp htx
          obtain ⟨vgy, hvgy⟩ := ENat.ne_top_iff_exists.mp hty
          rw [← hb₀, ← hvg] at hge
          rw [← hvfx] at hgt ⊢
          rw [← hvgy] at hge ⊢
          norm_cast at hgt hge ⊢
          omega
        · have hgt : dvrGaussVal R n g <
              IsDiscreteValuationRing.addVal R (g.coeff x.2) + (n * x.2 : ℕ) :=
            lt_of_le_of_ne (dvrGaussVal_le_coeff R n g x.2) (Ne.symm (Nat.find_min hex_g hxb))
          have hge := dvrGaussVal_le_coeff R n f x.1
          rw [← hb₀, ← hvg] at hgt
          rw [← ha₀, ← hb₀, ← hvf, ← hvg]
          rcases eq_or_ne (IsDiscreteValuationRing.addVal R (f.coeff x.1)) ⊤ with htx | htx
          · rw [htx, top_add, top_add]
            exact_mod_cast ENat.natCast_lt_top (vf + n * a₀ + (vg + n * b₀))
          rcases eq_or_ne (IsDiscreteValuationRing.addVal R (g.coeff x.2)) ⊤ with hty | hty
          · rw [hty, top_add, add_top]
            exact_mod_cast ENat.natCast_lt_top (vf + n * a₀ + (vg + n * b₀))
          obtain ⟨vfx, hvfx⟩ := ENat.ne_top_iff_exists.mp htx
          obtain ⟨vgy, hvgy⟩ := ENat.ne_top_iff_exists.mp hty
          rw [← ha₀, ← hvf] at hge
          rw [← hvfx] at hge ⊢
          rw [← hvgy] at hgt ⊢
          norm_cast at hgt hge ⊢
          omega
      rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul, ← hvf, ← hvg]
      rcases eq_or_ne (IsDiscreteValuationRing.addVal R (f.coeff x.1)) ⊤ with htx | htx
      · rw [htx, top_add]
        exact_mod_cast ENat.natCast_lt_top (vf + vg)
      rcases eq_or_ne (IsDiscreteValuationRing.addVal R (g.coeff x.2)) ⊤ with hty | hty
      · rw [hty, add_top]
        exact_mod_cast ENat.natCast_lt_top (vf + vg)
      obtain ⟨vfx, hvfx⟩ := ENat.ne_top_iff_exists.mp htx
      obtain ⟨vgy, hvgy⟩ := ENat.ne_top_iff_exists.mp hty
      rw [← ha₀, ← hb₀, ← hvf, ← hvg, ← hvfx, ← hvgy] at hlt_tot
      rw [← hvfx, ← hvgy]
      norm_cast at hlt_tot ⊢
      have hn_sum : n * x.1 + n * x.2 = n * a₀ + n * b₀ := by rw [← mul_add, hsum, mul_add]
      omega
    have hsum_gt : IsDiscreteValuationRing.addVal R (f.coeff a₀ * g.coeff b₀) <
        IsDiscreteValuationRing.addVal R
          (∑ x ∈ (Finset.antidiagonal (a₀ + b₀)).erase (a₀, b₀), f.coeff x.1 * g.coeff x.2) := by
      have hfin_sum : ∀ (S : Finset (ℕ × ℕ)),
          (∀ x ∈ S, IsDiscreteValuationRing.addVal R (f.coeff a₀ * g.coeff b₀) <
            IsDiscreteValuationRing.addVal R (f.coeff x.1 * g.coeff x.2)) →
          IsDiscreteValuationRing.addVal R (f.coeff a₀ * g.coeff b₀) <
            IsDiscreteValuationRing.addVal R (∑ x ∈ S, f.coeff x.1 * g.coeff x.2) := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro _
          rw [Finset.sum_empty, IsDiscreteValuationRing.addVal_zero,
            IsDiscreteValuationRing.addVal_mul, ← hvf, ← hvg]
          exact ENat.natCast_lt_top (vf + vg)
        | insert x S hx ih =>
          intro hS
          rw [Finset.sum_insert hx]
          exact (lt_min (hS x (Finset.mem_insert_self x S))
            (ih fun y hy ↦ hS y (Finset.mem_insert_of_mem hy))).trans_le
            IsDiscreteValuationRing.addVal_add
      exact hfin_sum _ hstrict
    have hmem_ab : (a₀, b₀) ∈ Finset.antidiagonal (a₀ + b₀) :=
      Finset.mem_antidiagonal.mpr rfl
    have hcoeff_fg : (f * g).coeff (a₀ + b₀) = f.coeff a₀ * g.coeff b₀ +
        ∑ x ∈ (Finset.antidiagonal (a₀ + b₀)).erase (a₀, b₀), f.coeff x.1 * g.coeff x.2 := by
      rw [coeff_mul]
      exact (Finset.add_sum_erase (Finset.antidiagonal (a₀ + b₀))
        (fun x ↦ f.coeff x.1 * g.coeff x.2) hmem_ab).symm
    have hval_eq : IsDiscreteValuationRing.addVal R ((f * g).coeff (a₀ + b₀)) =
        IsDiscreteValuationRing.addVal R (f.coeff a₀ * g.coeff b₀) := by
      rw [hcoeff_fg]
      exact addVal_add_eq_of_lt R hsum_gt
    calc dvrGaussVal R n (f * g)
        ≤ IsDiscreteValuationRing.addVal R ((f * g).coeff (a₀ + b₀)) + (n * (a₀ + b₀) : ℕ) :=
          dvrGaussVal_le_coeff R n (f * g) (a₀ + b₀)
      _ = (IsDiscreteValuationRing.addVal R (f.coeff a₀) + (n * a₀ : ℕ)) +
            (IsDiscreteValuationRing.addVal R (g.coeff b₀) + (n * b₀ : ℕ)) := by
          rw [hval_eq, IsDiscreteValuationRing.addVal_mul, mul_add, Nat.cast_add]
          ac_rfl
      _ = dvrGaussVal R n f + dvrGaussVal R n g := by rw [ha₀, hb₀]
  · rw [le_dvrGaussVal_iff]
    intro k
    rw [coeff_mul]
    have hfin_le : ∀ (S : Finset (ℕ × ℕ)),
        (∀ x ∈ S, x.1 + x.2 = k) →
        dvrGaussVal R n f + dvrGaussVal R n g ≤
          IsDiscreteValuationRing.addVal R (∑ x ∈ S, f.coeff x.1 * g.coeff x.2) + (n * k : ℕ) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        simp
      | insert x S hx ih =>
        classical
        intro hS
        rw [Finset.sum_insert hx]
        have hx_sum : x.1 + x.2 = k := hS x (Finset.mem_insert_self x S)
        have h1 : dvrGaussVal R n f + dvrGaussVal R n g ≤
            IsDiscreteValuationRing.addVal R (f.coeff x.1 * g.coeff x.2) + (n * k : ℕ) := by
          calc dvrGaussVal R n f + dvrGaussVal R n g
              ≤ (IsDiscreteValuationRing.addVal R (f.coeff x.1) + (n * x.1 : ℕ)) +
                  (IsDiscreteValuationRing.addVal R (g.coeff x.2) + (n * x.2 : ℕ)) :=
                add_le_add (dvrGaussVal_le_coeff R n f x.1) (dvrGaussVal_le_coeff R n g x.2)
            _ = IsDiscreteValuationRing.addVal R (f.coeff x.1 * g.coeff x.2) + (n * k : ℕ) := by
                rw [IsDiscreteValuationRing.addVal_mul, ← hx_sum, mul_add, Nat.cast_add]
                ac_rfl
        have h2 := ih (fun y hy ↦ hS y (Finset.mem_insert_of_mem hy))
        calc dvrGaussVal R n f + dvrGaussVal R n g
            ≤ min (IsDiscreteValuationRing.addVal R (f.coeff x.1 * g.coeff x.2) + (n * k : ℕ))
                (IsDiscreteValuationRing.addVal R (∑ y ∈ S, f.coeff y.1 * g.coeff y.2) +
                  (n * k : ℕ)) := le_min h1 h2
          _ = min (IsDiscreteValuationRing.addVal R (f.coeff x.1 * g.coeff x.2))
                (IsDiscreteValuationRing.addVal R (∑ y ∈ S, f.coeff y.1 * g.coeff y.2)) +
                  (n * k : ℕ) := by
              rcases le_total (IsDiscreteValuationRing.addVal R (f.coeff x.1 * g.coeff x.2))
                (IsDiscreteValuationRing.addVal R (∑ y ∈ S, f.coeff y.1 * g.coeff y.2)) with h | h
              · rw [min_eq_left (add_le_add h le_rfl), min_eq_left h]
              · rw [min_eq_right (add_le_add h le_rfl), min_eq_right h]
          _ ≤ IsDiscreteValuationRing.addVal R
                (f.coeff x.1 * g.coeff x.2 + ∑ y ∈ S, f.coeff y.1 * g.coeff y.2) +
                  (n * k : ℕ) :=
              add_le_add IsDiscreteValuationRing.addVal_add le_rfl
    exact hfin_le _ (fun _ hx ↦ Finset.mem_antidiagonal.mp hx)

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem coeff_comp_C_mul_X (a : R) (f : R[X]) (j : ℕ) :
    (f.comp (C a * X)).coeff j = f.coeff j * a ^ j := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [add_comp, coeff_add, coeff_add, ihp, ihq, add_mul]
  | monomial k c =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    split_ifs with h
    · subst h
      simp
    · simp [Ne.symm h]

/-- Uniformizer scaling shifts the weight of `PaperLib.Polynomial.dvrGaussVal` by `1`:
for any uniformizer `π` (`Irreducible π`),
`dvrGaussVal R n (f.comp (C π * X)) = dvrGaussVal R (n + 1) f`. -/
theorem dvrGaussVal_comp_C_mul_X {π : R} (hπ : Irreducible π) (n : ℕ) (f : R[X]) :
    dvrGaussVal R n (f.comp (C π * X)) = dvrGaussVal R (n + 1) f := by
  have hterm : ∀ j : ℕ,
      IsDiscreteValuationRing.addVal R ((f.comp (C π * X)).coeff j) + (n * j : ℕ) =
        IsDiscreteValuationRing.addVal R (f.coeff j) + ((n + 1) * j : ℕ) := by
    intro j
    rw [coeff_comp_C_mul_X, IsDiscreteValuationRing.addVal_mul, hπ.addVal_pow, add_assoc,
      ← Nat.cast_add, add_mul, one_mul, add_comm j (n * j)]
  refine le_antisymm ?_ ?_
  · rw [le_dvrGaussVal_iff]
    intro j
    rw [← hterm j]
    exact dvrGaussVal_le_coeff R n (f.comp (C π * X)) j
  · rw [le_dvrGaussVal_iff]
    intro j
    rw [hterm j]
    exact dvrGaussVal_le_coeff R (n + 1) f j

private theorem one_le_addVal_iff_residue_eq_zero (r : R) :
    (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal R r ↔ IsLocalRing.residue R r = 0 := by
  have hres : IsLocalRing.residue R r = 0 ↔ ¬ IsUnit r := by
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) r = 0 ↔ ¬ IsUnit r
    rw [Ideal.Quotient.eq_zero_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rw [hres]
  constructor
  · intro h1 hu
    obtain ⟨u, rfl⟩ := hu
    have hsum : IsDiscreteValuationRing.addVal R (u : R) +
        IsDiscreteValuationRing.addVal R (↑u⁻¹ : R) = 0 := by
      rw [← IsDiscreteValuationRing.addVal_mul, Units.mul_inv, AddValuation.map_one]
    have h0 : IsDiscreteValuationRing.addVal R (u : R) = 0 := by
      exact (add_eq_zero.mp hsum).1
    rw [h0] at h1
    exact absurd h1 (by decide)
  · intro hnu
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [IsDiscreteValuationRing.addVal_zero]
      exact le_top
    · obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_prime (R := R)
      obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hπ.irreducible
      have hk0 : k ≠ 0 := by
        intro hk
        subst hk
        apply hnu
        simp
      have hu0 : IsDiscreteValuationRing.addVal R (u : R) = 0 := by
        have hsum : IsDiscreteValuationRing.addVal R (u : R) +
            IsDiscreteValuationRing.addVal R (↑u⁻¹ : R) = 0 := by
          rw [← IsDiscreteValuationRing.addVal_mul, Units.mul_inv, AddValuation.map_one]
        exact (add_eq_zero.mp hsum).1
      rw [IsDiscreteValuationRing.addVal_mul, hu0, zero_add, hπ.irreducible.addVal_pow]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0

/-- Content valuation lower-bound criterion: `1 ≤ dvrGaussVal R 0 f` if and only if the reduction
of `f` modulo the maximal ideal of `R` vanishes. -/
theorem one_le_dvrGaussVal_zero_iff (f : R[X]) :
    (1 : ℕ∞) ≤ dvrGaussVal R 0 f ↔ f.map (IsLocalRing.residue R) = 0 := by
  rw [le_dvrGaussVal_iff]
  constructor
  · intro h
    ext j
    rw [coeff_map, coeff_zero, ← one_le_addVal_iff_residue_eq_zero]
    simpa using h j
  · intro h j
    rw [zero_mul, Nat.cast_zero, add_zero, one_le_addVal_iff_residue_eq_zero, ← coeff_map, h,
      coeff_zero]

end DVRGaussValuation

end PaperLib.Polynomial

namespace PaperLib.AlgebraicGeometry

open _root_.Polynomial PaperLib.Polynomial

namespace HyperellipticWeierstrass

universe u

section OverLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] {g : ℕ}

/-- Reduction of `E : HyperellipticWeierstrass R g` modulo the maximal ideal of `R` into
`HyperellipticWeierstrass (IsLocalRing.ResidueField R) g`. -/
@[expose] noncomputable def modMaximalIdeal (E : HyperellipticWeierstrass R g) :
    HyperellipticWeierstrass (IsLocalRing.ResidueField R) g :=
  E.map (IsLocalRing.residue R)

/-- Special-fiber reducedness of a generalized hyperelliptic Weierstrass equation `E` over a local
ring `R`: the affine special fiber $y^2 + \bar{Q}(x) y - \bar{P}(x) = 0$ over the residue field
$k = \mathrm{ResidueField}\,R$ is reduced iff $Y^2 + \bar{Q}(X) Y - \bar{P}(X)$ is not a square
$(Y + h(X))^2$ in $k[X][Y]$, i.e., there is no $h \in k[X]$ with $\bar{Q} = 2 h$ and
$\bar{P} = -h^2$. In residue characteristic `2` this reduces to $\bar{Q} \ne 0$ or $\bar{P}$ not
a square in $k[X]$; in residue characteristic `≠ 2` it reduces to $4\bar{P} + \bar{Q}^2 \ne 0$. -/
@[expose] def IsReducedSpecial (E : HyperellipticWeierstrass R g) : Prop :=
  ¬ ∃ h : (IsLocalRing.ResidueField R)[X],
    E.modMaximalIdeal.Q = 2 * h ∧ E.modMaximalIdeal.P = -(h ^ 2)

theorem isReducedSpecial_def (E : HyperellipticWeierstrass R g) :
    E.IsReducedSpecial =
      (¬ ∃ h : (IsLocalRing.ResidueField R)[X],
        E.modMaximalIdeal.Q = 2 * h ∧ E.modMaximalIdeal.P = -(h ^ 2)) :=
  rfl

/-- In residue characteristic `2`, `E.IsReducedSpecial` reduces to
`E.modMaximalIdeal.Q ≠ 0 ∨ ¬ ∃ h, E.modMaximalIdeal.P = h ^ 2`. -/
theorem isReducedSpecial_iff_of_two_eq_zero (E : HyperellipticWeierstrass R g)
    (h2 : (2 : IsLocalRing.ResidueField R) = 0) :
    E.IsReducedSpecial ↔
      E.modMaximalIdeal.Q ≠ 0 ∨
        ¬ ∃ h : (IsLocalRing.ResidueField R)[X], E.modMaximalIdeal.P = h ^ 2 := by
  have h2p : (2 : (IsLocalRing.ResidueField R)[X]) = 0 := by
    rw [← map_ofNat C 2, h2, map_zero]
  have hneg : ∀ p : (IsLocalRing.ResidueField R)[X], -p = p := fun p ↦
    neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, h2p, zero_mul])
  rw [isReducedSpecial_def]
  constructor
  · intro hred
    by_cases hQ : E.modMaximalIdeal.Q = 0
    · refine Or.inr fun ⟨h, hP⟩ ↦ hred ⟨h, ?_, ?_⟩
      · rw [hQ, h2p, zero_mul]
      · rw [hneg, hP]
    · exact Or.inl hQ
  · rintro (hQ | hP) ⟨h, hQh, hPh⟩
    · exact hQ (by rw [hQh, h2p, zero_mul])
    · exact hP ⟨h, by rw [hPh, hneg]⟩

/-- In residue characteristic `≠ 2`, `E.IsReducedSpecial` reduces to
`E.modMaximalIdeal.completedSquarePoly ≠ 0` (i.e. $4 \bar{P} + \bar{Q}^2 \ne 0$). -/
theorem isReducedSpecial_iff_of_two_ne_zero (E : HyperellipticWeierstrass R g)
    (h2 : (2 : IsLocalRing.ResidueField R) ≠ 0) :
    E.IsReducedSpecial ↔ E.modMaximalIdeal.completedSquarePoly ≠ 0 := by
  rw [isReducedSpecial_def, completedSquarePoly_def]
  constructor
  · intro hred hzero
    refine hred ⟨C ((2 : IsLocalRing.ResidueField R)⁻¹) * E.modMaximalIdeal.Q, ?_, ?_⟩
    · have h2C : (2 : (IsLocalRing.ResidueField R)[X]) = C (2 : IsLocalRing.ResidueField R) := rfl
      rw [h2C, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h2, map_one, one_mul]
    · have h4ne : (4 : (IsLocalRing.ResidueField R)[X]) ≠ 0 := by
        have h4 : (4 : IsLocalRing.ResidueField R) ≠ 0 := by
          have : (4 : IsLocalRing.ResidueField R) = 2 * 2 := by norm_num
          rw [this]
          exact mul_ne_zero h2 h2
        change C (4 : IsLocalRing.ResidueField R) ≠ 0
        exact C_ne_zero.mpr h4
      have h2inv : (2 : (IsLocalRing.ResidueField R)[X]) *
          C ((2 : IsLocalRing.ResidueField R)⁻¹) = 1 := by
        have h2C : (2 : (IsLocalRing.ResidueField R)[X]) =
            C (2 : IsLocalRing.ResidueField R) := rfl
        rw [h2C, ← C_mul, mul_inv_cancel₀ h2, map_one]
      have hmul : (4 : (IsLocalRing.ResidueField R)[X]) *
          (E.modMaximalIdeal.P +
            (C ((2 : IsLocalRing.ResidueField R)⁻¹) * E.modMaximalIdeal.Q) ^ 2) = 0 := by
        calc (4 : (IsLocalRing.ResidueField R)[X]) *
              (E.modMaximalIdeal.P +
                (C ((2 : IsLocalRing.ResidueField R)⁻¹) * E.modMaximalIdeal.Q) ^ 2)
            = 4 * E.modMaximalIdeal.P +
                ((2 * C ((2 : IsLocalRing.ResidueField R)⁻¹)) * E.modMaximalIdeal.Q) ^ 2 := by
              ring
          _ = 4 * E.modMaximalIdeal.P + E.modMaximalIdeal.Q ^ 2 := by
              rw [h2inv, one_mul]
          _ = 0 := hzero
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_left h4ne)
  · intro hne ⟨h, hQ, hP⟩
    apply hne
    rw [hQ, hP]
    ring

/-- Special-fiber non-reducedness indicator $\varepsilon(E) \in \{0, 1\}$ (`0` if reduced, `1` if
non-reduced). -/
noncomputable def epsilon (E : HyperellipticWeierstrass R g) : ℕ := by
  classical
  exact if E.IsReducedSpecial then 0 else 1

theorem epsilon_def (E : HyperellipticWeierstrass R g) [Decidable E.IsReducedSpecial] :
    E.epsilon = if E.IsReducedSpecial then 0 else 1 := by
  unfold epsilon
  classical
  split_ifs <;> rfl

theorem epsilon_eq_zero_iff (E : HyperellipticWeierstrass R g) :
    E.epsilon = 0 ↔ E.IsReducedSpecial := by
  classical
  rw [epsilon_def]
  split_ifs with h <;> simp [h]

theorem epsilon_eq_one_iff (E : HyperellipticWeierstrass R g) :
    E.epsilon = 1 ↔ ¬ E.IsReducedSpecial := by
  classical
  rw [epsilon_def]
  split_ifs with h <;> simp [h]

theorem epsilon_le_one (E : HyperellipticWeierstrass R g) : E.epsilon ≤ 1 := by
  classical
  rw [epsilon_def]
  split_ifs <;> omega

/-- Equation-level vanishing order $\delta_0(y) := \min\{2\,\mathrm{ord}_0(\bar{Q}),
\mathrm{ord}_0(\bar{P})\} \in \mathbb{N}_\infty$ at $x = 0$ on the special fiber, expressed
junk-free via `emultiplicity X`. -/
noncomputable def delta0 (E : HyperellipticWeierstrass R g) : ℕ∞ :=
  min (2 * emultiplicity (X : (IsLocalRing.ResidueField R)[X]) E.modMaximalIdeal.Q)
    (emultiplicity (X : (IsLocalRing.ResidueField R)[X]) E.modMaximalIdeal.P)

theorem delta0_def (E : HyperellipticWeierstrass R g) :
    E.delta0 =
      min (2 * emultiplicity (X : (IsLocalRing.ResidueField R)[X]) E.modMaximalIdeal.Q)
        (emultiplicity (X : (IsLocalRing.ResidueField R)[X]) E.modMaximalIdeal.P) := by
  rfl

end OverLocalRing

section OverDVR

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {g : ℕ}

/-- Equation-level multiplicity $\lambda_0(y) := \min\{2 \mu_0(Q), \mu_0(P)\} \in \mathbb{N}_\infty$
at $x = 0$, where $\mu_0 = \mathrm{dvrGaussVal}\,R\,1$. -/
noncomputable def lambda0 (E : HyperellipticWeierstrass R g) : ℕ∞ :=
  min (2 * dvrGaussVal R 1 E.Q) (dvrGaussVal R 1 E.P)

theorem lambda0_def (E : HyperellipticWeierstrass R g) :
    E.lambda0 = min (2 * dvrGaussVal R 1 E.Q) (dvrGaussVal R 1 E.P) := by
  rfl

/-- Uniform finite upper bound on `(E.changeY H hH).lambda0` whenever `1 ≤ g` and `E.discr ≠ 0`. -/
theorem lambda0_changeY_ne_top_and_bdd (hg : 1 ≤ g) {E : HyperellipticWeierstrass R g}
    (hΔ : E.discr ≠ 0) :
    ∃ B : ℕ, ∀ (H : R[X]) (hH : H.natDegree ≤ g + 1), (E.changeY H hH).lambda0 ≤ (B : ℕ∞) := by
  rcases ne_zero_or_ne_zero_of_hyperellipticDiscr_ne_zero hg E.natDegree_Q_le E.natDegree_P_le hΔ
    with ⟨h2, hQ0⟩ | ⟨_, hF0⟩
  · have hQ_val : dvrGaussVal R 1 E.Q ≠ ⊤ := (dvrGaussVal_eq_top_iff R).not.mpr hQ0
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp hQ_val
    refine ⟨2 * b, fun H hH ↦ ?_⟩
    have hQ_eq : (E.changeY H hH).Q = E.Q := by
      rw [changeY_Q]
      have h2C : (2 * H : R[X]) = C (2 : R) * H := rfl
      rw [h2C, h2, map_zero, zero_mul, sub_zero]
    calc (E.changeY H hH).lambda0
        ≤ 2 * dvrGaussVal R 1 (E.changeY H hH).Q := min_le_left _ _
      _ = 2 * (b : ℕ∞) := by rw [hQ_eq, ← hb]
      _ = ((2 * b : ℕ) : ℕ∞) := by norm_cast
  · have hF_val : dvrGaussVal R 1 E.completedSquarePoly ≠ ⊤ :=
      (dvrGaussVal_eq_top_iff R).not.mpr hF0
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp hF_val
    refine ⟨b, fun H hH ↦ ?_⟩
    have hF_inv : (E.changeY H hH).completedSquarePoly = E.completedSquarePoly := by
      rw [completedSquarePoly_def, completedSquarePoly_def, changeY_Q, changeY_P]
      ring
    set E' := E.changeY H hH
    have hQ2_val : dvrGaussVal R 1 (E'.Q ^ 2) = 2 * dvrGaussVal R 1 E'.Q := by
      rw [sq, dvrGaussVal_mul, two_mul]
    have hle_F : E'.lambda0 ≤ dvrGaussVal R 1 E'.completedSquarePoly := by
      rcases le_or_gt (2 * dvrGaussVal R 1 E'.Q) (dvrGaussVal R 1 E'.completedSquarePoly)
        with hle | hgt
      · exact (min_le_left _ _).trans hle
      · have hub : dvrGaussVal R 1 (C (4 : R) * E'.P) ≤ dvrGaussVal R 1 E'.completedSquarePoly := by
          by_contra! hlt_4P
          have h1 := min_le_dvrGaussVal_add R 1 (C (4 : R) * E'.P) (E'.Q ^ 2)
          have hsum_eq : C (4 : R) * E'.P + E'.Q ^ 2 = E'.completedSquarePoly := rfl
          rw [hsum_eq, hQ2_val] at h1
          exact not_lt_of_ge h1 (lt_min hlt_4P hgt)
        rw [dvrGaussVal_mul, dvrGaussVal_C] at hub
        exact (min_le_right _ _).trans
          ((by simp : dvrGaussVal R 1 E'.P ≤
            IsDiscreteValuationRing.addVal R 4 + dvrGaussVal R 1 E'.P).trans hub)
    exact hle_F.trans (by rw [hF_inv, ← hb])

/-- The set of finite values `{k : ℕ | ∃ H, H.natDegree ≤ g + 1 ∧ (E.changeY H hH).lambda0 = k}`
is bounded above (`BddAbove`) whenever `1 ≤ g` and `E.discr ≠ 0`. -/
theorem bddAbove_lambda0_nat_set (hg : 1 ≤ g) {E : HyperellipticWeierstrass R g}
    (hΔ : E.discr ≠ 0) :
    BddAbove {k : ℕ | ∃ (H : R[X]) (hH : H.natDegree ≤ g + 1), (E.changeY H hH).lambda0 = k} := by
  obtain ⟨B, hB⟩ := lambda0_changeY_ne_top_and_bdd hg hΔ
  refine ⟨B, fun k hk ↦ ?_⟩
  obtain ⟨H, hH, hEq⟩ := hk
  exact ENat.natCast_le_natCast.mp (hEq ▸ hB H hH)

/-- Intrinsic multiplicity $\lambda(p_0) := \sup_H \lambda_0(y + H(x)) \in \mathbb{N}$ of `E`
at $x = 0$ (achieved whenever `1 ≤ g` and `E.discr ≠ 0`). -/
noncomputable def lambdaAtZero (E : HyperellipticWeierstrass R g) : ℕ :=
  sSup {k : ℕ | ∃ (H : R[X]) (hH : H.natDegree ≤ g + 1), (E.changeY H hH).lambda0 = k}

theorem lambdaAtZero_def (E : HyperellipticWeierstrass R g) :
    E.lambdaAtZero =
      sSup {k : ℕ | ∃ (H : R[X]) (hH : H.natDegree ≤ g + 1), (E.changeY H hH).lambda0 = k} := by
  rfl

/-- Intrinsic multiplicity $\lambda(p)$ at a rational $x$-coordinate $c \in R$ (via translation
`E.translateX c`). -/
@[expose] noncomputable def lambdaAt (E : HyperellipticWeierstrass R g) (c : R) : ℕ :=
  (E.translateX c).lambdaAtZero

/-- Intrinsic multiplicity $\lambda(p_\infty)$ at $x = \infty$ (via `E.atInfinity`). -/
@[expose] noncomputable def lambdaAtInfinity (E : HyperellipticWeierstrass R g) : ℕ :=
  E.atInfinity.lambdaAtZero

/-- `lambdaAtZero` is achieved by some $y$-shift $z = y + H(x)$ with `H.natDegree ≤ g + 1`
whenever `1 ≤ g` and `E.discr ≠ 0`. -/
theorem exists_changeY_lambda0_eq_lambdaAtZero (hg : 1 ≤ g) {E : HyperellipticWeierstrass R g}
    (hΔ : E.discr ≠ 0) :
    ∃ (H : R[X]) (hH : H.natDegree ≤ g + 1),
      (E.changeY H hH).lambda0 = (E.lambdaAtZero : ℕ∞) := by
  obtain ⟨B, hB⟩ := lambda0_changeY_ne_top_and_bdd hg hΔ
  let S : Set ℕ :=
    {k : ℕ | ∃ (H : R[X]) (hH : H.natDegree ≤ g + 1), (E.changeY H hH).lambda0 = k}
  have h0_deg : (0 : R[X]).natDegree ≤ g + 1 := by
    rw [natDegree_zero]
    exact Nat.zero_le _
  have hc0 : E.changeY 0 h0_deg = E := by
    refine HyperellipticWeierstrass.ext ?_ ?_
    · rw [changeY_Q, mul_zero, sub_zero]
    · rw [changeY_P, mul_zero, add_zero, sq, mul_zero, sub_zero]
  have h0_le : E.lambda0 ≤ (B : ℕ∞) := by
    rw [← hc0]
    exact hB 0 h0_deg
  have h0_ne : E.lambda0 ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top B) h0_le
  obtain ⟨k₀, hk₀⟩ := ENat.ne_top_iff_exists.mp h0_ne
  have hS_ne : S.Nonempty := ⟨k₀, 0, h0_deg, by rw [hc0, hk₀]⟩
  have hS_bdd : BddAbove S := bddAbove_lambda0_nat_set hg hΔ
  exact Nat.sSup_mem hS_ne hS_bdd

/-- **Pointed Weierstrass discriminant valuation formula**: if $E_1$ is obtained from $E$ by
$x = \pi x_1$ and $y = \pi^r y_1 + H(x)$ ($\deg H \le g + 1$) for a uniformizer $\pi$ of `R`
(`Irreducible π`), so that `(E.changeY H hH).Q.comp (C π * X) = C (π ^ r) * E₁.Q` and
`(E.changeY H hH).P.comp (C π * X) = C ((π ^ r) ^ 2) * E₁.P`, then
`addVal R E₁.discr + 2 * (2 * g + 1) * (2 * r) = addVal R E.discr + 2 * (2 * g + 1) * (g + 1)`. -/
theorem addVal_discr_pointedStep {π : R} (hπ : Irreducible π) (r : ℕ)
    (E E₁ : HyperellipticWeierstrass R g) (H : R[X]) (hH : H.natDegree ≤ g + 1)
    (hQ_rel : (E.changeY H hH).Q.comp (C π * X) = C (π ^ r) * E₁.Q)
    (hP_rel : (E.changeY H hH).P.comp (C π * X) = C ((π ^ r) ^ 2) * E₁.P) :
    IsDiscreteValuationRing.addVal R E₁.discr + (2 * (2 * g + 1) * (2 * r) : ℕ) =
      IsDiscreteValuationRing.addVal R E.discr + (2 * (2 * g + 1) * (g + 1) : ℕ) := by
  have hscale := hyperellipticDiscr_scaleXY π (π ^ r)
    (E.changeY H hH).natDegree_Q_le (E.changeY H hH).natDegree_P_le
    E₁.natDegree_Q_le E₁.natDegree_P_le hQ_rel hP_rel
  have hval := congrArg (IsDiscreteValuationRing.addVal R) hscale
  rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul, ← pow_mul,
    hπ.addVal_pow, hπ.addVal_pow, ← discr_def, ← discr_def, discr_changeY] at hval
  have he1 : r * (4 * (2 * g + 1)) = 2 * (2 * g + 1) * (2 * r) := by ring
  have he2 : 2 * (g + 1) * (2 * g + 1) = 2 * (2 * g + 1) * (g + 1) := by ring
  rw [he1, he2, add_comm _ (IsDiscreteValuationRing.addVal R E₁.discr),
    add_comm _ (IsDiscreteValuationRing.addVal R E.discr)] at hval
  exact hval

/-- **Special-fiber reducedness parity theorem for pointed Weierstrass steps**: let `E` be a
generalized hyperelliptic Weierstrass equation of formal genus `1 ≤ g` with `E.discr ≠ 0` over a
discrete valuation ring `R` with uniformizer `π`, let `H` be an attaining $y$-shift
(`(E.changeY H hH).lambda0 = E.lambdaAtZero`), and let `E₁` be obtained via $x = \pi x_1$ and
$z = \pi^{\lfloor \lambda(p_0)/2 \rfloor} y_1$. Then `E₁` has reduced special fiber if and only if
`E.lambdaAtZero` is even. -/
theorem isReducedSpecial_pointedStep_iff (hg : 1 ≤ g) {E E₁ : HyperellipticWeierstrass R g}
    (hΔ : E.discr ≠ 0) {π : R} (hπ : Irreducible π)
    (H : R[X]) (hH : H.natDegree ≤ g + 1)
    (hlam : (E.changeY H hH).lambda0 = (E.lambdaAtZero : ℕ∞))
    (hQ_rel : (E.changeY H hH).Q.comp (C π * X) = C (π ^ (E.lambdaAtZero / 2)) * E₁.Q)
    (hP_rel : (E.changeY H hH).P.comp (C π * X) = C ((π ^ (E.lambdaAtZero / 2)) ^ 2) * E₁.P) :
    E₁.IsReducedSpecial ↔ Even E.lambdaAtZero := by
  set E' := E.changeY H hH
  set lam : ℕ := E.lambdaAtZero
  set r : ℕ := lam / 2
  have hQ_val : dvrGaussVal R 1 E'.Q = (r : ℕ∞) + dvrGaussVal R 0 E₁.Q := by
    rw [← dvrGaussVal_comp_C_mul_X R hπ 0 E'.Q, hQ_rel, dvrGaussVal_mul, dvrGaussVal_C,
      hπ.addVal_pow]
  have hP_val : dvrGaussVal R 1 E'.P = ((2 * r : ℕ) : ℕ∞) + dvrGaussVal R 0 E₁.P := by
    rw [← dvrGaussVal_comp_C_mul_X R hπ 0 E'.P, hP_rel, dvrGaussVal_mul, dvrGaussVal_C,
      ← pow_mul, mul_comm r 2, hπ.addVal_pow]
  constructor
  · intro hred
    by_contra hnot_even
    rw [Nat.not_even_iff_odd] at hnot_even
    have hlam_eq : lam = 2 * r + 1 := by
      obtain ⟨k, hk⟩ := hnot_even
      omega
    have hQ_ge : (1 : ℕ∞) ≤ dvrGaussVal R 0 E₁.Q := by
      have h1 : (lam : ℕ∞) ≤ 2 * dvrGaussVal R 1 E'.Q := hlam ▸ min_le_left _ _
      rw [hQ_val, hlam_eq] at h1
      rcases eq_or_ne (dvrGaussVal R 0 E₁.Q) ⊤ with htop | hne
      · rw [htop]; exact le_top
      · obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hne
        rw [← ha] at h1 ⊢
        norm_cast at h1 ⊢
        omega
    have hP_ge : (1 : ℕ∞) ≤ dvrGaussVal R 0 E₁.P := by
      have h1 : (lam : ℕ∞) ≤ dvrGaussVal R 1 E'.P := hlam ▸ min_le_right _ _
      rw [hP_val, hlam_eq] at h1
      rcases eq_or_ne (dvrGaussVal R 0 E₁.P) ⊤ with htop | hne
      · rw [htop]; exact le_top
      · obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp hne
        rw [← hb] at h1 ⊢
        norm_cast at h1 ⊢
        omega
    have hQ0 : E₁.modMaximalIdeal.Q = 0 := by
      rw [modMaximalIdeal, map_Q]
      exact (one_le_dvrGaussVal_zero_iff R E₁.Q).mp hQ_ge
    have hP0 : E₁.modMaximalIdeal.P = 0 := by
      rw [modMaximalIdeal, map_P]
      exact (one_le_dvrGaussVal_zero_iff R E₁.P).mp hP_ge
    exact hred ⟨0, by simp [hQ0], by simp [hP0]⟩
  · intro heven
    have hlam_eq : lam = 2 * r := by
      obtain ⟨k, hk⟩ := heven
      omega
    rintro ⟨h, hQbar, hPbar⟩
    have hdegPbar : E₁.modMaximalIdeal.P.natDegree ≤ 2 * r := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [modMaximalIdeal, map_P, coeff_map,
        ← PaperLib.Polynomial.one_le_addVal_iff_residue_eq_zero]
      have hc := congrArg (fun f : R[X] ↦ f.coeff k) hP_rel
      simp only [PaperLib.Polynomial.coeff_comp_C_mul_X, coeff_C_mul] at hc
      have hv := congrArg (IsDiscreteValuationRing.addVal R) hc
      rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul,
        ← pow_mul, mul_comm r 2, hπ.addVal_pow, hπ.addVal_pow] at hv
      rcases eq_or_ne (IsDiscreteValuationRing.addVal R (E₁.P.coeff k)) ⊤ with htop | hne
      · rw [htop]; exact le_top
      · obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hne
        rw [← ha] at hv ⊢
        rcases eq_or_ne (IsDiscreteValuationRing.addVal R (E'.P.coeff k)) ⊤ with htop' | hne'
        · rw [htop', top_add] at hv
          exact absurd hv (by exact_mod_cast (ENat.natCast_ne_top (2 * r + a)).symm)
        · obtain ⟨c, hc'⟩ := ENat.ne_top_iff_exists.mp hne'
          rw [← hc'] at hv
          norm_cast at hv ⊢
          omega
    have hdeg_h_r : h.natDegree ≤ r := by
      rcases eq_or_ne h 0 with rfl | hh0
      · simp
      · have hsq : (-(h ^ 2)).natDegree = 2 * h.natDegree := by
          rw [natDegree_neg, natDegree_pow]
        rw [← hPbar] at hsq
        omega
    have hdeg_h_g : h.natDegree ≤ g + 1 := by
      rcases eq_or_ne h 0 with rfl | hh0
      · simp
      · have hsq : (-(h ^ 2)).natDegree = 2 * h.natDegree := by
          rw [natDegree_neg, natDegree_pow]
        have hle := E₁.modMaximalIdeal.natDegree_P_le
        rw [hPbar, hsq] at hle
        omega
    have hsurj : Function.Surjective (IsLocalRing.residue R) := Ideal.Quotient.mk_surjective
    let c : ℕ → R := fun j ↦ Classical.choose (hsurj (h.coeff j))
    have hc_spec : ∀ j, IsLocalRing.residue R (c j) = h.coeff j :=
      fun j ↦ Classical.choose_spec (hsurj (h.coeff j))
    let hLift : R[X] := ∑ j ∈ h.support, monomial j (c j)
    let H₁ : R[X] := ∑ j ∈ h.support, monomial j (c j * π ^ (r - j))
    have hsum_coeff : ∀ (f : ℕ → R[X]) (k : ℕ),
        (∑ j ∈ h.support, f j).coeff k = ∑ j ∈ h.support, (f j).coeff k := fun f k ↦
      map_sum (lcoeff R k) f h.support
    have hhLift_map : hLift.map (IsLocalRing.residue R) = h := by
      ext j
      rw [coeff_map]
      simp only [hLift, hsum_coeff, coeff_monomial]
      by_cases hj : j ∈ h.support
      · rw [Finset.sum_eq_single j]
        · simp [hc_spec]
        · intro b _ hbj; simp [hbj]
        · intro hnot; exact absurd hj hnot
      · rw [Finset.sum_eq_zero, map_zero, notMem_support_iff.mp hj]
        intro b hb
        have hbj : b ≠ j := fun heq ↦ hj (heq ▸ hb)
        simp [hbj]
    have hH₁_deg : H₁.natDegree ≤ g + 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      simp only [H₁, hsum_coeff, coeff_monomial]
      apply Finset.sum_eq_zero
      intro j hj
      have hj_le : j ≤ g + 1 := (le_natDegree_of_mem_supp j hj).trans hdeg_h_g
      have hjk : j ≠ k := by omega
      simp [hjk]
    have hH₁_comp : H₁.comp (C π * X) = C (π ^ r) * hLift := by
      ext k
      rw [PaperLib.Polynomial.coeff_comp_C_mul_X, coeff_C_mul]
      simp only [H₁, hLift, hsum_coeff, coeff_monomial]
      by_cases hk : k ∈ h.support
      · have hk_le : k ≤ r := (le_natDegree_of_mem_supp k hk).trans hdeg_h_r
        rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
        · simp only [Finsupp.single_eq_same, mul_assoc, ← pow_add, Nat.sub_add_cancel hk_le]
          ring
        · intro b _ hbk; simp [hbk]
        · intro hnot; exact absurd hk hnot
        · intro b _ hbk; simp [hbk]
        · intro hnot; exact absurd hk hnot
      · rw [Finset.sum_eq_zero, Finset.sum_eq_zero, zero_mul, mul_zero]
        · intro b hb; have hbk : b ≠ k := fun heq ↦ hk (heq ▸ hb); simp [hbk]
        · intro b hb; have hbk : b ≠ k := fun heq ↦ hk (heq ▸ hb); simp [hbk]
    have hHH₁_deg : (H + H₁).natDegree ≤ g + 1 :=
      (natDegree_add_le H H₁).trans (max_le hH hH₁_deg)
    let E'' := E.changeY (H + H₁) hHH₁_deg
    let Q₁' : R[X] := E₁.Q - 2 * hLift
    let P₁' : R[X] := E₁.P + E₁.Q * hLift - hLift ^ 2
    have hQ''_rel : E''.Q.comp (C π * X) = C (π ^ r) * Q₁' := by
      have hQ''_eq : E''.Q = E'.Q - 2 * H₁ := by
        simp only [E'', E', changeY_Q]; ring
      rw [hQ''_eq, sub_comp, mul_comp, show (2 : R[X]).comp (C π * X) = 2 by
        rw [show (2 : R[X]) = C (2 : R) from rfl, C_comp], hQ_rel, hH₁_comp]
      simp only [Q₁']
      ring
    have hP''_rel : E''.P.comp (C π * X) = C ((π ^ r) ^ 2) * P₁' := by
      have hP''_eq : E''.P = E'.P + E'.Q * H₁ - H₁ ^ 2 := by
        simp only [E'', E', changeY_P, changeY_Q]; ring
      rw [hP''_eq, sub_comp, add_comp, mul_comp, pow_comp, hP_rel, hQ_rel, hH₁_comp]
      simp only [P₁', map_pow]
      ring
    have hQ₁'_bar : Q₁'.map (IsLocalRing.residue R) = 0 := by
      simp only [Q₁', Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, hhLift_map]
      rw [modMaximalIdeal, map_Q] at hQbar
      rw [hQbar, sub_self]
    have hP₁'_bar : P₁'.map (IsLocalRing.residue R) = 0 := by
      simp only [P₁', Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_pow, hhLift_map]
      rw [modMaximalIdeal, map_Q] at hQbar
      rw [modMaximalIdeal, map_P] at hPbar
      rw [hQbar, hPbar]
      ring
    have hQ₁'_ge : (1 : ℕ∞) ≤ dvrGaussVal R 0 Q₁' :=
      (one_le_dvrGaussVal_zero_iff R Q₁').mpr hQ₁'_bar
    have hP₁'_ge : (1 : ℕ∞) ≤ dvrGaussVal R 0 P₁' :=
      (one_le_dvrGaussVal_zero_iff R P₁').mpr hP₁'_bar
    have hQ''_ge : ((2 * r + 1 : ℕ) : ℕ∞) ≤ 2 * dvrGaussVal R 1 E''.Q := by
      have hv : dvrGaussVal R 1 E''.Q = (r : ℕ∞) + dvrGaussVal R 0 Q₁' := by
        rw [← dvrGaussVal_comp_C_mul_X R hπ 0 E''.Q, hQ''_rel, dvrGaussVal_mul, dvrGaussVal_C,
          hπ.addVal_pow]
      rw [hv]
      have h1 : ((r + 1 : ℕ) : ℕ∞) ≤ (r : ℕ∞) + dvrGaussVal R 0 Q₁' := by
        rw [Nat.cast_add, Nat.cast_one]
        exact add_le_add le_rfl hQ₁'_ge
      have h2 : ((2 * (r + 1) : ℕ) : ℕ∞) ≤ 2 * ((r : ℕ∞) + dvrGaussVal R 0 Q₁') := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        gcongr
      exact (ENat.natCast_le_natCast.mpr (by omega)).trans h2
    have hP''_ge : ((2 * r + 1 : ℕ) : ℕ∞) ≤ dvrGaussVal R 1 E''.P := by
      have hv : dvrGaussVal R 1 E''.P = ((2 * r : ℕ) : ℕ∞) + dvrGaussVal R 0 P₁' := by
        rw [← dvrGaussVal_comp_C_mul_X R hπ 0 E''.P, hP''_rel, dvrGaussVal_mul, dvrGaussVal_C,
          ← pow_mul, mul_comm r 2, hπ.addVal_pow]
      rw [hv, Nat.cast_add, Nat.cast_one]
      exact add_le_add le_rfl hP₁'_ge
    have hlam''_ge : ((2 * r + 1 : ℕ) : ℕ∞) ≤ E''.lambda0 := by
      rw [lambda0_def]
      exact le_min hQ''_ge hP''_ge
    obtain ⟨B, hB⟩ := lambda0_changeY_ne_top_and_bdd hg hΔ
    have hne_top : E''.lambda0 ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top B) (hB (H + H₁) hHH₁_deg)
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
    have hk_ge : 2 * r + 1 ≤ k := ENat.natCast_le_natCast.mp (hk ▸ hlam''_ge)
    have hk_le : k ≤ E.lambdaAtZero := by
      rw [lambdaAtZero_def]
      exact le_csSup (bddAbove_lambda0_nat_set hg hΔ) ⟨H + H₁, hHH₁_deg, hk.symm⟩
    omega

/-- **Pointed Weierstrass reducedness indicator formula**: under the hypotheses of
`isReducedSpecial_pointedStep_iff`, `E₁.epsilon = E.lambdaAtZero % 2`. -/
theorem epsilon_pointedStep (hg : 1 ≤ g) {E E₁ : HyperellipticWeierstrass R g}
    (hΔ : E.discr ≠ 0) {π : R} (hπ : Irreducible π)
    (H : R[X]) (hH : H.natDegree ≤ g + 1)
    (hlam : (E.changeY H hH).lambda0 = (E.lambdaAtZero : ℕ∞))
    (hQ_rel : (E.changeY H hH).Q.comp (C π * X) = C (π ^ (E.lambdaAtZero / 2)) * E₁.Q)
    (hP_rel : (E.changeY H hH).P.comp (C π * X) = C ((π ^ (E.lambdaAtZero / 2)) ^ 2) * E₁.P) :
    E₁.epsilon = E.lambdaAtZero % 2 := by
  have hpar := isReducedSpecial_pointedStep_iff hg hΔ hπ H hH hlam hQ_rel hP_rel
  classical
  rw [epsilon_def]
  split_ifs with hred
  · obtain ⟨k, hk⟩ := hpar.mp hred
    omega
  · have hodd : ¬ Even E.lambdaAtZero := fun hev ↦ hred (hpar.mpr hev)
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨k, hk⟩ := hodd
    omega

end OverDVR

end HyperellipticWeierstrass

end PaperLib.AlgebraicGeometry
