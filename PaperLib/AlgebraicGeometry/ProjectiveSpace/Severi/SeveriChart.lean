module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Severi.SeveriBasis

import Mathlib.RingTheory.Filtration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalized Affine Chart and Minimal Degree Filtration

Affine chart machinery at $Z_0 = 1$ and minimal total degree filtration calculus on multivariate
polynomials for Severi's classification in $\mathbb{P}^5_K$.

## Main definitions

- `PaperLib.AlgebraicGeometry.ProjectiveSpace.IsNormalizedSeveriAtOrigin`: coordinate-normalized
  Severi hypotheses at $[e_0]$ with $\widehat{T}_{[e_0]} X = \{z_3 = z_4 = z_5 = 0\}$.
- `PaperLib.AlgebraicGeometry.ProjectiveSpace.liftIdx`, `affLift`, `affChart`, `dehomAlgHom`,
  `affIdeal`, `homogPoly`: affine chart coordinates, dehomogenization, and homogenization section.
- `PaperLib.AlgebraicGeometry.ProjectiveSpace.HasMinDeg`: minimal total degree filtration on
  multivariate polynomials.

## Main results

- `PaperLib.AlgebraicGeometry.ProjectiveSpace.dehomAlgHom_mem_affIdeal_iff` and `isPrime_affIdeal`:
  cone-chart ideal correspondence and primeness of $I(X_{\mathrm{aff}})$.
- `PaperLib.AlgebraicGeometry.ProjectiveSpace.hasMinDeg_succ_of_pderiv` and
  `hasMinDeg_of_eval_zero_ne_zero_mul`: characteristic-zero derivative and unit-factor criteria.
- `PaperLib.AlgebraicGeometry.ProjectiveSpace.hasMinDeg_taylor_inr`: first-order polynomial Taylor
  remainder bound in the normal variables.

## References

* F. Severi, *Intorno ai punti doppi impropri di una superficie generale dello spazio a quattro
  dimensioni, e ai suoi punti tripli apparenti*, Rend. Circ. Mat. Palermo **15** (1901), 33–51.
* E. Mezzetti and D. Portelli, *A tour through some classical theorems on algebraic surfaces*,
  An. Ştiinţ. Univ. Ovidius Constanţa Ser. Mat. **5** (1997), no. 2, 51–78.
-/

public section

open MvPolynomial Matrix
open scoped LinearAlgebra.Projectivization

namespace PaperLib.AlgebraicGeometry.ProjectiveSpace

section AffineChart

/-- Coordinate-normalized Severi surface hypotheses at $[e_0]$: `IsClosedSeveriSurface K X`,
$e_0 \in \widehat{X}$, and $\widehat{T}_{[e_0]} X = \{z \in K^6 : z_3 = z_4 = z_5 = 0\}$. -/
@[expose]
def IsNormalizedSeveriAtOrigin (K : Type*) [Field K] (X : Set (ℙ K (Fin 6 → K))) : Prop :=
  IsClosedSeveriSurface K X ∧
    Pi.single 0 (1 : K) ∈ Projectivization.affineCone X ∧
    ∀ he0 : (Pi.single 0 (1 : K) : Fin 6 → K) ≠ 0,
      Projectivization.affineTangentSpace X (Projectivization.mk K (Pi.single 0 1) he0) =
        {z : Fin 6 → K | z 3 = 0 ∧ z 4 = 0 ∧ z 5 = 0}

/-- Embedding of affine chart coordinate indices $\mathrm{Fin}\,2 \oplus \mathrm{Fin}\,3$ into
homogeneous coordinate indices $\{1, 2, 3, 4, 5\} \subseteq \mathrm{Fin}\,6$. -/
@[expose]
def liftIdx : Fin 2 ⊕ Fin 3 → Fin 6
  | Sum.inl 0 => 1
  | Sum.inl 1 => 2
  | Sum.inr 0 => 3
  | Sum.inr 1 => 4
  | Sum.inr 2 => 5

/-- `liftIdx` sends `Sum.inl 0` to homogeneous index `1`. -/
@[simp] theorem liftIdx_inl_zero : liftIdx (Sum.inl 0) = 1 := rfl

/-- `liftIdx` sends `Sum.inl 1` to homogeneous index `2`. -/
@[simp] theorem liftIdx_inl_one : liftIdx (Sum.inl 1) = 2 := rfl

/-- `liftIdx` sends `Sum.inr 0` to homogeneous index `3`. -/
@[simp] theorem liftIdx_inr_zero : liftIdx (Sum.inr 0) = 3 := rfl

/-- `liftIdx` sends `Sum.inr 1` to homogeneous index `4`. -/
@[simp] theorem liftIdx_inr_one : liftIdx (Sum.inr 1) = 4 := rfl

/-- `liftIdx` sends `Sum.inr 2` to homogeneous index `5`. -/
@[simp] theorem liftIdx_inr_two : liftIdx (Sum.inr 2) = 5 := rfl

/-- Affine chart lift $(u, w) \mapsto (1, u_0, u_1, w_0, w_1, w_2) \in K^6$. -/
@[expose]
def affLift {K : Type*} [One K] (uw : Fin 2 ⊕ Fin 3 → K) : Fin 6 → K :=
  ![1, uw (Sum.inl 0), uw (Sum.inl 1), uw (Sum.inr 0), uw (Sum.inr 1), uw (Sum.inr 2)]

/-- Homogeneous $0$-th coordinate of `affLift uw`. -/
@[simp]
theorem affLift_zero_coord {K : Type*} [One K] (uw : Fin 2 ⊕ Fin 3 → K) :
    affLift uw 0 = 1 :=
  rfl

/-- Homogeneous coordinate of `affLift uw` at `liftIdx k`. -/
@[simp]
theorem affLift_liftIdx {K : Type*} [One K] (uw : Fin 2 ⊕ Fin 3 → K) (k : Fin 2 ⊕ Fin 3) :
    affLift uw (liftIdx k) = uw k := by
  rcases k with i | c
  · fin_cases i <;> rfl
  · fin_cases c <;> rfl

/-- `affLift` sends the origin $0 \in K^{2 \oplus 3}$ to $e_0 \in K^6$. -/
@[simp]
theorem affLift_zero {K : Type*} [Semiring K] :
    affLift (0 : Fin 2 ⊕ Fin 3 → K) = Pi.single 0 1 := by
  ext i; fin_cases i <;> simp [affLift]

/-- Every affine lift vector `affLift uw` is nonzero. -/
theorem affLift_ne_zero {K : Type*} [Semiring K] [Nontrivial K]
    (uw : Fin 2 ⊕ Fin 3 → K) : affLift uw ≠ 0 :=
  fun h ↦ by simpa [affLift] using congrFun h 0

/-- Affine chart $X_{\mathrm{aff}} = \{(u, w) \in K^{2 \oplus 3} : \mathrm{affLift}(u, w) \in
\widehat{X}\}$ at $Z_0 = 1$. -/
@[expose]
def affChart {K : Type*} [Field K] (X : Set (ℙ K (Fin 6 → K))) : Set (Fin 2 ⊕ Fin 3 → K) :=
  {uw | affLift uw ∈ Projectivization.affineCone X}

/-- The origin $0$ lies in `affChart X` whenever $X$ is normalized at $[e_0]$. -/
theorem zero_mem_affChart {K : Type*} [Field K] {X : Set (ℙ K (Fin 6 → K))}
    (hX : IsNormalizedSeveriAtOrigin K X) : (0 : Fin 2 ⊕ Fin 3 → K) ∈ affChart X := by
  change affLift 0 ∈ Projectivization.affineCone X
  rw [affLift_zero]; exact hX.2.1

/-- Dehomogenization algebra homomorphism $K[Z_0, \dots, Z_5] \to K[u_0, u_1, w_0, w_1, w_2]$ at
$Z_0 = 1$. -/
@[expose]
noncomputable def dehomAlgHom (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin 6) K →ₐ[K] MvPolynomial (Fin 2 ⊕ Fin 3) K :=
  aeval ![1, MvPolynomial.X (Sum.inl 0), MvPolynomial.X (Sum.inl 1),
    MvPolynomial.X (Sum.inr 0), MvPolynomial.X (Sum.inr 1), MvPolynomial.X (Sum.inr 2)]

/-- Evaluation identity for `dehomAlgHom`: $(\delta_0 F)(u, w) = F(\mathrm{affLift}(u, w))$. -/
@[simp]
theorem eval_dehomAlgHom {K : Type*} [CommSemiring K]
    (F : MvPolynomial (Fin 6) K) (uw : Fin 2 ⊕ Fin 3 → K) :
    eval uw (dehomAlgHom K F) = eval (affLift uw) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, eval_mul, eval_mul, hp]
    fin_cases i <;> simp [dehomAlgHom, affLift]

/-- Partial derivatives on $K[u, w]$ intertwine `dehomAlgHom K` with `pderiv (liftIdx k)`. -/
@[simp]
theorem pderiv_dehomAlgHom {K : Type*} [CommSemiring K] (k : Fin 2 ⊕ Fin 3)
    (F : MvPolynomial (Fin 6) K) :
    pderiv k (dehomAlgHom K F) = dehomAlgHom K (pderiv (liftIdx k) F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, pderiv_mul, hp, pderiv_mul, map_add, map_mul, map_mul]
    congr 2
    rcases k with i | c
    · fin_cases i <;> fin_cases j <;> simp [dehomAlgHom, pderiv_X]
    · fin_cases c <;> fin_cases j <;> simp [dehomAlgHom, pderiv_X]

/-- Vanishing ideal $I(X_{\mathrm{aff}}) \subseteq K[u_0, u_1, w_0, w_1, w_2]$ of the affine
chart $X_{\mathrm{aff}}$. -/
@[expose]
noncomputable def affIdeal (K : Type*) [Field K] (X : Set (ℙ K (Fin 6 → K))) :
    Ideal (MvPolynomial (Fin 2 ⊕ Fin 3) K) :=
  MvPolynomial.vanishingIdeal K (affChart X)

/-- Degree-$d$ homogenization at $Z_0$ of an affine polynomial $g \in K[u, w]$. -/
@[expose]
noncomputable def homogPoly {K : Type*} [CommSemiring K] (d : ℕ)
    (g : MvPolynomial (Fin 2 ⊕ Fin 3) K) : MvPolynomial (Fin 6) K :=
  ∑ m ∈ g.support, C (g.coeff m) *
    (MvPolynomial.X 0 ^ (d - ∑ k : Fin 2 ⊕ Fin 3, m k) *
      ∏ k : Fin 2 ⊕ Fin 3, MvPolynomial.X (liftIdx k) ^ m k)

/-- `dehomAlgHom K` is a left inverse to `homogPoly d` for every $d \in \mathbb{N}$. -/
@[simp]
theorem dehomAlgHom_homogPoly {K : Type*} [CommSemiring K] (d : ℕ)
    (g : MvPolynomial (Fin 2 ⊕ Fin 3) K) :
    dehomAlgHom K (homogPoly d g) = g := by
  classical
  have hX0 : dehomAlgHom K (MvPolynomial.X 0) = 1 := by simp [dehomAlgHom]
  have hXk : ∀ k : Fin 2 ⊕ Fin 3,
      dehomAlgHom K (MvPolynomial.X (liftIdx k)) = MvPolynomial.X k := by
    rintro (i | c)
    · fin_cases i <;> simp [dehomAlgHom]
    · fin_cases c <;> simp [dehomAlgHom]
  rw [homogPoly, map_sum]
  conv_rhs => rw [g.as_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, map_mul, map_pow, hX0, one_pow, one_mul, map_prod]
  have hprod : (∏ k : Fin 2 ⊕ Fin 3, dehomAlgHom K (MvPolynomial.X (liftIdx k) ^ m k)) =
      ∏ k : Fin 2 ⊕ Fin 3, MvPolynomial.X k ^ m k :=
    Finset.prod_congr rfl fun k _ ↦ by rw [map_pow, hXk k]
  rw [hprod, show dehomAlgHom K (C (g.coeff m)) = C (g.coeff m) by simp, MvPolynomial.monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]

/-- When `g.totalDegree ≤ d`, `homogPoly d g` is homogeneous of degree `d`. -/
theorem isHomogeneous_homogPoly {K : Type*} [CommSemiring K] {d : ℕ}
    {g : MvPolynomial (Fin 2 ⊕ Fin 3) K} (hg : g.totalDegree ≤ d) :
    (homogPoly d g).IsHomogeneous d := by
  classical
  change ∑ m ∈ g.support, _ ∈ homogeneousSubmodule (Fin 6) K d
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  have hm_le : (∑ k : Fin 2 ⊕ Fin 3, m k) ≤ d := by
    have h1 := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h1
    exact h1.trans hg
  have h0 : (MvPolynomial.X (R := K) (0 : Fin 6) ^
      (d - ∑ k : Fin 2 ⊕ Fin 3, m k)).IsHomogeneous (d - ∑ k : Fin 2 ⊕ Fin 3, m k) := by
    have hp := (isHomogeneous_X K (0 : Fin 6)).pow (d - ∑ k : Fin 2 ⊕ Fin 3, m k)
    rwa [one_mul] at hp
  have hprod : (∏ k : Fin 2 ⊕ Fin 3,
      MvPolynomial.X (R := K) (liftIdx k) ^ m k).IsHomogeneous (∑ k : Fin 2 ⊕ Fin 3, m k) := by
    have hstep : ∀ s : Finset (Fin 2 ⊕ Fin 3),
        (∏ k ∈ s, MvPolynomial.X (R := K) (liftIdx k) ^ m k).IsHomogeneous (∑ k ∈ s, m k) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using isHomogeneous_one (Fin 6) K
      | insert k t hkt ih =>
        rw [Finset.prod_insert hkt, Finset.sum_insert hkt]
        have hk := (isHomogeneous_X K (liftIdx k)).pow (m k)
        rw [one_mul] at hk
        exact hk.mul ih
    exact hstep Finset.univ
  have hmul : (MvPolynomial.X (R := K) (0 : Fin 6) ^ (d - ∑ k : Fin 2 ⊕ Fin 3, m k) *
      ∏ k : Fin 2 ⊕ Fin 3, MvPolynomial.X (R := K) (liftIdx k) ^ m k).IsHomogeneous
      ((d - ∑ k : Fin 2 ⊕ Fin 3, m k) + ∑ k : Fin 2 ⊕ Fin 3, m k) := h0.mul hprod
  rw [Nat.sub_add_cancel hm_le] at hmul
  exact hmul.C_mul _

/-- Dehomogenizing an element of $I(\widehat{X})$ lands in $I(X_{\mathrm{aff}})$. -/
theorem dehomAlgHom_mem_affIdeal {K : Type*} [Field K] {X : Set (ℙ K (Fin 6 → K))}
    {F : MvPolynomial (Fin 6) K}
    (hF : F ∈ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X)) :
    dehomAlgHom K F ∈ affIdeal K X :=
  MvPolynomial.mem_vanishingIdeal_iff.mpr fun uw huw ↦ by
    rw [aeval_eq_eval, eval_dehomAlgHom]
    simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hF (affLift uw) huw

/-- For a homogeneous polynomial $F$, $\delta_0(F) \in I(X_{\mathrm{aff}})$ if and only if
$F \in I(\widehat{X})$. -/
theorem dehomAlgHom_mem_affIdeal_iff {K : Type*} [Field K] {X : Set (ℙ K (Fin 6 → K))}
    (hX : IsNormalizedSeveriAtOrigin K X) {d : ℕ} {F : MvPolynomial (Fin 6) K}
    (hF_hom : F.IsHomogeneous d) :
    dehomAlgHom K F ∈ affIdeal K X ↔
      F ∈ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X) := by
  refine ⟨fun hd ↦ ?_, dehomAlgHom_mem_affIdeal⟩
  let I := MvPolynomial.vanishingIdeal K (Projectivization.affineCone X)
  have hX0_notI : (MvPolynomial.X 0 : MvPolynomial (Fin 6) K) ∉ I := fun hm ↦ by
    have h1 := MvPolynomial.mem_vanishingIdeal_iff.mp hm (Pi.single 0 1) hX.2.1
    simp at h1
  have hmul : MvPolynomial.X 0 * F ∈ I :=
    MvPolynomial.mem_vanishingIdeal_iff.mpr fun v hv ↦ by
      rw [aeval_eq_eval, eval_mul, eval_X]
      by_cases hv0 : v 0 = 0
      · simp [hv0]
      · let uw : Fin 2 ⊕ Fin 3 → K :=
          Sum.elim ![v 1 / v 0, v 2 / v 0] ![v 3 / v 0, v 4 / v 0, v 5 / v 0]
        have huw_smul : (v 0)⁻¹ • v = affLift uw := by
          ext i; fin_cases i <;> simp [affLift, uw, div_eq_inv_mul, inv_mul_cancel₀ hv0]
        have huw_mem : uw ∈ affChart X := by
          change affLift uw ∈ Projectivization.affineCone X
          rw [← huw_smul]
          exact Projectivization.smul_mem_affineCone (v 0)⁻¹ hv
        have hv_eq : v = v 0 • affLift uw := by
          ext i; fin_cases i <;> simp [affLift, uw, mul_div_cancel₀ _ hv0]
        have hev0 : eval (affLift uw) F = 0 := by
          rw [← eval_dehomAlgHom]
          simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hd uw huw_mem
        rw [hv_eq, hF_hom.eval_smul, hev0, mul_zero, mul_zero]
  exact (hX.1.2.2.1.mem_or_mem hmul).resolve_left hX0_notI

/-- Primeness of the affine vanishing ideal $I(X_{\mathrm{aff}})$ at a normalized Severi point. -/
theorem isPrime_affIdeal {K : Type*} [Field K] {X : Set (ℙ K (Fin 6 → K))}
    (hX : IsNormalizedSeveriAtOrigin K X) : (affIdeal K X).IsPrime := by
  refine ⟨fun htop ↦ ?_, fun {g₁ g₂} hprod ↦ ?_⟩
  · have h1 := MvPolynomial.mem_vanishingIdeal_iff.mp (htop.symm ▸ Submodule.mem_top :
      (1 : MvPolynomial (Fin 2 ⊕ Fin 3) K) ∈ affIdeal K X) 0 (zero_mem_affChart hX)
    simp at h1
  · let H₁ := homogPoly g₁.totalDegree g₁
    let H₂ := homogPoly g₂.totalDegree g₂
    have hH₁ : H₁.IsHomogeneous g₁.totalDegree := isHomogeneous_homogPoly le_rfl
    have hH₂ : H₂.IsHomogeneous g₂.totalDegree := isHomogeneous_homogPoly le_rfl
    have hdehom : dehomAlgHom K (H₁ * H₂) ∈ affIdeal K X := by
      rwa [map_mul, dehomAlgHom_homogPoly, dehomAlgHom_homogPoly]
    have hmemI := (dehomAlgHom_mem_affIdeal_iff hX (hH₁.mul hH₂)).mp hdehom
    rcases hX.1.2.2.1.mem_or_mem hmemI with h1 | h2
    · exact Or.inl (by simpa [H₁] using dehomAlgHom_mem_affIdeal h1)
    · exact Or.inr (by simpa [H₂] using dehomAlgHom_mem_affIdeal h2)

end AffineChart

section MinDegCalculus

/-- A multivariate polynomial $g$ has minimal total degree at least $m$ if every monomial in its
support has total degree at least $m$. -/
@[expose]
def HasMinDeg {σ K : Type*} [CommSemiring K] (m : ℕ) (g : MvPolynomial σ K) : Prop :=
  ∀ s ∈ g.support, m ≤ s.sum fun _ e ↦ e

/-- Characterization of `HasMinDeg m g` via vanishing of homogeneous components below $m$. -/
theorem hasMinDeg_iff_homogeneousComponent {σ K : Type*} [CommSemiring K] (m : ℕ)
    (g : MvPolynomial σ K) :
    HasMinDeg m g ↔ ∀ d < m, MvPolynomial.homogeneousComponent d g = 0 := by
  constructor
  · intro hg d hd
    ext s
    have hz0 : (0 : MvPolynomial σ K).coeff s = 0 := by simp
    rw [MvPolynomial.coeff_homogeneousComponent, hz0]
    split_ifs with hdeg
    · by_contra hc0
      have hle := hg s (mem_support_iff.mpr hc0)
      change (s.sum fun _ e ↦ e) = d at hdeg
      omega
    · rfl
  · intro hcomp s hs
    by_contra hlt
    have hd : (s.sum fun _ e ↦ e) < m := by omega
    have h0 := congrArg (fun p ↦ p.coeff s) (hcomp (s.sum fun _ e ↦ e) hd)
    have hz0 : (0 : MvPolynomial σ K).coeff s = 0 := by simp
    rw [MvPolynomial.coeff_homogeneousComponent, hz0] at h0
    have hdeg : Finsupp.degree s = (s.sum fun _ e ↦ e) := rfl
    simp only [hdeg, ↓reduceIte] at h0
    exact (mem_support_iff.mp hs) h0

/-- Every polynomial has minimal degree at least $0$. -/
theorem hasMinDeg_zero_left {σ K : Type*} [CommSemiring K] (g : MvPolynomial σ K) :
    HasMinDeg 0 g :=
  fun _ _ ↦ Nat.zero_le _

/-- The zero polynomial has minimal degree at least $m$ for every $m$. -/
theorem hasMinDeg_zero_right {σ K : Type*} [CommSemiring K] (m : ℕ) :
    HasMinDeg m (0 : MvPolynomial σ K) := by
  simp [HasMinDeg]

/-- Monotonicity of `HasMinDeg` in the degree bound. -/
theorem hasMinDeg_mono {σ K : Type*} [CommSemiring K] {m₁ m₂ : ℕ} {g : MvPolynomial σ K}
    (hle : m₁ ≤ m₂) (h : HasMinDeg m₂ g) : HasMinDeg m₁ g :=
  fun s hs ↦ hle.trans (h s hs)

/-- `HasMinDeg m` is closed under addition. -/
theorem hasMinDeg_add {σ K : Type*} [CommSemiring K] {m : ℕ} {g₁ g₂ : MvPolynomial σ K}
    (h₁ : HasMinDeg m g₁) (h₂ : HasMinDeg m g₂) : HasMinDeg m (g₁ + g₂) := by
  classical
  intro s hs
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hs₁ | hs₂
  · exact h₁ s hs₁
  · exact h₂ s hs₂

/-- `HasMinDeg m` is closed under negation. -/
theorem hasMinDeg_neg {σ K : Type*} [CommRing K] {m : ℕ} {g : MvPolynomial σ K}
    (h : HasMinDeg m g) : HasMinDeg m (-g) := by
  intro s hs
  rw [mem_support_iff, coeff_neg, neg_ne_zero, ← mem_support_iff] at hs
  exact h s hs

/-- `HasMinDeg m` is closed under subtraction. -/
theorem hasMinDeg_sub {σ K : Type*} [CommRing K] {m : ℕ} {g₁ g₂ : MvPolynomial σ K}
    (h₁ : HasMinDeg m g₁) (h₂ : HasMinDeg m g₂) : HasMinDeg m (g₁ - g₂) := by
  rw [sub_eq_add_neg]; exact hasMinDeg_add h₁ (hasMinDeg_neg h₂)

/-- `HasMinDeg m` is closed under finite sums. -/
theorem hasMinDeg_sum {ι σ K : Type*} [CommSemiring K] {m : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial σ K) (hf : ∀ i ∈ s, HasMinDeg m (f i)) :
    HasMinDeg m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasMinDeg_zero_right m
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact hasMinDeg_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `HasMinDeg m` is closed under scalar multiplication by `C c`. -/
theorem hasMinDeg_C_mul {σ K : Type*} [CommSemiring K] {m : ℕ} (c : K) {g : MvPolynomial σ K}
    (h : HasMinDeg m g) : HasMinDeg m (C c * g) := by
  intro s hs
  rw [mem_support_iff, coeff_C_mul] at hs
  exact h s (mem_support_iff.mpr (right_ne_zero_of_mul hs))

/-- Multiplicativity of minimal degree bounds: `HasMinDeg m₁ g₁` and `HasMinDeg m₂ g₂` imply
`HasMinDeg (m₁ + m₂) (g₁ * g₂)`. -/
theorem hasMinDeg_mul {σ K : Type*} [CommSemiring K] {m₁ m₂ : ℕ} {g₁ g₂ : MvPolynomial σ K}
    (h₁ : HasMinDeg m₁ g₁) (h₂ : HasMinDeg m₂ g₂) : HasMinDeg (m₁ + m₂) (g₁ * g₂) := by
  classical
  intro s hs
  rw [mem_support_iff, MvPolynomial.coeff_mul] at hs
  obtain ⟨x, hx_anti, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  rw [Finset.mem_antidiagonal] at hx_anti
  have hx₁ : m₁ ≤ x.1.sum fun _ e ↦ e := h₁ x.1 (mem_support_iff.mpr (left_ne_zero_of_mul hx_ne))
  have hx₂ : m₂ ≤ x.2.sum fun _ e ↦ e := h₂ x.2 (mem_support_iff.mpr (right_ne_zero_of_mul hx_ne))
  rw [← hx_anti, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  omega

/-- Minimal degree bound for powers: `HasMinDeg m g` implies `HasMinDeg (k * m) (g ^ k)`. -/
theorem hasMinDeg_pow {σ K : Type*} [CommSemiring K] {m : ℕ} {g : MvPolynomial σ K}
    (h : HasMinDeg m g) (k : ℕ) : HasMinDeg (k * m) (g ^ k) := by
  induction k with
  | zero => simpa using hasMinDeg_zero_left 1
  | succ k ih =>
    rw [pow_succ, Nat.add_mul, one_mul]
    exact hasMinDeg_mul ih h

/-- Partial differentiation lowers the minimal degree bound by at most $1$. -/
theorem hasMinDeg_pderiv {σ K : Type*} [CommSemiring K] {m : ℕ} (i : σ)
    {g : MvPolynomial σ K} (h : HasMinDeg m g) : HasMinDeg (m - 1) (pderiv i g) := by
  classical
  intro s hs
  rw [mem_support_iff, MvPolynomial.coeff_pderiv] at hs
  have hs' : s + Finsupp.single i 1 ∈ g.support := by
    rw [mem_support_iff]; intro h0; simp [h0] at hs
  have hle := h _ hs'
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl] at hle
  omega

/-- `HasMinDeg 1 g` is equivalent to `eval 0 g = 0`. -/
theorem hasMinDeg_one_iff_eval_zero {σ K : Type*} [CommSemiring K] (g : MvPolynomial σ K) :
    HasMinDeg 1 g ↔ eval 0 g = 0 := by
  rw [MvPolynomial.eval_zero]
  constructor
  · intro h
    by_contra hc0
    have hle := h 0 (mem_support_iff.mpr hc0)
    simp at hle
  · intro hc0 s hs
    have hs0 : s ≠ 0 := by rintro rfl; exact (mem_support_iff.mp hs) hc0
    by_contra hlt
    have hsum0 : (s.sum fun _ e ↦ e) = 0 := by omega
    rw [Finsupp.sum, Finset.sum_eq_zero_iff] at hsum0
    apply hs0; ext i
    by_cases hi : i ∈ s.support
    · exact hsum0 i hi
    · exact Finsupp.notMem_support_iff.mp hi

/-- Euler/partial-derivative criterion for `HasMinDeg (m + 1) g` in characteristic zero. -/
theorem hasMinDeg_succ_of_pderiv {σ K : Type*} [Field K] [CharZero K]
    {m : ℕ} {g : MvPolynomial σ K} (h0 : eval 0 g = 0)
    (hp : ∀ i : σ, HasMinDeg m (pderiv i g)) : HasMinDeg (m + 1) g := by
  classical
  intro s hs
  have hs_ne0 : s ≠ 0 := by
    rintro rfl
    rw [MvPolynomial.eval_zero] at h0
    exact (mem_support_iff.mp hs) h0
  have hex : ∃ i : σ, s i ≠ 0 := by
    by_contra hall; push Not at hall; exact hs_ne0 (Finsupp.ext hall)
  obtain ⟨i, hi_ne⟩ := hex
  have h1le : 1 ≤ s i := Nat.one_le_iff_ne_zero.mpr hi_ne
  let t : σ →₀ ℕ := s - Finsupp.single i 1
  have ht_add : t + Finsupp.single i 1 = s := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [t, Nat.sub_add_cancel h1le]
    · simp [t, Finsupp.single_eq_of_ne hji]
  have ht_supp : t ∈ (pderiv i g).support := by
    rw [mem_support_iff, MvPolynomial.coeff_pderiv, ht_add]
    have hcast : ((t i : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (t i)
    have hgs : g.coeff s ≠ 0 := mem_support_iff.mp hs
    simp [hcast, hgs]
  have hle := hp i t ht_supp
  rw [← ht_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl]
  omega

/-- Cancellation of a factor with nonzero constant term in `HasMinDeg m (u * g)`. -/
theorem hasMinDeg_of_eval_zero_ne_zero_mul {σ K : Type*} [Field K] {u g : MvPolynomial σ K}
    {m : ℕ} (hu : eval 0 u ≠ 0) (hmul : HasMinDeg m (u * g)) : HasMinDeg m g := by
  classical
  induction m with
  | zero => exact hasMinDeg_zero_left g
  | succ m ih =>
    have hg_m : HasMinDeg m g := ih (hasMinDeg_mono (Nat.le_succ m) hmul)
    intro s hs
    have hge_m : m ≤ s.sum fun _ e ↦ e := hg_m s hs
    by_contra hlt
    have heq_m : (s.sum fun _ e ↦ e) = m := by omega
    have hcoeff_ug : (u * g).coeff s = u.coeff 0 * g.coeff s := by
      rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (0, s)]
      · intro x hx_anti hx_ne
        rw [Finset.mem_antidiagonal] at hx_anti
        have hx1_ne0 : x.1 ≠ 0 := fun h0 ↦ hx_ne (Prod.ext h0 (by simpa [h0] using hx_anti))
        obtain ⟨i, hi_supp⟩ := Finsupp.support_nonempty_iff.mpr hx1_ne0
        have hx1_pos : 1 ≤ x.1.sum fun _ e ↦ e := by
          have hi1 : 1 ≤ x.1 i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi_supp)
          exact hi1.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi_supp)
        have hsum_eq : (x.1.sum fun _ e ↦ e) + (x.2.sum fun _ e ↦ e) = m := by
          rw [← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hx_anti, heq_m]
        have hx2_zero : g.coeff x.2 = 0 := by
          by_contra hx2_ne
          have := hg_m x.2 (mem_support_iff.mpr hx2_ne)
          omega
        simp [hx2_zero]
      · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr (zero_add s))).elim
    have hug_ne : (u * g).coeff s ≠ 0 := by
      rw [hcoeff_ug]
      have hu0 : u.coeff 0 ≠ 0 := by rwa [MvPolynomial.eval_zero] at hu
      exact mul_ne_zero hu0 (mem_support_iff.mp hs)
    have hge_succ := hmul s (mem_support_iff.mpr hug_ne)
    omega

/-- Substituting polynomials of minimal degree $\ge 1$ preserves `HasMinDeg m`. -/
theorem hasMinDeg_aeval {σ τ K : Type*} [CommSemiring K] [Finite σ] {m : ℕ}
    {φ : σ → MvPolynomial τ K} (hφ : ∀ i : σ, HasMinDeg 1 (φ i))
    {H : MvPolynomial σ K} (hH : HasMinDeg m H) : HasMinDeg m (aeval φ H) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  rw [H.as_sum, map_sum]
  refine hasMinDeg_sum H.support _ fun s hs ↦ ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  have hprod : HasMinDeg (∑ i : σ, s i) (∏ i : σ, φ i ^ s i) := by
    have hstep : ∀ u : Finset σ, HasMinDeg (∑ i ∈ u, s i) (∏ i ∈ u, φ i ^ s i) := by
      intro u
      induction u using Finset.induction_on with
      | empty => simpa using hasMinDeg_zero_left 1
      | insert i t hit ih =>
        rw [Finset.prod_insert hit, Finset.sum_insert hit]
        have hi := hasMinDeg_pow (hφ i) (s i)
        rw [mul_one] at hi
        exact hasMinDeg_mul hi ih
    exact hstep Finset.univ
  have hle : m ≤ ∑ i : σ, s i := by
    have := hH s hs
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at this
  exact hasMinDeg_C_mul _ (hasMinDeg_mono hle hprod)

/-- Difference bound under substitution: if $\psi_k - \varphi_k$ has minimal degree $\ge m$, then
$H(\psi) - H(\varphi)$ has minimal degree $\ge m$. -/
theorem hasMinDeg_aeval_sub {σ τ K : Type*} [CommRing K] {m : ℕ}
    {φ ψ : σ → MvPolynomial τ K} (hsub : ∀ k : σ, HasMinDeg m (ψ k - φ k))
    (H : MvPolynomial σ K) : HasMinDeg m (aeval ψ H - aeval φ H) := by
  induction H using MvPolynomial.induction_on with
  | C c => simpa using hasMinDeg_zero_right m
  | add p q hp hq =>
    have heq : aeval ψ (p + q) - aeval φ (p + q) =
        (aeval ψ p - aeval φ p) + (aeval ψ q - aeval φ q) := by simp; abel
    rw [heq]; exact hasMinDeg_add hp hq
  | mul_X p k hp =>
    have heq : aeval ψ (p * MvPolynomial.X k) - aeval φ (p * MvPolynomial.X k) =
        (aeval ψ p - aeval φ p) * ψ k + aeval φ p * (ψ k - φ k) := by simp; ring
    rw [heq]
    have h1 : HasMinDeg m ((aeval ψ p - aeval φ p) * ψ k) := by
      simpa using hasMinDeg_mul hp (hasMinDeg_zero_left (ψ k))
    have h2 : HasMinDeg m (aeval φ p * (ψ k - φ k)) := by
      simpa using hasMinDeg_mul (hasMinDeg_zero_left (aeval φ p)) (hsub k)
    exact hasMinDeg_add h1 h2

/-- First-order Taylor remainder bound in the normal variables `Sum.inr c`: if $w_2 - w_1$ has
minimal degree $\ge m$, then $H(u, w_2) - H(u, w_1) - \sum_c (\partial_{w_c} H)(u, w_1)(w_{2, c} -
w_{1, c})$ has minimal degree $\ge 2m$. -/
theorem hasMinDeg_taylor_inr {K : Type*} [CommRing K] {m : ℕ}
    {w₁ w₂ : Fin 3 → MvPolynomial (Fin 2) K}
    (hd : ∀ c : Fin 3, HasMinDeg m (w₂ c - w₁ c))
    (H : MvPolynomial (Fin 2 ⊕ Fin 3) K) :
    HasMinDeg (2 * m)
      (aeval (Sum.elim MvPolynomial.X w₂) H - aeval (Sum.elim MvPolynomial.X w₁) H -
        ∑ c : Fin 3, aeval (Sum.elim MvPolynomial.X w₁) (pderiv (Sum.inr c) H) *
          (w₂ c - w₁ c)) := by
  have hd_all : ∀ k : Fin 2 ⊕ Fin 3,
      HasMinDeg m (Sum.elim MvPolynomial.X w₂ k - Sum.elim MvPolynomial.X w₁ k) := by
    rintro (i | c)
    · simpa using hasMinDeg_zero_right m
    · exact hd c
  induction H using MvPolynomial.induction_on with
  | C a => simpa using hasMinDeg_zero_right (2 * m)
  | add p q hp hq =>
    have heq :
        aeval (Sum.elim MvPolynomial.X w₂) (p + q) -
          aeval (Sum.elim MvPolynomial.X w₁) (p + q) -
          ∑ c : Fin 3, aeval (Sum.elim MvPolynomial.X w₁) (pderiv (Sum.inr c) (p + q)) *
            (w₂ c - w₁ c) =
        (aeval (Sum.elim MvPolynomial.X w₂) p - aeval (Sum.elim MvPolynomial.X w₁) p -
          ∑ c : Fin 3, aeval (Sum.elim MvPolynomial.X w₁) (pderiv (Sum.inr c) p) *
            (w₂ c - w₁ c)) +
        (aeval (Sum.elim MvPolynomial.X w₂) q - aeval (Sum.elim MvPolynomial.X w₁) q -
          ∑ c : Fin 3, aeval (Sum.elim MvPolynomial.X w₁) (pderiv (Sum.inr c) q) *
            (w₂ c - w₁ c)) := by
      simp [add_mul, Finset.sum_add_distrib]; abel
    rw [heq]; exact hasMinDeg_add hp hq
  | mul_X p k hp =>
    rcases k with i | c₀
    · have hp_inl : ∀ c : Fin 3,
          pderiv (Sum.inr c) (p * MvPolynomial.X (Sum.inl i)) =
            pderiv (Sum.inr c) p * MvPolynomial.X (Sum.inl i) := fun c ↦ by
        simp [pderiv_X]; ring
      have heq :
          aeval (Sum.elim MvPolynomial.X w₂) (p * MvPolynomial.X (Sum.inl i)) -
            aeval (Sum.elim MvPolynomial.X w₁) (p * MvPolynomial.X (Sum.inl i)) -
            ∑ c : Fin 3, aeval (Sum.elim MvPolynomial.X w₁)
              (pderiv (Sum.inr c) (p * MvPolynomial.X (Sum.inl i))) * (w₂ c - w₁ c) =
          (aeval (Sum.elim MvPolynomial.X w₂) p - aeval (Sum.elim MvPolynomial.X w₁) p -
            ∑ c : Fin 3, aeval (Sum.elim MvPolynomial.X w₁) (pderiv (Sum.inr c) p) *
              (w₂ c - w₁ c)) * MvPolynomial.X i := by
        simp_rw [hp_inl, map_mul, aeval_X, Sum.elim_inl]
        simp only [Fin.sum_univ_three]; ring
      rw [heq]
      simpa using hasMinDeg_mul hp (hasMinDeg_zero_left (MvPolynomial.X i))
    · have hp_inr : ∀ c : Fin 3,
          aeval (Sum.elim MvPolynomial.X w₁)
            (pderiv (Sum.inr c) (p * MvPolynomial.X (Sum.inr c₀))) * (w₂ c - w₁ c) =
          aeval (Sum.elim MvPolynomial.X w₁) (pderiv (Sum.inr c) p) * w₁ c₀ * (w₂ c - w₁ c) +
            if c = c₀ then aeval (Sum.elim MvPolynomial.X w₁) p * (w₂ c₀ - w₁ c₀) else 0 :=
        fun c ↦ by
          rw [pderiv_mul, pderiv_X, Pi.single_apply]
          by_cases hcc : c = c₀
          · subst hcc
            simp only [↓reduceIte, map_add, map_mul, aeval_X, Sum.elim_inr, map_one]
            ring
          · have hne : (Sum.inr c₀ : Fin 2 ⊕ Fin 3) ≠ Sum.inr c := fun h ↦ hcc (Sum.inr.inj h).symm
            simp only [hne, hcc, ↓reduceIte, map_add, map_mul, aeval_X, Sum.elim_inr, map_zero]
            ring
      have heq :
          aeval (Sum.elim MvPolynomial.X w₂) (p * MvPolynomial.X (Sum.inr c₀)) -
            aeval (Sum.elim MvPolynomial.X w₁) (p * MvPolynomial.X (Sum.inr c₀)) -
            ∑ c : Fin 3, aeval (Sum.elim MvPolynomial.X w₁)
              (pderiv (Sum.inr c) (p * MvPolynomial.X (Sum.inr c₀))) * (w₂ c - w₁ c) =
          (aeval (Sum.elim MvPolynomial.X w₂) p - aeval (Sum.elim MvPolynomial.X w₁) p -
            ∑ c : Fin 3, aeval (Sum.elim MvPolynomial.X w₁) (pderiv (Sum.inr c) p) *
              (w₂ c - w₁ c)) * w₁ c₀ +
          (aeval (Sum.elim MvPolynomial.X w₂) p - aeval (Sum.elim MvPolynomial.X w₁) p) *
            (w₂ c₀ - w₁ c₀) := by
        simp_rw [hp_inr]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ c₀]
        simp only [Finset.mem_univ, ↓reduceIte, map_mul, aeval_X, Sum.elim_inr,
          Fin.sum_univ_three]
        ring
      rw [heq]
      have h1 : HasMinDeg (2 * m) ((aeval (Sum.elim MvPolynomial.X w₂) p -
          aeval (Sum.elim MvPolynomial.X w₁) p -
          ∑ c : Fin 3, aeval (Sum.elim MvPolynomial.X w₁) (pderiv (Sum.inr c) p) *
            (w₂ c - w₁ c)) * w₁ c₀) := by
        simpa using hasMinDeg_mul hp (hasMinDeg_zero_left (w₁ c₀))
      have h2 : HasMinDeg (2 * m)
          ((aeval (Sum.elim MvPolynomial.X w₂) p - aeval (Sum.elim MvPolynomial.X w₁) p) *
            (w₂ c₀ - w₁ c₀)) := by
        rw [Nat.two_mul]
        exact hasMinDeg_mul (hasMinDeg_aeval_sub hd_all p) (hd c₀)
      exact hasMinDeg_add h1 h2

end MinDegCalculus

end PaperLib.AlgebraicGeometry.ProjectiveSpace
