module

public import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization
public import PaperLib.Dynamics.Complex.ClassK
public import PaperLib.Dynamics.Complex.FatouJulia

/-!
# Möbius Conjugacies, Scaled Monomial Dynamics, and Apollonius Julia Pullbacks

Foundational complex-dynamical and Möbius-geometric tools on the Riemann sphere `OnePoint ℂ` and the
complex plane `ℂ` for rational root-finding operators conjugate to scaled quadratic monomials,
proved under standard Lean axioms:

1. **Two-point Möbius and affine normalizations on `OnePoint ℂ`**
   (`PaperLib.Complex.twoPointMobius`, `PaperLib.Complex.twoPointAffine`): built directly on the
   canonical `Complex.mobiusHomeomorph` from
   `PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization`, giving the two-point Möbius
   map $M_{a,b}(z) = (z - a)/(z - b)$ sending $(a, b, \infty) \mapsto (0, \infty, 1)$, the
   two-point affine normalization $A_{a,b}(z) = 1 + 2(z - a)/(a - b)$ sending $(a, b, \infty)
   \mapsto (1, -1, \infty)$, and the factorization $M_{1,-1} \circ A_{a,b} = M_{a,b}$.
2. **Topological conjugacy invariance on `OnePoint ℂ`**: homeomorphism equivariance of
   `Dynamics.IsNormalIterateOn ∅`, `Dynamics.sphereFatouSet ∅`, `Dynamics.sphereJuliaSet ∅`, fixed
   points, periodic points, and orbit limits.
3. **Spherical and planar dynamics of $z \mapsto z^2$ and $R_c(z) = c z^2$ ($c \ne 0$)**: complete
   spherical Fatou/Julia partition of `Dynamics.sqSphere` via inversion conjugacy, extension
   `PaperLib.Dynamics.scaledSqSphere c`, closed-form iterates, invariant circle $\{z \mid
   \lVert z \rVert = \lVert c \rVert^{-1}\}$, basins of attraction of $0$ and $\infty$, and both
   spherical and planar Julia/Fatou characterizations
   (`PaperLib.Dynamics.sphereJuliaSet_scaledSqSphere`, `PaperLib.Dynamics.juliaSet_mul_sq`).
4. **Bisector and Apollonius circle pullbacks under $M_{a,b}$**: preimages of concentric circles,
   open disks, and exterior disks on `OnePoint ℂ` and `ℂ` for $r = 1$ (perpendicular bisector and
   half-planes, specializing at $(1, -1)$ to the imaginary axis and right/left half-planes) and for
   $1 < r$ (Apollonius circle centered at $(r^2 b - a)/(r^2 - 1)$ of radius
   $r \lVert a - b \rVert / (r^2 - 1)$), together with concrete positive and negative witnesses.

## Main definitions

* `PaperLib.Complex.twoPointMobius`: the two-point Möbius homeomorphism
  $M_{a,b}(z) = (z - a)/(z - b)$ on `OnePoint ℂ`.
* `PaperLib.Complex.twoPointAffine`: the two-point affine normalization
  $A_{a,b}(z) = 1 + 2(z - a)/(a - b)$ on `OnePoint ℂ`.
* `PaperLib.Dynamics.scaledSqSphere`: the scaled quadratic monomial $R_c(z) = c z^2$ extended to
  `OnePoint ℂ`.

## Main results

* `PaperLib.Complex.twoPointMobius_coe_of_ne`,
  `PaperLib.Complex.twoPointMobius_symm_coe_of_ne_one`,
  `PaperLib.Complex.twoPointAffine_self_left`, `PaperLib.Complex.twoPointAffine_self_right`,
  `PaperLib.Complex.twoPointAffine_trans_twoPointMobius`
* `PaperLib.Dynamics.homeomorph_iterate_conj`, `PaperLib.Dynamics.isFixedPt_conj_homeomorph`,
  `PaperLib.Dynamics.isPeriodicPt_conj_homeomorph`,
  `PaperLib.Dynamics.tendsto_iterate_conj_homeomorph`,
  `PaperLib.Dynamics.isNormalIterateOn_empty_preimage_homeomorph`,
  `PaperLib.Dynamics.sphereFatouSet_empty_conj_homeomorph`,
  `PaperLib.Dynamics.image_sphereFatouSet_empty_conj_homeomorph`,
  `PaperLib.Dynamics.sphereJuliaSet_empty_conj_homeomorph`,
  `PaperLib.Dynamics.image_sphereJuliaSet_empty_conj_homeomorph`
* `PaperLib.Dynamics.compl_closedBall_unit_subset_sphereFatouSet_sqSphere`,
  `PaperLib.Dynamics.sphereFatouSet_sqSphere`, `PaperLib.Dynamics.sphereJuliaSet_sqSphere`,
  `PaperLib.Dynamics.scaledSqSphere_one`, `PaperLib.Dynamics.scaledSqSphere_conj_sqSphere`,
  `PaperLib.Dynamics.mul_sq_iterate`, `PaperLib.Dynamics.scaledSqSphere_iterate_coe`,
  `PaperLib.Dynamics.preimage_mul_sq_sphere`, `PaperLib.Dynamics.image_mul_sq_sphere`,
  `PaperLib.Dynamics.tendsto_mul_sq_iterate_zero`,
  `PaperLib.Dynamics.tendsto_scaledSqSphere_iterate_zero`,
  `PaperLib.Dynamics.tendsto_norm_mul_sq_iterate_atTop`,
  `PaperLib.Dynamics.tendsto_scaledSqSphere_iterate_infty`,
  `PaperLib.Dynamics.sphereFatouSet_scaledSqSphere`,
  `PaperLib.Dynamics.sphereJuliaSet_scaledSqSphere`,
  `PaperLib.Dynamics.preimage_coe_sphereJuliaSet_scaledSqSphere`,
  `PaperLib.Dynamics.fatouSet_mul_sq`, `PaperLib.Dynamics.juliaSet_mul_sq`
* `PaperLib.Complex.preimage_twoPointMobius_unitSphere`,
  `PaperLib.Complex.preimage_coe_twoPointMobius_unitSphere`,
  `PaperLib.Complex.twoPointMobius_coe_mem_unitBall_iff`,
  `PaperLib.Complex.twoPointMobius_coe_mem_compl_unitClosedBall_iff`,
  `PaperLib.Complex.setOf_norm_sub_one_eq_norm_sub_neg_one`,
  `PaperLib.Complex.setOf_norm_sub_one_lt_norm_sub_neg_one`,
  `PaperLib.Complex.setOf_norm_sub_neg_one_lt_norm_sub_one`,
  `PaperLib.Complex.norm_sub_sq_sub_mul_norm_sub_sq_apollonius`,
  `PaperLib.Complex.preimage_twoPointMobius_sphere_of_one_lt`,
  `PaperLib.Complex.preimage_coe_twoPointMobius_sphere_of_one_lt`,
  `PaperLib.Complex.twoPointMobius_coe_mem_compl_closedBall_iff_of_one_lt`,
  `PaperLib.Complex.twoPointMobius_coe_mem_ball_iff_of_one_lt`,
  `PaperLib.Complex.twoPointMobius_infty_mem_ball_of_one_lt`

## References

* Alan F. Beardon, *Iteration of Rational Functions*, Graduate Texts in Mathematics, vol. 132,
  Springer-Verlag, New York, 1991. DOI: `10.1007/978-1-4612-4422-6`, ISBN: `978-0-387-97589-4`.
* John Milnor, *Dynamics in One Complex Variable*, 2nd ed., Vieweg, Braunschweig, 2000.
  DOI: `10.1007/978-3-663-08092-3`, ISBN: `978-3-528-13130-2`.
* Arthur Cayley, *Desiderata and Suggestions: No. 3. The Newton-Fourier Imaginary Problem*,
  American Journal of Mathematics 2 (1879), no. 1, 97. DOI: `10.2307/2369201`.
-/

public section

/-! ### Two-Point Möbius and Affine Normalizations on `OnePoint ℂ` -/

namespace PaperLib.Complex

open _root_.Complex Filter Function Metric OnePoint Set Topology
open scoped OnePoint

section TwoPointMobius

/-! #### Two-Point Möbius Normalization $M_{a,b}(z) = \frac{z - a}{z - b}$ -/

/-- The two-point Möbius homeomorphism $M_{a,b}(z) = \frac{z - a}{z - b}$ ($a \ne b$) on
`OnePoint ℂ`, mapping $a \mapsto 0$, $b \mapsto \infty$, and $\infty \mapsto 1$. -/
noncomputable def twoPointMobius {a b : ℂ} (hab : a ≠ b) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  _root_.Complex.mobiusHomeomorph (a := 1) (b := -a) (c := 1) (d := -b)
    (by simpa [sub_eq_add_neg, add_comm] using sub_ne_zero.mpr hab)

/-- Definitional unfolding of `PaperLib.Complex.twoPointMobius`. -/
theorem twoPointMobius_def {a b : ℂ} (hab : a ≠ b) :
    twoPointMobius hab =
      _root_.Complex.mobiusHomeomorph (a := 1) (b := -a) (c := 1) (d := -b)
        (by simpa [sub_eq_add_neg, add_comm] using sub_ne_zero.mpr hab) := by rfl

/-- `PaperLib.Complex.twoPointMobius hab` sends $a$ to $0$. -/
@[simp, grind =]
theorem twoPointMobius_self_left {a b : ℂ} (hab : a ≠ b) :
    twoPointMobius hab (a : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  rw [twoPointMobius_def, mobiusHomeomorph_apply, mobiusMap_coe]
  simp [← sub_eq_add_neg, sub_ne_zero.mpr hab]

/-- `PaperLib.Complex.twoPointMobius hab` sends $b$ to $\infty$. -/
@[simp, grind =]
theorem twoPointMobius_self_right {a b : ℂ} (hab : a ≠ b) :
    twoPointMobius hab (b : OnePoint ℂ) = ∞ := by
  rw [twoPointMobius_def, mobiusHomeomorph_apply, mobiusMap_coe]
  simp

/-- `PaperLib.Complex.twoPointMobius hab` sends $\infty$ to $1$. -/
@[simp, grind =]
theorem twoPointMobius_infty {a b : ℂ} (hab : a ≠ b) :
    twoPointMobius hab ∞ = ((1 : ℂ) : OnePoint ℂ) := by
  rw [twoPointMobius_def, mobiusHomeomorph_apply, mobiusMap_infty]
  simp

/-- For $z \ne b$, `PaperLib.Complex.twoPointMobius hab` evaluates at $z$ to $(z - a) / (z - b)$. -/
theorem twoPointMobius_coe_of_ne {a b z : ℂ} (hab : a ≠ b) (hzb : z ≠ b) :
    twoPointMobius hab (z : OnePoint ℂ) = (((z - a) / (z - b) : ℂ) : OnePoint ℂ) := by
  rw [twoPointMobius_def, mobiusHomeomorph_apply, mobiusMap_coe]
  simp only [one_mul, ← sub_eq_add_neg, sub_ne_zero.mpr hzb, ↓reduceIte]

/-- `(PaperLib.Complex.twoPointMobius hab).symm` sends $0$ to $a$. -/
@[simp, grind =]
theorem twoPointMobius_symm_zero {a b : ℂ} (hab : a ≠ b) :
    (twoPointMobius hab).symm ((0 : ℂ) : OnePoint ℂ) = (a : OnePoint ℂ) :=
  (twoPointMobius hab).symm_apply_eq.mpr (twoPointMobius_self_left hab).symm

/-- `(PaperLib.Complex.twoPointMobius hab).symm` sends $\infty$ to $b$. -/
@[simp, grind =]
theorem twoPointMobius_symm_infty {a b : ℂ} (hab : a ≠ b) :
    (twoPointMobius hab).symm ∞ = (b : OnePoint ℂ) :=
  (twoPointMobius hab).symm_apply_eq.mpr (twoPointMobius_self_right hab).symm

/-- `(PaperLib.Complex.twoPointMobius hab).symm` sends $1$ to $\infty$. -/
@[simp, grind =]
theorem twoPointMobius_symm_one {a b : ℂ} (hab : a ≠ b) :
    (twoPointMobius hab).symm ((1 : ℂ) : OnePoint ℂ) = ∞ :=
  (twoPointMobius hab).symm_apply_eq.mpr (twoPointMobius_infty hab).symm

/-- For $w \ne 1$, `(PaperLib.Complex.twoPointMobius hab).symm` evaluates at $w$ to
$(b w - a) / (w - 1)$. -/
theorem twoPointMobius_symm_coe_of_ne_one {a b w : ℂ} (hab : a ≠ b) (hw : w ≠ 1) :
    (twoPointMobius hab).symm (w : OnePoint ℂ) = (((b * w - a) / (w - 1) : ℂ) : OnePoint ℂ) := by
  have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hzb : (b * w - a) / (w - 1) ≠ b := by
    intro heq
    have h1 : b * w - a = b * (w - 1) := (div_eq_iff hw1).mp heq
    exact hab (by linear_combination -h1)
  refine (twoPointMobius hab).symm_apply_eq.mpr ?_
  rw [twoPointMobius_coe_of_ne hab hzb]
  congr 1
  have hnum : (b * w - a) / (w - 1) - a = (b - a) * w / (w - 1) := by
    field_simp [hw1]; ring
  have hden : (b * w - a) / (w - 1) - b = (b - a) / (w - 1) := by
    field_simp [hw1]; ring
  rw [hnum, hden]
  field_simp [hw1, hba]

/-! #### Two-Point Affine Normalization $A_{a,b}(z) = 1 + 2\frac{z - a}{a - b}$ -/

/-- The affine normalization homeomorphism $A_{a,b}(z) = 1 + 2\frac{z - a}{a - b}$ ($a \ne b$) on
`OnePoint ℂ`, mapping $a \mapsto 1$, $b \mapsto -1$, and $\infty \mapsto \infty$. -/
noncomputable def twoPointAffine {a b : ℂ} (hab : a ≠ b) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  _root_.Complex.mobiusHomeomorph (a := 2) (b := -(a + b)) (c := 0) (d := a - b)
    (by simp [sub_ne_zero.mpr hab])

/-- Definitional unfolding of `PaperLib.Complex.twoPointAffine`. -/
theorem twoPointAffine_def {a b : ℂ} (hab : a ≠ b) :
    twoPointAffine hab =
      _root_.Complex.mobiusHomeomorph (a := 2) (b := -(a + b)) (c := 0) (d := a - b)
        (by simp [sub_ne_zero.mpr hab]) := by rfl

/-- Evaluation of `PaperLib.Complex.twoPointAffine hab` at any finite point $z \in \mathbb{C}$. -/
@[simp, grind =]
theorem twoPointAffine_coe {a b : ℂ} (hab : a ≠ b) (z : ℂ) :
    twoPointAffine hab (z : OnePoint ℂ) = ((1 + 2 * (z - a) / (a - b) : ℂ) : OnePoint ℂ) := by
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hcz : (0 : ℂ) * z + (a - b) ≠ 0 := by simpa using hab'
  rw [twoPointAffine_def, mobiusHomeomorph_apply, mobiusMap_coe]
  simp only [hcz, ↓reduceIte, OnePoint.coe_eq_coe]
  field_simp [hab']
  ring

/-- `PaperLib.Complex.twoPointAffine hab` fixes $\infty$. -/
@[simp, grind =]
theorem twoPointAffine_infty {a b : ℂ} (hab : a ≠ b) :
    twoPointAffine hab ∞ = ∞ := by
  rw [twoPointAffine_def, mobiusHomeomorph_apply, mobiusMap_infty]
  simp

/-- `PaperLib.Complex.twoPointAffine hab` sends $a$ to $1$. -/
theorem twoPointAffine_self_left {a b : ℂ} (hab : a ≠ b) :
    twoPointAffine hab (a : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
  simp

/-- `PaperLib.Complex.twoPointAffine hab` sends $b$ to $-1$. -/
theorem twoPointAffine_self_right {a b : ℂ} (hab : a ≠ b) :
    twoPointAffine hab (b : OnePoint ℂ) = ((-1 : ℂ) : OnePoint ℂ) := by
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  rw [twoPointAffine_coe]
  congr 1
  field_simp [hab']
  ring

/-- Evaluation of `(PaperLib.Complex.twoPointAffine hab).symm` at any finite point
$w \in \mathbb{C}$. -/
@[simp, grind =]
theorem twoPointAffine_symm_coe {a b : ℂ} (hab : a ≠ b) (w : ℂ) :
    (twoPointAffine hab).symm (w : OnePoint ℂ) =
      ((a + (w - 1) * (a - b) / 2 : ℂ) : OnePoint ℂ) := by
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  refine (twoPointAffine hab).symm_apply_eq.mpr ?_
  rw [twoPointAffine_coe]
  congr 1
  field_simp [hab']
  ring

/-- `(PaperLib.Complex.twoPointAffine hab).symm` fixes $\infty$. -/
@[simp, grind =]
theorem twoPointAffine_symm_infty {a b : ℂ} (hab : a ≠ b) :
    (twoPointAffine hab).symm ∞ = ∞ :=
  (twoPointAffine hab).symm_apply_eq.mpr (twoPointAffine_infty hab).symm

/-- **Möbius factorization**: composing the affine normalization $A_{a,b}$ with the canonical
Cayley Möbius map $M_{1,-1}(w) = \frac{w - 1}{w + 1}$ recovers $M_{a,b}(z) = \frac{z - a}{z - b}$.
-/
theorem twoPointAffine_trans_twoPointMobius {a b : ℂ} (hab : a ≠ b) :
    (twoPointAffine hab).trans (twoPointMobius (by norm_num : (1 : ℂ) ≠ -1)) =
      twoPointMobius hab := by
  ext p
  induction p using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases hzb : z = b
    · subst hzb
      simp [twoPointAffine_self_right hab]
    · have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
      have hzb' : z - b ≠ 0 := sub_ne_zero.mpr hzb
      have hden : (1 + 2 * (z - a) / (a - b)) - -1 = 2 * (z - b) / (a - b) := by
        field_simp [hab']
        ring
      have hw1 : 1 + 2 * (z - a) / (a - b) ≠ -1 := by
        intro h
        have h0 : 2 * (z - b) / (a - b) = 0 := by rw [← hden, h]; ring
        rcases div_eq_zero_iff.mp h0 with hmul | hzero
        · rcases mul_eq_zero.mp hmul with h2 | hzb0
          · exact two_ne_zero h2
          · exact hzb' hzb0
        · exact hab' hzero
      simp only [Homeomorph.trans_apply, twoPointAffine_coe, twoPointMobius_coe_of_ne hab hzb]
      rw [twoPointMobius_coe_of_ne (by norm_num : (1 : ℂ) ≠ -1) hw1]
      congr 1
      have hnum : (1 + 2 * (z - a) / (a - b)) - 1 = 2 * (z - a) / (a - b) := by ring
      rw [hnum, hden]
      field_simp [hab', hzb']

end TwoPointMobius

end PaperLib.Complex

/-! ### Topological Conjugacy Invariance on `OnePoint ℂ` and Scaled Quadratic Monomials -/

namespace PaperLib.Dynamics

open _root_.Dynamics Filter Function Metric OnePoint Set Topology
open scoped OnePoint

section TopologicalConjugacy

/-- Iterate equivariance $\Phi(f^{[k]}(z)) = g^{[k]}(\Phi(z))$ under a topological conjugacy
$\Phi \circ f = g \circ \Phi$ on `OnePoint ℂ`. -/
theorem homeomorph_iterate_conj {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} {f g : OnePoint ℂ → OnePoint ℂ}
    (hconj : ∀ z, Φ (f z) = g (Φ z)) (k : ℕ) (z : OnePoint ℂ) :
    Φ (f^[k] z) = g^[k] (Φ z) :=
  (Function.Semiconj.iterate_right hconj k) z

/-- Topological conjugacy on `OnePoint ℂ` preserves fixed points:
$f(z) = z \iff g(\Phi(z)) = \Phi(z)$. -/
theorem isFixedPt_conj_homeomorph {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} {f g : OnePoint ℂ → OnePoint ℂ}
    (hconj : ∀ z, Φ (f z) = g (Φ z)) {z : OnePoint ℂ} :
    IsFixedPt f z ↔ IsFixedPt g (Φ z) := by
  simp only [IsFixedPt, ← hconj z, Φ.injective.eq_iff]

/-- Topological conjugacy on `OnePoint ℂ` preserves $k$-periodic points:
$f^{[k]}(z) = z \iff g^{[k]}(\Phi(z)) = \Phi(z)$. -/
theorem isPeriodicPt_conj_homeomorph {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    {f g : OnePoint ℂ → OnePoint ℂ} (hconj : ∀ z, Φ (f z) = g (Φ z)) (k : ℕ) {z : OnePoint ℂ} :
    IsPeriodicPt f k z ↔ IsPeriodicPt g k (Φ z) :=
  isFixedPt_conj_homeomorph (homeomorph_iterate_conj hconj k)

/-- Topological conjugacy on `OnePoint ℂ` preserves orbit convergence:
$f^{[k]}(z) \to p \iff g^{[k]}(\Phi(z)) \to \Phi(p)$. -/
theorem tendsto_iterate_conj_homeomorph {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    {f g : OnePoint ℂ → OnePoint ℂ} (hconj : ∀ z, Φ (f z) = g (Φ z))
    {z p : OnePoint ℂ} :
    Tendsto (fun k ↦ f^[k] z) atTop (𝓝 p) ↔
      Tendsto (fun k ↦ g^[k] (Φ z)) atTop (𝓝 (Φ p)) := by
  constructor
  · intro ht
    have hcomp := Φ.continuous.continuousAt.tendsto.comp ht
    simpa only [Function.comp_def, homeomorph_iterate_conj hconj] using hcomp
  · intro ht
    have hcomp := Φ.symm.continuous.continuousAt.tendsto.comp ht
    simpa only [Function.comp_def, ← homeomorph_iterate_conj hconj, Φ.symm_apply_apply] using hcomp

private lemma isNormalIterateOn_empty_preimage_of_semiconj (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ)
    {f g : OnePoint ℂ → OnePoint ℂ} (hconj : ∀ z, Φ (f z) = g (Φ z))
    {U : Set (OnePoint ℂ)} (hN : IsNormalIterateOn ∅ g U) :
    IsNormalIterateOn ∅ f (Φ ⁻¹' U) := by
  rw [isNormalIterateOn_iff]
  refine ⟨by simp, fun _ ↦ by simp, fun x₀ hx₀ W hW ↦ ?_⟩
  let M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have : CompactSpace M := isCompact_iff_compactSpace.mp (isCompact_sphere _ 1)
  let ψ : M → M := riemannSphereEquiv ∘ Φ.symm ∘ riemannSphereEquiv.symm
  have hψ_ucont : UniformContinuous ψ :=
    CompactSpace.uniformContinuous_of_continuous
      (riemannSphereEquiv.continuous.comp
        (Φ.symm.continuous.comp riemannSphereEquiv.symm.continuous))
  have hW' : Prod.map ψ ψ ⁻¹' W ∈ uniformity M := hψ_ucont hW
  have hΦ_tend : Tendsto Φ (𝓝[Φ ⁻¹' U] x₀) (𝓝[U] (Φ x₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Φ.continuous.continuousAt.continuousWithinAt, self_mem_nhdsWithin⟩
  filter_upwards [hΦ_tend.eventually (hN.equicontinuousOn (Φ x₀) hx₀ _ hW')] with x hx n
  have hstep : (ψ (riemannSphereEquiv (g^[n] (Φ x₀))),
      ψ (riemannSphereEquiv (g^[n] (Φ x)))) ∈ W := hx n
  simpa only [ψ, Function.comp_apply, ← homeomorph_iterate_conj hconj,
    riemannSphereEquiv.symm_apply_apply, Φ.symm_apply_apply] using hstep

/-- **Spherical normality equivariance under homeomorphisms**: if $\Phi : \widehat{\mathbb{C}}
\simeq_{\mathrm{t}} \widehat{\mathbb{C}}$ conjugates $f$ to $g$, then $\{f^{[n]}\}$ is spherically
normal on $\Phi^{-1}(U)$ relative to $\emptyset$ if and only if $\{g^{[n]}\}$ is spherically normal
on $U$ relative to $\emptyset$. -/
theorem isNormalIterateOn_empty_preimage_homeomorph {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    {f g : OnePoint ℂ → OnePoint ℂ} (hconj : ∀ z, Φ (f z) = g (Φ z))
    {U : Set (OnePoint ℂ)} :
    IsNormalIterateOn ∅ f (Φ ⁻¹' U) ↔ IsNormalIterateOn ∅ g U := by
  have hsymm : ∀ w, Φ.symm (g w) = f (Φ.symm w) := fun w ↦
    Φ.symm_apply_eq.mpr (by rw [hconj, Φ.apply_symm_apply])
  refine ⟨fun hN ↦ ?_, isNormalIterateOn_empty_preimage_of_semiconj Φ hconj⟩
  have hpre := isNormalIterateOn_empty_preimage_of_semiconj Φ.symm hsymm hN
  have heq : Φ.symm ⁻¹' (Φ ⁻¹' U) = U := by ext w; simp
  rwa [heq] at hpre

/-- **Spherical Fatou set preimage invariance**: if $\Phi : \widehat{\mathbb{C}} \simeq_{\mathrm{t}}
\widehat{\mathbb{C}}$ satisfies $\Phi \circ f = g \circ \Phi$, then
$\Phi^{-1}(\mathcal{F}(\emptyset, g)) = \mathcal{F}(\emptyset, f)$. -/
theorem sphereFatouSet_empty_conj_homeomorph {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    {f g : OnePoint ℂ → OnePoint ℂ} (hconj : ∀ z, Φ (f z) = g (Φ z)) :
    Φ ⁻¹' sphereFatouSet ∅ g = sphereFatouSet ∅ f := by
  have hsymm : ∀ w, Φ.symm (g w) = f (Φ.symm w) := fun w ↦
    Φ.symm_apply_eq.mpr (by rw [hconj, Φ.apply_symm_apply])
  ext z
  simp only [mem_preimage, mem_sphereFatouSet_iff]
  constructor
  · rintro ⟨U, hU_open, hNU, hzU⟩
    exact ⟨Φ ⁻¹' U, hU_open.preimage Φ.continuous,
      (isNormalIterateOn_empty_preimage_homeomorph hconj).mpr hNU, hzU⟩
  · rintro ⟨V, hV_open, hNV, hzV⟩
    exact ⟨Φ.symm ⁻¹' V, hV_open.preimage Φ.symm.continuous,
      (isNormalIterateOn_empty_preimage_homeomorph hsymm).mpr hNV, by simpa using hzV⟩

/-- **Spherical Fatou set image equivariance**: if $\Phi : \widehat{\mathbb{C}} \simeq_{\mathrm{t}}
\widehat{\mathbb{C}}$ satisfies $\Phi \circ f = g \circ \Phi$, then
$\Phi(\mathcal{F}(\emptyset, f)) = \mathcal{F}(\emptyset, g)$. -/
theorem image_sphereFatouSet_empty_conj_homeomorph {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    {f g : OnePoint ℂ → OnePoint ℂ} (hconj : ∀ z, Φ (f z) = g (Φ z)) :
    Φ '' sphereFatouSet ∅ f = sphereFatouSet ∅ g := by
  rw [← sphereFatouSet_empty_conj_homeomorph hconj, Φ.surjective.image_preimage]

/-- **Spherical Julia set preimage invariance**: if $\Phi : \widehat{\mathbb{C}} \simeq_{\mathrm{t}}
\widehat{\mathbb{C}}$ satisfies $\Phi \circ f = g \circ \Phi$, then
$\Phi^{-1}(\mathcal{J}(\emptyset, g)) = \mathcal{J}(\emptyset, f)$. -/
theorem sphereJuliaSet_empty_conj_homeomorph {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    {f g : OnePoint ℂ → OnePoint ℂ} (hconj : ∀ z, Φ (f z) = g (Φ z)) :
    Φ ⁻¹' sphereJuliaSet ∅ g = sphereJuliaSet ∅ f := by
  rw [sphereJuliaSet_def, sphereJuliaSet_def, preimage_compl,
    sphereFatouSet_empty_conj_homeomorph hconj]

/-- **Spherical Julia set image equivariance**: if $\Phi : \widehat{\mathbb{C}} \simeq_{\mathrm{t}}
\widehat{\mathbb{C}}$ satisfies $\Phi \circ f = g \circ \Phi$, then
$\Phi(\mathcal{J}(\emptyset, f)) = \mathcal{J}(\emptyset, g)$. -/
theorem image_sphereJuliaSet_empty_conj_homeomorph {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    {f g : OnePoint ℂ → OnePoint ℂ} (hconj : ∀ z, Φ (f z) = g (Φ z)) :
    Φ '' sphereJuliaSet ∅ f = sphereJuliaSet ∅ g := by
  rw [← sphereJuliaSet_empty_conj_homeomorph hconj, Φ.surjective.image_preimage]

end TopologicalConjugacy

/-! ### Spherical & Planar Dynamics of `sqSphere` and Scaled Quadratic Monomials -/

section ScaledMonomialDynamics

/-- The exterior $(\widehat{\mathbb{C}} \setminus \overline{B(0, 1)})$ of the closed unit disk
including $\infty$ lies in `Dynamics.sphereFatouSet ∅ sqSphere`. -/
theorem compl_closedBall_unit_subset_sphereFatouSet_sqSphere :
    (OnePoint.some '' Metric.closedBall (0 : ℂ) 1)ᶜ ⊆ sphereFatouSet ∅ sqSphere := by
  have hdet : (0 : ℂ) * 0 - 1 * 1 ≠ 0 := by norm_num
  let ι : OnePoint ℂ ≃ₜ OnePoint ℂ := _root_.Complex.mobiusHomeomorph hdet
  have hconj : ∀ p : OnePoint ℂ, ι (sqSphere p) = sqSphere (ι p) := fun p ↦ by
    induction p using OnePoint.rec with
    | infty =>
      simp only [ι, sqSphere_infty, _root_.Complex.mobiusHomeomorph_apply,
        _root_.Complex.mobiusMap_infty, one_ne_zero, ↓reduceIte, zero_div, sqSphere_coe]
      norm_num
    | coe z =>
      by_cases hz : z = 0
      · subst hz
        simp [ι, _root_.Complex.mobiusHomeomorph_apply, _root_.Complex.mobiusMap_coe]
      · have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
        dsimp only [ι]
        have hz2' : (1 : ℂ) * z ^ 2 + 0 ≠ 0 := by simpa using hz2
        have hz' : (1 : ℂ) * z + 0 ≠ 0 := by simpa using hz
        simp only [sqSphere_coe, _root_.Complex.mobiusHomeomorph_apply,
          _root_.Complex.mobiusMap_coe, hz2', hz', ↓reduceIte, OnePoint.coe_eq_coe]
        field_simp [hz]
        ring
  rw [← sphereFatouSet_empty_conj_homeomorph hconj]
  intro p hp
  refine ball_unit_subset_sphereFatouSet_sqSphere ?_
  induction p using OnePoint.rec with
  | infty =>
    simp only [ι, _root_.Complex.mobiusHomeomorph_apply, _root_.Complex.mobiusMap_infty,
      one_ne_zero, ↓reduceIte, zero_div]
    exact ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩
  | coe z =>
    have hgt : 1 < ‖z‖ := by
      by_contra hle
      exact hp ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using not_lt.mp hle, rfl⟩
    have hz : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hιz : ι (z : OnePoint ℂ) = ((1 / z : ℂ) : OnePoint ℂ) := by
      simp [ι, _root_.Complex.mobiusHomeomorph_apply, _root_.Complex.mobiusMap_coe, hz]
    rw [hιz]
    refine ⟨1 / z, ?_, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, one_div, norm_inv]
    exact inv_lt_one_of_one_lt₀ hgt

/-- **Spherical Fatou set of `Dynamics.sqSphere`**: the disjoint union of the open unit disk
$B(0, 1)$ and the exterior $\widehat{\mathbb{C}} \setminus \overline{B(0, 1)}$. -/
theorem sphereFatouSet_sqSphere :
    sphereFatouSet ∅ sqSphere =
      (OnePoint.some '' Metric.ball (0 : ℂ) 1) ∪
        (OnePoint.some '' Metric.closedBall (0 : ℂ) 1)ᶜ := by
  refine Subset.antisymm (fun p hp ↦ ?_)
    (union_subset ball_unit_subset_sphereFatouSet_sqSphere
      compl_closedBall_unit_subset_sphereFatouSet_sqSphere)
  induction p using OnePoint.rec with
  | infty => exact Or.inr fun ⟨u, _, hu⟩ ↦ OnePoint.coe_ne_infty u hu
  | coe z =>
    rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
    · exact Or.inl ⟨z, by simpa [Metric.mem_ball, dist_zero_right] using hlt, rfl⟩
    · exfalso
      exact sphere_unit_subset_sphereJuliaSet_sqSphere
        ⟨z, by simpa [Metric.mem_sphere, dist_zero_right] using heq, rfl⟩ hp
    · refine Or.inr fun ⟨u, hu, huz⟩ ↦ ?_
      obtain rfl : u = z := OnePoint.coe_injective huz
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      linarith

/-- **Spherical Julia set of `Dynamics.sqSphere`**: the unit circle $S^1 \subset \mathbb{C} \subset
\widehat{\mathbb{C}}$. -/
theorem sphereJuliaSet_sqSphere :
    sphereJuliaSet ∅ sqSphere = OnePoint.some '' Metric.sphere (0 : ℂ) 1 := by
  refine Subset.antisymm (fun p hp ↦ ?_) sphere_unit_subset_sphereJuliaSet_sqSphere
  rw [mem_sphereJuliaSet_iff, sphereFatouSet_sqSphere, mem_union, not_or, mem_compl_iff,
    not_not] at hp
  obtain ⟨hnot_ball, z, hz_closed, rfl⟩ := hp
  have hle : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_closed
  have hge : 1 ≤ ‖z‖ := not_lt.mp fun hlt ↦
    hnot_ball ⟨z, by simpa [Metric.mem_ball, dist_zero_right] using hlt, rfl⟩
  exact ⟨z, by simpa [Metric.mem_sphere, dist_zero_right] using le_antisymm hle hge, rfl⟩

/-- The scaled quadratic monomial $R_c(z) = c z^2$ extended to `OnePoint ℂ` by
$\infty \mapsto \infty$. -/
def scaledSqSphere (c : ℂ) : OnePoint ℂ → OnePoint ℂ :=
  fun p ↦ p.elim ∞ fun z ↦ ((c * z ^ 2 : ℂ) : OnePoint ℂ)

/-- Definitional unfolding of `PaperLib.Dynamics.scaledSqSphere`. -/
theorem scaledSqSphere_def (c : ℂ) :
    scaledSqSphere c = fun p ↦ p.elim ∞ fun z ↦ ((c * z ^ 2 : ℂ) : OnePoint ℂ) := by rfl

/-- Evaluation of `PaperLib.Dynamics.scaledSqSphere c` at a finite point $z \in \mathbb{C}$. -/
@[simp, grind =]
theorem scaledSqSphere_coe (c z : ℂ) :
    scaledSqSphere c (z : OnePoint ℂ) = ((c * z ^ 2 : ℂ) : OnePoint ℂ) := by rfl

/-- `PaperLib.Dynamics.scaledSqSphere c` fixes $\infty$. -/
@[simp, grind =]
theorem scaledSqSphere_infty (c : ℂ) : scaledSqSphere c ∞ = ∞ := by rfl

/-- For $c = 1$, `PaperLib.Dynamics.scaledSqSphere 1` coincides with `Dynamics.sqSphere`. -/
theorem scaledSqSphere_one : scaledSqSphere 1 = sqSphere := by
  funext p
  induction p using OnePoint.rec <;> simp

/-- For $c \ne 0$, multiplication by $c$ on `OnePoint ℂ` conjugates
`PaperLib.Dynamics.scaledSqSphere c` to `Dynamics.sqSphere`. -/
theorem scaledSqSphere_conj_sqSphere {c : ℂ} (hc : c ≠ 0) (p : OnePoint ℂ) :
    _root_.Complex.mobiusHomeomorph (a := c) (b := 0) (c := 0) (d := 1) (by simp [hc])
        (scaledSqSphere c p) =
      sqSphere (_root_.Complex.mobiusHomeomorph (a := c) (b := 0) (c := 0) (d := 1)
        (by simp [hc]) p) := by
  induction p using OnePoint.rec with
  | infty =>
    simp [_root_.Complex.mobiusHomeomorph_apply, _root_.Complex.mobiusMap_infty]
  | coe z =>
    simp only [scaledSqSphere_coe, _root_.Complex.mobiusHomeomorph_apply,
      _root_.Complex.mobiusMap_coe, zero_mul, zero_add, one_ne_zero, ↓reduceIte, sqSphere_coe]
    congr 1
    ring

/-- Closed-form $k$-th iterate of $z \mapsto c z^2$ ($c \ne 0$) on $\mathbb{C}$:
$R_c^{[k]}(z_0) = c^{-1} (c z_0)^{2^k}$. -/
theorem mul_sq_iterate {c : ℂ} (hc : c ≠ 0) (k : ℕ) (z₀ : ℂ) :
    (fun z : ℂ ↦ c * z ^ 2)^[k] z₀ = c⁻¹ * (c * z₀) ^ (2 ^ k) := by
  induction k with
  | zero => simp [inv_mul_cancel_left₀ hc]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hpow : ((c * z₀) ^ (2 ^ k)) ^ 2 = (c * z₀) ^ (2 ^ (k + 1)) := by
      rw [← pow_mul, pow_succ]
    calc c * (c⁻¹ * (c * z₀) ^ (2 ^ k)) ^ 2
        = (c * c⁻¹) * c⁻¹ * ((c * z₀) ^ (2 ^ k)) ^ 2 := by ring
      _ = c⁻¹ * (c * z₀) ^ (2 ^ (k + 1)) := by rw [mul_inv_cancel₀ hc, one_mul, hpow]

/-- Closed-form $k$-th iterate of `PaperLib.Dynamics.scaledSqSphere c` ($c \ne 0$) at a finite point
$z_0 \in \mathbb{C}$. -/
theorem scaledSqSphere_iterate_coe {c : ℂ} (hc : c ≠ 0) (k : ℕ) (z₀ : ℂ) :
    (scaledSqSphere c)^[k] (z₀ : OnePoint ℂ) =
      ((c⁻¹ * (c * z₀) ^ (2 ^ k) : ℂ) : OnePoint ℂ) := by
  have heq : ∀ n : ℕ, (scaledSqSphere c)^[n] (z₀ : OnePoint ℂ) =
      (((fun z : ℂ ↦ c * z ^ 2)^[n] z₀ : ℂ) : OnePoint ℂ) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, scaledSqSphere_coe,
        Function.iterate_succ_apply']
  rw [heq k, mul_sq_iterate hc]

/-- Every iterate of `PaperLib.Dynamics.scaledSqSphere c` fixes $\infty$. -/
@[simp, grind =]
theorem scaledSqSphere_iterate_infty (c : ℂ) (k : ℕ) :
    (scaledSqSphere c)^[k] ∞ = ∞ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, scaledSqSphere_infty]

/-- Complete preimage invariance of the circle $S(0, \lVert c \rVert^{-1})$ under
$z \mapsto c z^2$ ($c \ne 0$). -/
theorem preimage_mul_sq_sphere {c : ℂ} (hc : c ≠ 0) :
    (fun z : ℂ ↦ c * z ^ 2) ⁻¹' Metric.sphere (0 : ℂ) ‖c‖⁻¹ =
      Metric.sphere (0 : ℂ) ‖c‖⁻¹ := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  ext z
  simp only [mem_preimage, Metric.mem_sphere, dist_zero_right, norm_mul, norm_pow]
  constructor
  · intro h
    have hsq : (‖c‖ * ‖z‖) ^ 2 = 1 ^ 2 := by
      calc (‖c‖ * ‖z‖) ^ 2 = ‖c‖ * (‖c‖ * ‖z‖ ^ 2) := by ring
        _ = ‖c‖ * ‖c‖⁻¹ := by rw [h]
        _ = 1 ^ 2 := by rw [mul_inv_cancel₀ hc_pos.ne', one_pow]
    have hprod : ‖c‖ * ‖z‖ = 1 :=
      (sq_eq_sq₀ (by positivity) zero_le_one).mp hsq
    exact eq_inv_of_mul_eq_one_right hprod
  · intro hz
    rw [hz]
    field_simp [hc_pos.ne']

/-- Surjective forward invariance of the circle $S(0, \lVert c \rVert^{-1})$ under
$z \mapsto c z^2$ ($c \ne 0$). -/
theorem image_mul_sq_sphere {c : ℂ} (hc : c ≠ 0) :
    (fun z : ℂ ↦ c * z ^ 2) '' Metric.sphere (0 : ℂ) ‖c‖⁻¹ =
      Metric.sphere (0 : ℂ) ‖c‖⁻¹ := by
  refine Subset.antisymm (image_subset_iff.mpr (preimage_mul_sq_sphere hc).ge) fun w hw ↦ ?_
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hw_ne : w ≠ 0 := by
    rw [Metric.mem_sphere, dist_zero_right] at hw
    exact norm_ne_zero_iff.mp (hw ▸ inv_ne_zero hc_pos.ne')
  have hcw_ne : c⁻¹ * w ≠ 0 := mul_ne_zero (inv_ne_zero hc) hw_ne
  let z : ℂ := _root_.Complex.exp (_root_.Complex.log (c⁻¹ * w) / 2)
  have hcz : c * z ^ 2 = w := by
    have hz2 : z ^ 2 = c⁻¹ * w := by
      dsimp only [z]
      rw [← _root_.Complex.exp_nat_mul]
      have hmul : (2 : ℕ) * (_root_.Complex.log (c⁻¹ * w) / 2) = _root_.Complex.log (c⁻¹ * w) := by
        push_cast; ring
      rw [hmul, _root_.Complex.exp_log hcw_ne]
    rw [hz2, mul_inv_cancel_left₀ hc]
  have hz_mem : z ∈ Metric.sphere (0 : ℂ) ‖c‖⁻¹ := by
    rw [← preimage_mul_sq_sphere hc, mem_preimage, hcz]
    exact hw
  exact ⟨z, hz_mem, hcz⟩

private lemma tendsto_two_pow_atTop : Tendsto (fun k : ℕ ↦ 2 ^ k) atTop atTop :=
  tendsto_atTop_mono (fun _ ↦ (Nat.lt_pow_self Nat.one_lt_two).le) tendsto_id

/-- **Attracting basin of $0$ on $\mathbb{C}$**: for $c \ne 0$ and $\lVert z_0 \rVert <
\lVert c \rVert^{-1}$, the iterates of $z \mapsto c z^2$ at $z_0$ converge to $0$. -/
theorem tendsto_mul_sq_iterate_zero {c z₀ : ℂ} (hc : c ≠ 0) (hz₀ : ‖z₀‖ < ‖c‖⁻¹) :
    Tendsto (fun k ↦ (fun z : ℂ ↦ c * z ^ 2)^[k] z₀) atTop (𝓝 0) := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hcz_lt : ‖c * z₀‖ < 1 := by
    rw [norm_mul]
    calc ‖c‖ * ‖z₀‖ < ‖c‖ * ‖c‖⁻¹ := mul_lt_mul_of_pos_left hz₀ hc_pos
      _ = 1 := mul_inv_cancel₀ hc_pos.ne'
  have hpow : Tendsto (fun k ↦ (c * z₀) ^ (2 ^ k)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Function.comp_def, norm_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hcz_lt).comp tendsto_two_pow_atTop)
  have hmul : Tendsto (fun k ↦ c⁻¹ * (c * z₀) ^ (2 ^ k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul c⁻¹
  simpa only [mul_sq_iterate hc] using hmul

/-- **Attracting basin of $0$ on `OnePoint ℂ`**: for $c \ne 0$ and $\lVert z_0 \rVert <
\lVert c \rVert^{-1}$, the spherical iterates of `PaperLib.Dynamics.scaledSqSphere c` at $z_0$
converge to $0$. -/
theorem tendsto_scaledSqSphere_iterate_zero {c z₀ : ℂ} (hc : c ≠ 0) (hz₀ : ‖z₀‖ < ‖c‖⁻¹) :
    Tendsto (fun k ↦ (scaledSqSphere c)^[k] (z₀ : OnePoint ℂ)) atTop
      (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
  have h := OnePoint.continuous_coe.continuousAt.tendsto.comp
    (tendsto_mul_sq_iterate_zero hc hz₀)
  simpa only [Function.comp_def, mul_sq_iterate hc, ← scaledSqSphere_iterate_coe hc] using h

/-- **Escape to $\infty$ in norm on $\mathbb{C}$**: for $c \ne 0$ and $\lVert c \rVert^{-1} <
\lVert z_0 \rVert$, $\lVert R_c^{[k]}(z_0) \rVert \to +\infty$ as $k \to \infty$. -/
theorem tendsto_norm_mul_sq_iterate_atTop {c z₀ : ℂ} (hc : c ≠ 0) (hz₀ : ‖c‖⁻¹ < ‖z₀‖) :
    Tendsto (fun k ↦ ‖(fun z : ℂ ↦ c * z ^ 2)^[k] z₀‖) atTop atTop := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hcz_gt : 1 < ‖c * z₀‖ := by
    rw [norm_mul]
    calc (1 : ℝ) = ‖c‖ * ‖c‖⁻¹ := (mul_inv_cancel₀ hc_pos.ne').symm
      _ < ‖c‖ * ‖z₀‖ := mul_lt_mul_of_pos_left hz₀ hc_pos
  have hpow : Tendsto (fun k ↦ ‖c * z₀‖ ^ (2 ^ k)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hcz_gt).comp tendsto_two_pow_atTop
  have hmul : Tendsto (fun k ↦ ‖c‖⁻¹ * ‖c * z₀‖ ^ (2 ^ k)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (inv_pos.mpr hc_pos) hpow
  refine hmul.congr fun k ↦ ?_
  simp only [mul_sq_iterate hc, norm_mul, norm_inv, norm_pow]

/-- **Attracting basin of $\infty$ on `OnePoint ℂ`**: for $c \ne 0$ and $\lVert c \rVert^{-1} <
\lVert z_0 \rVert$, the spherical iterates of `PaperLib.Dynamics.scaledSqSphere c` at $z_0$ converge
to $\infty$. -/
theorem tendsto_scaledSqSphere_iterate_infty {c z₀ : ℂ} (hc : c ≠ 0) (hz₀ : ‖c‖⁻¹ < ‖z₀‖) :
    Tendsto (fun k ↦ (scaledSqSphere c)^[k] (z₀ : OnePoint ℂ)) atTop (𝓝 ∞) := by
  have hcob : Tendsto (fun k ↦ (fun z : ℂ ↦ c * z ^ 2)^[k] z₀) atTop (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_atTop_iff_cobounded.mp (tendsto_norm_mul_sq_iterate_atTop hc hz₀)
  have hinf := OnePoint.tendsto_coe_infty.comp hcob
  simpa only [Function.comp_def, mul_sq_iterate hc, ← scaledSqSphere_iterate_coe hc] using hinf

/-- **Spherical Julia set of `PaperLib.Dynamics.scaledSqSphere c`** ($c \ne 0$): the circle
$S(0, \lVert c \rVert^{-1})$ embedded in `OnePoint ℂ`. -/
theorem sphereJuliaSet_scaledSqSphere {c : ℂ} (hc : c ≠ 0) :
    sphereJuliaSet ∅ (scaledSqSphere c) =
      OnePoint.some '' Metric.sphere (0 : ℂ) ‖c‖⁻¹ := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [← sphereJuliaSet_empty_conj_homeomorph (scaledSqSphere_conj_sqSphere hc),
    sphereJuliaSet_sqSphere]
  ext p
  induction p using OnePoint.rec with
  | infty =>
    simp [_root_.Complex.mobiusHomeomorph_apply, _root_.Complex.mobiusMap_infty]
  | coe z =>
    simp only [mem_preimage, _root_.Complex.mobiusHomeomorph_apply, _root_.Complex.mobiusMap_coe,
      zero_mul, zero_add, one_ne_zero, ↓reduceIte, add_zero, div_one, mem_image,
      OnePoint.coe_eq_coe, exists_eq_right, Metric.mem_sphere, dist_zero_right, norm_mul]
    exact ⟨fun h ↦ eq_inv_of_mul_eq_one_right h,
      fun h ↦ by rw [h, mul_inv_cancel₀ hc_pos.ne']⟩

/-- **Spherical Fatou set of `PaperLib.Dynamics.scaledSqSphere c`** ($c \ne 0$): the union of the
open disk $B(0, \lVert c \rVert^{-1})$ and the exterior $\widehat{\mathbb{C}} \setminus
\overline{B(0, \lVert c \rVert^{-1})}$. -/
theorem sphereFatouSet_scaledSqSphere {c : ℂ} (hc : c ≠ 0) :
    sphereFatouSet ∅ (scaledSqSphere c) =
      (OnePoint.some '' Metric.ball (0 : ℂ) ‖c‖⁻¹) ∪
        (OnePoint.some '' Metric.closedBall (0 : ℂ) ‖c‖⁻¹)ᶜ := by
  rw [← compl_sphereJuliaSet, sphereJuliaSet_scaledSqSphere hc]
  ext p
  induction p using OnePoint.rec with
  | infty => simp
  | coe z =>
    simp only [mem_compl_iff, mem_image, OnePoint.coe_eq_coe, exists_eq_right, mem_union,
      Metric.mem_sphere, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_le]
    exact ne_iff_lt_or_gt

/-- Finite-plane trace of `Dynamics.sphereJuliaSet ∅ (PaperLib.Dynamics.scaledSqSphere c)`
($c \ne 0$). -/
theorem preimage_coe_sphereJuliaSet_scaledSqSphere {c : ℂ} (hc : c ≠ 0) :
    ((↑) : ℂ → OnePoint ℂ) ⁻¹' sphereJuliaSet ∅ (scaledSqSphere c) =
      Metric.sphere (0 : ℂ) ‖c‖⁻¹ := by
  rw [sphereJuliaSet_scaledSqSphere hc]
  exact OnePoint.coe_injective.preimage_image _

/-- **Planar Julia set of $z \mapsto c z^2$** ($c \ne 0$):
$\mathcal{J}(z \mapsto c z^2) = S(0, \lVert c \rVert^{-1})$. -/
theorem juliaSet_mul_sq {c : ℂ} (hc : c ≠ 0) :
    juliaSet (fun z : ℂ ↦ c * z ^ 2) = Metric.sphere (0 : ℂ) ‖c‖⁻¹ := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hconj : ∀ z : ℂ, c * (c * z ^ 2) + 0 = (c * z + 0) ^ 2 := fun z ↦ by ring
  rw [← juliaSet_affine_conj (g := fun w : ℂ ↦ w ^ 2) hc hconj, juliaSet_pow (le_refl 2)]
  ext z
  simp only [mem_preimage, add_zero, Metric.mem_sphere, dist_zero_right, norm_mul]
  exact ⟨fun h ↦ eq_inv_of_mul_eq_one_right h,
    fun h ↦ by rw [h, mul_inv_cancel₀ hc_pos.ne']⟩

/-- **Planar Fatou set of $z \mapsto c z^2$** ($c \ne 0$):
$\mathcal{F}(z \mapsto c z^2) = B(0, \lVert c \rVert^{-1}) \cup
\{z \in \mathbb{C} \mid \lVert c \rVert^{-1} < \lVert z \rVert\}$. -/
theorem fatouSet_mul_sq {c : ℂ} (hc : c ≠ 0) :
    fatouSet (fun z : ℂ ↦ c * z ^ 2) =
      Metric.ball (0 : ℂ) ‖c‖⁻¹ ∪ {z : ℂ | ‖c‖⁻¹ < ‖z‖} := by
  rw [← compl_juliaSet, juliaSet_mul_sq hc]
  ext z
  simp only [mem_compl_iff, Metric.mem_sphere, Metric.mem_ball, dist_zero_right, mem_union,
    Set.mem_ofPred_eq]
  exact ne_iff_lt_or_gt

end ScaledMonomialDynamics

end PaperLib.Dynamics

/-! ### Apollonius Circle and Bisector Pullbacks under `PaperLib.Complex.twoPointMobius` -/

namespace PaperLib.Complex

open _root_.Complex Metric OnePoint Set
open scoped OnePoint

section BisectorPullback

/-- **Spherical bisector pullback ($r = 1$)**: the preimage of the unit circle under
$M_{a,b}(z) = \frac{z - a}{z - b}$ ($a \ne b$) is the perpendicular bisector of $a$ and $b$
together with $\infty$. -/
theorem preimage_twoPointMobius_unitSphere {a b : ℂ} (hab : a ≠ b) :
    (twoPointMobius hab) ⁻¹' (OnePoint.some '' Metric.sphere (0 : ℂ) 1) =
      (OnePoint.some '' {z : ℂ | ‖z - a‖ = ‖z - b‖}) ∪ {∞} := by
  ext p
  induction p using OnePoint.rec with
  | infty =>
    simp [twoPointMobius_infty]
  | coe z =>
    by_cases hzb : z = b
    · subst hzb
      simp only [mem_preimage, twoPointMobius_self_right, mem_image, mem_union, mem_singleton_iff,
        OnePoint.coe_ne_infty, OnePoint.coe_eq_coe, and_false, exists_false, exists_eq_right,
        or_false, Set.mem_ofPred_eq, sub_self, norm_zero, false_iff]
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)
    · have hzb_pos : 0 < ‖z - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzb)
      simp only [mem_preimage, twoPointMobius_coe_of_ne hab hzb, mem_image, OnePoint.coe_eq_coe,
        exists_eq_right, Metric.mem_sphere, dist_zero_right, norm_div, mem_union,
        Set.mem_ofPred_eq, mem_singleton_iff, OnePoint.coe_ne_infty, or_false]
      exact div_eq_one_iff_eq hzb_pos.ne'

/-- **Planar bisector pullback ($r = 1$)**: the finite-plane preimage of the unit circle under
$M_{a,b}$ ($a \ne b$) is the equidistant bisector $\{z \in \mathbb{C} \mid
\lVert z - a \rVert = \lVert z - b \rVert\}$. -/
theorem preimage_coe_twoPointMobius_unitSphere {a b : ℂ} (hab : a ≠ b) :
    ((↑) : ℂ → OnePoint ℂ) ⁻¹'
        ((twoPointMobius hab) ⁻¹' (OnePoint.some '' Metric.sphere (0 : ℂ) 1)) =
      {z : ℂ | ‖z - a‖ = ‖z - b‖} := by
  rw [preimage_twoPointMobius_unitSphere hab]
  ext z
  simp [OnePoint.coe_ne_infty]

/-- Under $M_{a,b}$ ($a \ne b$), a finite point $z \in \mathbb{C}$ maps into the open unit disk
$B(0, 1)$ if and only if $z$ lies strictly closer to $a$ than to $b$. -/
theorem twoPointMobius_coe_mem_unitBall_iff {a b z : ℂ} (hab : a ≠ b) :
    twoPointMobius hab (z : OnePoint ℂ) ∈ OnePoint.some '' Metric.ball (0 : ℂ) 1 ↔
      ‖z - a‖ < ‖z - b‖ := by
  by_cases hzb : z = b
  · subst hzb
    simp only [twoPointMobius_self_right, mem_image, OnePoint.coe_ne_infty, and_false,
      exists_false, sub_self, norm_zero, false_iff, not_lt]
    exact norm_nonneg _
  · have hzb_pos : 0 < ‖z - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzb)
    simp only [twoPointMobius_coe_of_ne hab hzb, mem_image, OnePoint.coe_eq_coe, exists_eq_right,
      Metric.mem_ball, dist_zero_right, norm_div]
    exact div_lt_one hzb_pos

/-- Under $M_{a,b}$ ($a \ne b$), a finite point $z \in \mathbb{C}$ (including $z = b$) maps into the
exterior $\widehat{\mathbb{C}} \setminus \overline{B(0, 1)}$ if and only if $z$ lies strictly closer
to $b$ than to $a$. -/
theorem twoPointMobius_coe_mem_compl_unitClosedBall_iff {a b z : ℂ} (hab : a ≠ b) :
    twoPointMobius hab (z : OnePoint ℂ) ∈ (OnePoint.some '' Metric.closedBall (0 : ℂ) 1)ᶜ ↔
      ‖z - b‖ < ‖z - a‖ := by
  by_cases hzb : z = b
  · subst hzb
    simp only [twoPointMobius_self_right, mem_compl_iff, mem_image, OnePoint.coe_ne_infty,
      and_false, exists_false, not_false_eq_true, sub_self, norm_zero, true_iff]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  · have hzb_pos : 0 < ‖z - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzb)
    simp only [twoPointMobius_coe_of_ne hab hzb, mem_compl_iff, mem_image, OnePoint.coe_eq_coe,
      exists_eq_right, Metric.mem_closedBall, dist_zero_right, norm_div, not_le]
    exact one_lt_div hzb_pos

private lemma norm_sub_neg_one_sq_sub_norm_sub_one_sq (z : ℂ) :
    ‖z - (-1)‖ ^ 2 - ‖z - 1‖ ^ 2 = 4 * z.re := by
  rw [← _root_.Complex.normSq_eq_norm_sq, ← _root_.Complex.normSq_eq_norm_sq,
    _root_.Complex.normSq_apply, _root_.Complex.normSq_apply]
  simp only [sub_re, sub_im, neg_re, neg_im, one_re, one_im]
  ring

/-- The equidistant locus $\{z \in \mathbb{C} \mid \lVert z - 1 \rVert = \lVert z - (-1) \rVert\}$
is the imaginary axis $\{z \in \mathbb{C} \mid \mathrm{Re}(z) = 0\}$. -/
theorem setOf_norm_sub_one_eq_norm_sub_neg_one :
    {z : ℂ | ‖z - 1‖ = ‖z - (-1)‖} = {z : ℂ | z.re = 0} := by
  ext z
  simp only [Set.mem_ofPred_eq, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have h := norm_sub_neg_one_sq_sub_norm_sub_one_sq z
  exact ⟨fun heq ↦ by linarith, fun hre ↦ by linarith⟩

/-- The open half-plane closer to $1$ than to $-1$ is the right half-plane
$\{z \in \mathbb{C} \mid 0 < \mathrm{Re}(z)\}$. -/
theorem setOf_norm_sub_one_lt_norm_sub_neg_one :
    {z : ℂ | ‖z - 1‖ < ‖z - (-1)‖} = {z : ℂ | 0 < z.re} := by
  ext z
  simp only [Set.mem_ofPred_eq, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have h := norm_sub_neg_one_sq_sub_norm_sub_one_sq z
  exact ⟨fun hlt ↦ by linarith, fun hre ↦ by linarith⟩

/-- The open half-plane closer to $-1$ than to $1$ is the left half-plane
$\{z \in \mathbb{C} \mid \mathrm{Re}(z) < 0\}$. -/
theorem setOf_norm_sub_neg_one_lt_norm_sub_one :
    {z : ℂ | ‖z - (-1)‖ < ‖z - 1‖} = {z : ℂ | z.re < 0} := by
  ext z
  simp only [Set.mem_ofPred_eq, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have h := norm_sub_neg_one_sq_sub_norm_sub_one_sq z
  exact ⟨fun hlt ↦ by linarith, fun hre ↦ by linarith⟩

end BisectorPullback

section ApolloniusPullback

/-- **Apollonius norm-square completion of the square**: for any $a, b, z \in \mathbb{C}$ and
$1 < r$, completing the square in $\lVert z - a \rVert^2 - r^2 \lVert z - b \rVert^2$ centers at
$(r^2 b - a) / (r^2 - 1)$ with radius $r \lVert a - b \rVert / (r^2 - 1)$. -/
theorem norm_sub_sq_sub_mul_norm_sub_sq_apollonius {r : ℝ} (hr : 1 < r) (a b z : ℂ) :
    ‖z - a‖ ^ 2 - r ^ 2 * ‖z - b‖ ^ 2 =
      -(r ^ 2 - 1) *
        (‖z - ((r ^ 2 : ℂ) * b - a) / ((r ^ 2 : ℂ) - 1)‖ ^ 2 -
          (r * ‖a - b‖ / (r ^ 2 - 1)) ^ 2) := by
  have hr2 : r ^ 2 - 1 ≠ 0 := by nlinarith
  have hcast : ((r ^ 2 : ℂ) - 1) = ((r ^ 2 - 1 : ℝ) : ℂ) := by push_cast; ring
  have hcast_r2 : ((r ^ 2 : ℂ)) = ((r ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hrad : (r * ‖a - b‖ / (r ^ 2 - 1)) ^ 2 =
      r ^ 2 * ‖a - b‖ ^ 2 / (r ^ 2 - 1) ^ 2 := by rw [div_pow, mul_pow]
  rw [hcast, hcast_r2, hrad, ← _root_.Complex.normSq_eq_norm_sq,
    ← _root_.Complex.normSq_eq_norm_sq, ← _root_.Complex.normSq_eq_norm_sq,
    ← _root_.Complex.normSq_eq_norm_sq, _root_.Complex.normSq_apply,
    _root_.Complex.normSq_apply, _root_.Complex.normSq_apply, _root_.Complex.normSq_apply]
  have hre : ((((r ^ 2 : ℝ) : ℂ) * b - a) / ((r ^ 2 - 1 : ℝ) : ℂ)).re =
      (r ^ 2 * b.re - a.re) / (r ^ 2 - 1) := by
    rw [div_ofReal_re]
    simp only [sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  have him : ((((r ^ 2 : ℝ) : ℂ) * b - a) / ((r ^ 2 - 1 : ℝ) : ℂ)).im =
      (r ^ 2 * b.im - a.im) / (r ^ 2 - 1) := by
    rw [div_ofReal_im]
    simp only [sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  simp only [sub_re, sub_im, hre, him]
  field_simp [hr2]
  ring

private lemma norm_sub_eq_mul_norm_sub_iff_apollonius {a b z : ℂ} (hab : a ≠ b) {r : ℝ}
    (hr : 1 < r) :
    ‖z - a‖ = r * ‖z - b‖ ↔
      ‖z - ((r ^ 2 : ℂ) * b - a) / ((r ^ 2 : ℂ) - 1)‖ = r * ‖a - b‖ / (r ^ 2 - 1) := by
  have hr2_pos : 0 < r ^ 2 - 1 := by nlinarith
  have hab_pos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hR_nonneg : 0 ≤ r * ‖a - b‖ / (r ^ 2 - 1) := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity),
    ← sq_eq_sq₀ (norm_nonneg _) hR_nonneg, mul_pow]
  have hid := norm_sub_sq_sub_mul_norm_sub_sq_apollonius hr a b z
  constructor
  · intro hsq
    have h0 : -(r ^ 2 - 1) *
        (‖z - ((r ^ 2 : ℂ) * b - a) / ((r ^ 2 : ℂ) - 1)‖ ^ 2 -
          (r * ‖a - b‖ / (r ^ 2 - 1)) ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h2
    · linarith
    · linarith
  · intro hsq
    nlinarith

/-- **Spherical Apollonius circle pullback ($1 < r$)**: for $a \ne b$ and $1 < r$, the preimage of
the circle $S(0, r) \subset \widehat{\mathbb{C}}$ under $M_{a,b}$ contains only finite points and
equals the Apollonius circle centered at $(r^2 b - a)/(r^2 - 1)$ with radius
$r \lVert a - b \rVert / (r^2 - 1)$. -/
theorem preimage_twoPointMobius_sphere_of_one_lt {a b : ℂ} (hab : a ≠ b) {r : ℝ} (hr : 1 < r) :
    (twoPointMobius hab) ⁻¹' (OnePoint.some '' Metric.sphere (0 : ℂ) r) =
      OnePoint.some ''
        {z : ℂ | ‖z - ((r ^ 2 : ℂ) * b - a) / ((r ^ 2 : ℂ) - 1)‖ =
          r * ‖a - b‖ / (r ^ 2 - 1)} := by
  ext p
  induction p using OnePoint.rec with
  | infty =>
    simp only [mem_preimage, twoPointMobius_infty, mem_image, OnePoint.coe_eq_coe,
      exists_eq_right, Metric.mem_sphere, dist_zero_right, norm_one, OnePoint.coe_ne_infty,
      and_false, exists_false, iff_false]
    exact hr.ne
  | coe z =>
    by_cases hzb : z = b
    · subst hzb
      simp only [mem_preimage, twoPointMobius_self_right, mem_image, OnePoint.coe_ne_infty,
        and_false, exists_false, OnePoint.coe_eq_coe, exists_eq_right, Set.mem_ofPred_eq,
        false_iff]
      rw [← norm_sub_eq_mul_norm_sub_iff_apollonius hab hr, sub_self, norm_zero, mul_zero]
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)
    · have hzb_pos : 0 < ‖z - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzb)
      simp only [mem_preimage, twoPointMobius_coe_of_ne hab hzb, mem_image, OnePoint.coe_eq_coe,
        exists_eq_right, Metric.mem_sphere, dist_zero_right, norm_div, Set.mem_ofPred_eq,
        div_eq_iff hzb_pos.ne']
      exact norm_sub_eq_mul_norm_sub_iff_apollonius hab hr

/-- **Planar Apollonius circle pullback ($1 < r$)**: the finite-plane trace of
$M_{a,b}^{-1}(S(0, r))$ ($a \ne b$, $1 < r$). -/
theorem preimage_coe_twoPointMobius_sphere_of_one_lt {a b : ℂ} (hab : a ≠ b) {r : ℝ} (hr : 1 < r) :
    ((↑) : ℂ → OnePoint ℂ) ⁻¹'
        ((twoPointMobius hab) ⁻¹' (OnePoint.some '' Metric.sphere (0 : ℂ) r)) =
      {z : ℂ | ‖z - ((r ^ 2 : ℂ) * b - a) / ((r ^ 2 : ℂ) - 1)‖ =
        r * ‖a - b‖ / (r ^ 2 - 1)} := by
  rw [preimage_twoPointMobius_sphere_of_one_lt hab hr]
  exact OnePoint.coe_injective.preimage_image _

/-- **Interior Apollonius disk around $b$ ($1 < r$)**: under $M_{a,b}$ ($a \ne b$), a finite point
$z \in \mathbb{C}$ (including $z = b$) maps into the exterior
$\widehat{\mathbb{C}} \setminus \overline{B(0, r)}$ if and only if $z$ lies strictly inside the
Apollonius disk around $b$. -/
theorem twoPointMobius_coe_mem_compl_closedBall_iff_of_one_lt {a b z : ℂ} (hab : a ≠ b) {r : ℝ}
    (hr : 1 < r) :
    twoPointMobius hab (z : OnePoint ℂ) ∈ (OnePoint.some '' Metric.closedBall (0 : ℂ) r)ᶜ ↔
      ‖z - ((r ^ 2 : ℂ) * b - a) / ((r ^ 2 : ℂ) - 1)‖ < r * ‖a - b‖ / (r ^ 2 - 1) := by
  have hr2_pos : 0 < r ^ 2 - 1 := by nlinarith
  have hab_pos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hR_nonneg : 0 ≤ r * ‖a - b‖ / (r ^ 2 - 1) := by positivity
  have hlt_iff : r * ‖z - b‖ < ‖z - a‖ ↔
      ‖z - ((r ^ 2 : ℂ) * b - a) / ((r ^ 2 : ℂ) - 1)‖ < r * ‖a - b‖ / (r ^ 2 - 1) := by
    rw [← sq_lt_sq₀ (by positivity) (norm_nonneg _),
      ← sq_lt_sq₀ (norm_nonneg _) hR_nonneg, mul_pow]
    have hid := norm_sub_sq_sub_mul_norm_sub_sq_apollonius hr a b z
    constructor
    · intro hsq
      nlinarith [show 0 < -(r ^ 2 - 1) *
          (‖z - ((r ^ 2 : ℂ) * b - a) / ((r ^ 2 : ℂ) - 1)‖ ^ 2 -
            (r * ‖a - b‖ / (r ^ 2 - 1)) ^ 2) by linarith]
    · intro hsq
      nlinarith
  rw [← hlt_iff]
  by_cases hzb : z = b
  · subst hzb
    simp only [twoPointMobius_self_right, mem_compl_iff, mem_image, OnePoint.coe_ne_infty,
      and_false, exists_false, not_false_eq_true, sub_self, norm_zero, mul_zero, true_iff]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  · have hzb_pos : 0 < ‖z - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzb)
    simp only [twoPointMobius_coe_of_ne hab hzb, mem_compl_iff, mem_image, OnePoint.coe_eq_coe,
      exists_eq_right, Metric.mem_closedBall, dist_zero_right, norm_div, not_le]
    exact lt_div_iff₀ hzb_pos

/-- **Exterior of the closed Apollonius disk ($1 < r$)**: under $M_{a,b}$ ($a \ne b$), a finite
point $z \in \mathbb{C}$ maps into $B(0, r)$ if and only if $z$ lies strictly outside the closed
Apollonius disk around $b$. -/
theorem twoPointMobius_coe_mem_ball_iff_of_one_lt {a b z : ℂ} (hab : a ≠ b) {r : ℝ} (hr : 1 < r) :
    twoPointMobius hab (z : OnePoint ℂ) ∈ OnePoint.some '' Metric.ball (0 : ℂ) r ↔
      r * ‖a - b‖ / (r ^ 2 - 1) < ‖z - ((r ^ 2 : ℂ) * b - a) / ((r ^ 2 : ℂ) - 1)‖ := by
  have hr2_pos : 0 < r ^ 2 - 1 := by nlinarith
  have hab_pos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hR_nonneg : 0 ≤ r * ‖a - b‖ / (r ^ 2 - 1) := by positivity
  have hlt_iff : ‖z - a‖ < r * ‖z - b‖ ↔
      r * ‖a - b‖ / (r ^ 2 - 1) < ‖z - ((r ^ 2 : ℂ) * b - a) / ((r ^ 2 : ℂ) - 1)‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity),
      ← sq_lt_sq₀ hR_nonneg (norm_nonneg _), mul_pow]
    have hid := norm_sub_sq_sub_mul_norm_sub_sq_apollonius hr a b z
    constructor
    · intro hsq
      nlinarith [show -(r ^ 2 - 1) *
          (‖z - ((r ^ 2 : ℂ) * b - a) / ((r ^ 2 : ℂ) - 1)‖ ^ 2 -
            (r * ‖a - b‖ / (r ^ 2 - 1)) ^ 2) < 0 by linarith]
    · intro hsq
      nlinarith
  rw [← hlt_iff]
  by_cases hzb : z = b
  · subst hzb
    simp only [twoPointMobius_self_right, mem_image, OnePoint.coe_ne_infty, and_false,
      exists_false, sub_self, norm_zero, mul_zero, false_iff, not_lt]
    exact norm_nonneg _
  · have hzb_pos : 0 < ‖z - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzb)
    simp only [twoPointMobius_coe_of_ne hab hzb, mem_image, OnePoint.coe_eq_coe, exists_eq_right,
      Metric.mem_ball, dist_zero_right, norm_div]
    exact div_lt_iff₀ hzb_pos

/-- For $a \ne b$ and $1 < r$, $M_{a,b}(\infty) = 1$ lies in the open disk $B(0, r)$. -/
theorem twoPointMobius_infty_mem_ball_of_one_lt {a b : ℂ} (hab : a ≠ b) {r : ℝ} (hr : 1 < r) :
    twoPointMobius hab ∞ ∈ OnePoint.some '' Metric.ball (0 : ℂ) r := by
  rw [twoPointMobius_infty]
  exact ⟨1, by simpa [Metric.mem_ball, dist_zero_right] using hr, rfl⟩

end ApolloniusPullback

/-! ### Concrete Positive and Negative Benchmark Witnesses -/

section Witnesses

/-- Concrete positive and negative witnesses for bisector ($r = 1$) and Apollonius ($r = 2$)
pullbacks under $M_{1,-1}(z) = \frac{z - 1}{z + 1}$:
* at $r = 1$, $\mathrm{i}$ and $\infty$ lie in the preimage of $S^1$, whereas $1$ does not;
* at $r = 2$, $-3$ lies on the Apollonius circle $\{z \mid \lVert z + 5/3 \rVert = 4/3\}$, whereas
  $0$ and $\infty$ do not, $-1$ lies in the interior Apollonius disk, and $1$ lies in its
  exterior. -/
theorem exists_mem_and_not_mem_twoPointMobius_apollonius :
    (_root_.Complex.I : OnePoint ℂ) ∈
        (twoPointMobius (by norm_num : (1 : ℂ) ≠ -1)) ⁻¹'
          (OnePoint.some '' Metric.sphere (0 : ℂ) 1) ∧
      (∞ : OnePoint ℂ) ∈
        (twoPointMobius (by norm_num : (1 : ℂ) ≠ -1)) ⁻¹'
          (OnePoint.some '' Metric.sphere (0 : ℂ) 1) ∧
      ((1 : ℂ) : OnePoint ℂ) ∉
        (twoPointMobius (by norm_num : (1 : ℂ) ≠ -1)) ⁻¹'
          (OnePoint.some '' Metric.sphere (0 : ℂ) 1) ∧
      ((-3 : ℂ) : OnePoint ℂ) ∈
        (twoPointMobius (by norm_num : (1 : ℂ) ≠ -1)) ⁻¹'
          (OnePoint.some '' Metric.sphere (0 : ℂ) 2) ∧
      ((0 : ℂ) : OnePoint ℂ) ∉
        (twoPointMobius (by norm_num : (1 : ℂ) ≠ -1)) ⁻¹'
          (OnePoint.some '' Metric.sphere (0 : ℂ) 2) ∧
      (∞ : OnePoint ℂ) ∉
        (twoPointMobius (by norm_num : (1 : ℂ) ≠ -1)) ⁻¹'
          (OnePoint.some '' Metric.sphere (0 : ℂ) 2) ∧
      twoPointMobius (by norm_num : (1 : ℂ) ≠ -1) ((-1 : ℂ) : OnePoint ℂ) ∈
        (OnePoint.some '' Metric.closedBall (0 : ℂ) 2)ᶜ ∧
      twoPointMobius (by norm_num : (1 : ℂ) ≠ -1) ((1 : ℂ) : OnePoint ℂ) ∈
        OnePoint.some '' Metric.ball (0 : ℂ) 2 := by
  have hab : (1 : ℂ) ≠ -1 := by norm_num
  have hr : (1 : ℝ) < 2 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change _root_.Complex.I ∈ ((↑) : ℂ → OnePoint ℂ) ⁻¹'
      ((twoPointMobius hab) ⁻¹' (OnePoint.some '' Metric.sphere (0 : ℂ) 1))
    rw [preimage_coe_twoPointMobius_unitSphere hab, setOf_norm_sub_one_eq_norm_sub_neg_one]
    simp
  · rw [preimage_twoPointMobius_unitSphere hab]
    exact Or.inr rfl
  · change (1 : ℂ) ∉ ((↑) : ℂ → OnePoint ℂ) ⁻¹'
      ((twoPointMobius hab) ⁻¹' (OnePoint.some '' Metric.sphere (0 : ℂ) 1))
    rw [preimage_coe_twoPointMobius_unitSphere hab, setOf_norm_sub_one_eq_norm_sub_neg_one]
    norm_num
  · change (-3 : ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) ⁻¹'
      ((twoPointMobius hab) ⁻¹' (OnePoint.some '' Metric.sphere (0 : ℂ) 2))
    rw [preimage_coe_twoPointMobius_sphere_of_one_lt hab hr, Set.mem_ofPred_eq]
    have h1 : (-3 : ℂ) - (((2 : ℝ) ^ 2 : ℂ) * (-1 : ℂ) - 1) / (((2 : ℝ) ^ 2 : ℂ) - 1) =
        ((-4 / 3 : ℝ) : ℂ) := by push_cast; norm_num
    have h2 : (1 : ℂ) - (-1 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h1, h2, _root_.Complex.norm_real, _root_.Complex.norm_real]
    norm_num
  · change (0 : ℂ) ∉ ((↑) : ℂ → OnePoint ℂ) ⁻¹'
      ((twoPointMobius hab) ⁻¹' (OnePoint.some '' Metric.sphere (0 : ℂ) 2))
    rw [preimage_coe_twoPointMobius_sphere_of_one_lt hab hr, Set.mem_ofPred_eq]
    have h1 : (0 : ℂ) - (((2 : ℝ) ^ 2 : ℂ) * (-1 : ℂ) - 1) / (((2 : ℝ) ^ 2 : ℂ) - 1) =
        ((5 / 3 : ℝ) : ℂ) := by push_cast; norm_num
    have h2 : (1 : ℂ) - (-1 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h1, h2, _root_.Complex.norm_real, _root_.Complex.norm_real]
    norm_num
  · rw [preimage_twoPointMobius_sphere_of_one_lt hab hr]
    rintro ⟨z, _, hz⟩
    exact OnePoint.coe_ne_infty z hz
  · rw [twoPointMobius_self_right]
    rintro ⟨z, _, hz⟩
    exact OnePoint.coe_ne_infty z hz
  · rw [twoPointMobius_self_left]
    exact ⟨0, Metric.mem_ball_self (by norm_num), rfl⟩

end Witnesses

end PaperLib.Complex

namespace PaperLib.Dynamics

open _root_.Dynamics
open scoped OnePoint

section Witnesses

/-- Concrete positive and negative witnesses for `PaperLib.Dynamics.scaledSqSphere (-1 / 2)` and
`Dynamics.juliaSet (fun z : ℂ ↦ (-1 / 2) * z ^ 2)` (corresponding to $R_{2,1}(z) = -z^2 / 2$ with
invariant circle radius $2$): $2$ lies in both spherical and planar Julia sets, whereas $1$, $3$,
and $\infty$ lie in the Fatou set. -/
theorem exists_mem_and_not_mem_scaledSqSphere_juliaSet :
    ((2 : ℂ) : OnePoint ℂ) ∈ sphereJuliaSet ∅ (scaledSqSphere (-1 / 2)) ∧
      (2 : ℂ) ∈ juliaSet (fun z : ℂ ↦ (-1 / 2 : ℂ) * z ^ 2) ∧
      (1 : ℂ) ∉ juliaSet (fun z : ℂ ↦ (-1 / 2 : ℂ) * z ^ 2) ∧
      (3 : ℂ) ∉ juliaSet (fun z : ℂ ↦ (-1 / 2 : ℂ) * z ^ 2) ∧
      (∞ : OnePoint ℂ) ∈ sphereFatouSet ∅ (scaledSqSphere (-1 / 2)) := by
  have hc : (-1 / 2 : ℂ) ≠ 0 := by norm_num
  have hnorm : ‖(-1 / 2 : ℂ)‖⁻¹ = 2 := by
    have h : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h, _root_.Complex.norm_real, Real.norm_eq_abs]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sphereJuliaSet_scaledSqSphere hc, hnorm]
    refine ⟨2, ?_, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right, _root_.Complex.norm_ofNat]
  · rw [juliaSet_mul_sq hc, hnorm, Metric.mem_sphere, dist_zero_right, _root_.Complex.norm_ofNat]
  · rw [juliaSet_mul_sq hc, hnorm, Metric.mem_sphere, dist_zero_right, norm_one]
    norm_num
  · rw [juliaSet_mul_sq hc, hnorm, Metric.mem_sphere, dist_zero_right]
    have h3 : ‖(3 : ℂ)‖ = 3 := by simp
    rw [h3]
    norm_num
  · rw [sphereFatouSet_scaledSqSphere hc]
    exact Or.inr fun ⟨z, _, hz⟩ ↦ OnePoint.coe_ne_infty z hz

end Witnesses

end PaperLib.Dynamics
