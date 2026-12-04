module

public import PaperLib.Geometry.Contact.Submanifold
public import PaperLib.Geometry.Symplectic.ProductFibration
public import PaperLib.Geometry.SymplecticContact.GirouxOpenBook
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
public import TauCeti.Geometry.Contact.Sphere
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.IsManifold.Pi

import PaperLib.Geometry.Symplectic.Cohomology
import PaperLib.Geometry.Contact.OpenBookSection
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Torus
import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Symplectic.Manifold.TwoForm

/-!
# The Hopf Open Book, Empty-Binding Obstructions, and Giroux Existence in Dimension Three

Specializes open book decompositions and Giroux compatibility
(`PaperLib.Geometry.SymplecticContact.GirouxOpenBook`) to three-dimensional contact manifolds
and proves Giroux's three-dimensional open book existence theorem unconditionally under standard
Lean axioms:

1. **The Hopf open book on `(S³, α_std)` (`Contact.hopfStdForm`, `Contact.hopfBinding`,
   `Contact.hopfPageProj`, `Contact.hopfCollar`)**: explicit construction of the Hopf open book on
   `sphere (0 : EuclideanSpace ℂ (Fin 2)) 1` and unconditional verification of
   `Contact.isOpenBookDecomposition_hopf` and `Contact.isGirouxCompatible_hopf` under standard Lean
   axioms.
2. **Closed-torus exact-page obstructions (`Contact.not_isSymplectic_mextDeriv_addCircleProd`,
   `Contact.not_isSymplectic_mextDeriv_torus`, `Contact.not_isSymplectic_mextDeriv_circleProd`,
   `Contact.not_pageSymplectic_closed_fiber_prod`,
   `Contact.not_reeb_transverse_closed_fiber_torus`)**: exact two-forms on closed two-dimensional
   manifolds cannot be symplectic, obstructing empty-binding Giroux-compatible open books over the
   two-torus.
3. **Giroux three-dimensional open book existence
   (`Contact.giroux_exists_compatible_openBook_three_dim`)**: every closed connected cooriented
   contact three-manifold admits a conformally rescaled contact form `g • α` supported by a
   Giroux-compatible open book, yielding codimension-two contact bindings
   (`Contact.exists_contactSubmanifold_codim_two_of_three_dim`) and symplectic page foliations
   (`Contact.exists_conformal_openBook_symplectic_pages_three_dim`).

## Main declarations

- `Contact.hopfStdForm`, `Contact.hopfBinding`, `Contact.hopfPageProj`, `Contact.hopfCollar`,
  `Contact.isSmoothEmbedding_hopfBinding`, `Contact.isContactForm_mpullback_hopfBinding`,
  `Contact.isOpenBookCollar_hopfCollar`, `Contact.isOpenBookDecomposition_hopf`,
  `Contact.isGirouxCompatible_hopf`.
- `Contact.not_isSymplectic_mextDeriv_addCircleProd`, `Contact.not_isSymplectic_mextDeriv_torus`,
  `Contact.not_isSymplectic_mextDeriv_circleProd`,
  `Contact.not_pageSymplectic_closed_fiber_prod`,
  `Contact.not_reeb_transverse_closed_fiber_torus`.
- `Contact.giroux_exists_compatible_openBook_three_dim`,
  `Contact.exists_contactSubmanifold_codim_two_of_three_dim`,
  `Contact.exists_conformal_openBook_symplectic_pages_three_dim`.

## References

* E. Giroux, *Géométrie de contact : de la dimension trois vers les dimensions supérieures*,
  Proceedings of the International Congress of Mathematicians (Beijing, 2002), Vol. II, Higher
  Education Press, 2002, pp. 405–414, Theorem 3.
* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics
  **109**, Cambridge University Press, 2008, Sections 4.4.2 and 7.3.
* J. B. Etnyre, *Lectures on open book decompositions and contact structures*, Clay Mathematics
  Proceedings **5**, Amer. Math. Soc., 2006, pp. 103–141.
-/

public section

noncomputable section

open Filter Function Manifold Metric Module Set TauCeti TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Manifold

namespace Contact

attribute [local instance] finrank_real_complex_fact'

/-! ### 1. The Hopf Open Book on `(S³, α_std)` -/

section HopfOpenBook

/-- The standard contact one-form $\alpha_{\mathrm{std}}$ on the unit three-sphere
$\mathbb{S}^3 \subset \mathbb{C}^2$ induced by the standard complex symplectic form
$\omega_0(u, v) = \mathrm{Im}\langle u, v \rangle_{\mathbb{C}}$. -/
@[expose] def hopfStdForm :
    SmoothForm (𝓡 3) (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) ℝ 1 :=
  (stdComplexEuclideanSymplecticForm 2).sphereContactForm 3

private def hopfLinearIsometry : ℂ →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toLinearMap :=
    { toFun z := WithLp.toLp 2 ![z, (0 : ℂ)]
      map_add' x y := by ext i; fin_cases i <;> simp
      map_smul' r x := by ext i; fin_cases i <;> simp }
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 ![x, (0 : ℂ)]‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    have h1 : 0 ≤ ‖WithLp.toLp 2 ![x, (0 : ℂ)]‖ := norm_nonneg _
    have h2 : 0 ≤ ‖x‖ := norm_nonneg _
    change ‖WithLp.toLp 2 ![x, (0 : ℂ)]‖ = ‖x‖
    nlinarith

/-- The **Hopf binding embedding** $i_B \colon \mathbb{S}^1 \hookrightarrow \mathbb{S}^3$,
$b \mapsto (b, 0)$. -/
@[expose] def hopfBinding (b : Circle) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ![(b : ℂ), (0 : ℂ)], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖WithLp.toLp 2 ![(b : ℂ), (0 : ℂ)]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    have hnn : 0 ≤ ‖WithLp.toLp 2 ![(b : ℂ), (0 : ℂ)]‖ := norm_nonneg _
    nlinarith⟩

/-- Unapplied defining equation for `Contact.hopfBinding`. -/
theorem hopfBinding_def :
    hopfBinding = fun b : Circle ↦
      ⟨WithLp.toLp 2 ![(b : ℂ), (0 : ℂ)], by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖WithLp.toLp 2 ![(b : ℂ), (0 : ℂ)]‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
        have hnn : 0 ≤ ‖WithLp.toLp 2 ![(b : ℂ), (0 : ℂ)]‖ := norm_nonneg _
        nlinarith⟩ := rfl

/-- Ambient coordinates of `Contact.hopfBinding b`. -/
@[simp, grind =]
theorem hopfBinding_apply (b : Circle) :
    (hopfBinding b : EuclideanSpace ℂ (Fin 2)) = WithLp.toLp 2 ![(b : ℂ), (0 : ℂ)] := rfl

private lemma norm_sq_add_norm_sq_of_mem_sphere (z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ‖(z : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 + ‖(z : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2 = 1 := by
  have h1 : ‖(z : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
    rw [norm_eq_of_mem_sphere, one_pow]
  rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1

/-- The image of `Contact.hopfBinding` is $\{z \in \mathbb{S}^3 \mid z_1 = 0\}$. -/
theorem mem_range_hopfBinding_iff (z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    z ∈ Set.range hopfBinding ↔ (z : EuclideanSpace ℂ (Fin 2)) 1 = 0 := by
  constructor
  · rintro ⟨b, rfl⟩; simp
  · intro hz1
    have hsq := norm_sq_add_norm_sq_of_mem_sphere z
    rw [hz1, norm_zero] at hsq
    have hn : ‖(z : EuclideanSpace ℂ (Fin 2)) 0‖ = 1 := by
      have hnn : 0 ≤ ‖(z : EuclideanSpace ℂ (Fin 2)) 0‖ := norm_nonneg _
      nlinarith
    have hmem : (z : EuclideanSpace ℂ (Fin 2)) 0 ∈ Submonoid.unitSphere ℂ :=
      SetLike.mem_coe.mp ((Submonoid.coe_unitSphere ℂ).symm ▸ mem_sphere_zero_iff_norm.mpr hn)
    let b : Circle := ⟨(z : EuclideanSpace ℂ (Fin 2)) 0, hmem⟩
    refine ⟨b, ?_⟩
    apply Subtype.ext
    rw [hopfBinding_apply]
    ext i
    fin_cases i <;> simp [b, hz1]

/-- The **Hopf page projection** $\pi \colon \mathbb{S}^3 \to \mathbb{S}^1$, given away from the
binding ($z_1 \ne 0$) by $\pi(z_0, z_1) = z_1 / \lVert z_1 \rVert$ and extended by $1$ on $z_1 = 0$.
-/
@[expose] def hopfPageProj (z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : Circle :=
  if hz : (z : EuclideanSpace ℂ (Fin 2)) 1 = 0 then 1
  else ⟨(z : EuclideanSpace ℂ (Fin 2)) 1 / ‖(z : EuclideanSpace ℂ (Fin 2)) 1‖, by
    change _ ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]⟩

/-- Unapplied defining equation for `Contact.hopfPageProj`. -/
theorem hopfPageProj_def :
    hopfPageProj = fun z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
      if hz : (z : EuclideanSpace ℂ (Fin 2)) 1 = 0 then (1 : Circle)
      else ⟨(z : EuclideanSpace ℂ (Fin 2)) 1 / ‖(z : EuclideanSpace ℂ (Fin 2)) 1‖, by
        change _ ∈ sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]⟩ := rfl

/-- Evaluation of `Contact.hopfPageProj` off the Hopf binding. -/
@[simp, grind =]
theorem hopfPageProj_apply {z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hz : (z : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0) :
    (hopfPageProj z : ℂ) =
      (z : EuclideanSpace ℂ (Fin 2)) 1 / ‖(z : EuclideanSpace ℂ (Fin 2)) 1‖ := by
  simp [hopfPageProj, hz]

private lemma contMDiff_e0_e1_toLp :
    ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞
      (fun q : ℂ × ℂ ↦ WithLp.toLp 2 ![q.1, q.2]) := by
  let L : (ℂ × ℂ) →ₗ[ℝ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun q ↦ WithLp.toLp 2 ![q.1, q.2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
  exact L.toContinuousLinearMap.contDiff.contMDiff.comp
    ((contMDiff_fst (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)) (M := ℂ) (N := ℂ)).prodMk_space
      contMDiff_snd)

private def hopfCollarToFun (p : Circle × ℂ) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  if hw : ‖p.2‖ < 1 then
    ⟨WithLp.toLp 2 ![(Real.sqrt (1 - ‖p.2‖ ^ 2) : ℂ) * (p.1 : ℂ), p.2], by
      rw [mem_sphere_zero_iff_norm]
      have h1 : 0 ≤ 1 - ‖p.2‖ ^ 2 := by have := norm_nonneg p.2; nlinarith
      have hsq : ‖WithLp.toLp 2 ![(Real.sqrt (1 - ‖p.2‖ ^ 2) : ℂ) * (p.1 : ℂ), p.2]‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h1]
      have hnn : 0 ≤ ‖WithLp.toLp 2
          ![(Real.sqrt (1 - ‖p.2‖ ^ 2) : ℂ) * (p.1 : ℂ), p.2]‖ := norm_nonneg _
      nlinarith⟩
  else hopfBinding p.1

private def hopfCollarInvFun (z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : Circle × ℂ :=
  if hz : (z : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 then
    (⟨(z : EuclideanSpace ℂ (Fin 2)) 0 / ‖(z : EuclideanSpace ℂ (Fin 2)) 0‖, by
        change _ ∈ sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]⟩,
      (z : EuclideanSpace ℂ (Fin 2)) 1)
  else (1, 0)

/-- The **Hopf binding collar** $\psi \colon \mathbb{S}^1 \times D^2_1(0) \xrightarrow{\sim}
\{z \in \mathbb{S}^3 \mid z_0 \ne 0\}$, $\psi(b, w) = (\sqrt{1 - \lVert w \rVert^2}\,b,\; w)$. -/
def hopfCollar :
    PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3)
      (Circle × ℂ) (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) ∞ where
  toFun := hopfCollarToFun
  invFun := hopfCollarInvFun
  source := Set.univ ×ˢ Metric.ball (0 : ℂ) 1
  target := {z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
    (z : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0}
  map_source' p hp := by
    obtain ⟨_, hw⟩ := hp
    rw [Metric.mem_ball, dist_zero_right] at hw
    change (hopfCollarToFun p : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0
    rw [hopfCollarToFun, dite_eq_left hw, PiLp.toLp_apply, Matrix.cons_val_zero, mul_ne_zero_iff]
    refine ⟨?_, Circle.coe_ne_zero p.1⟩
    rw [Complex.ofReal_ne_zero]
    exact ne_of_gt (Real.sqrt_pos.mpr (by have := norm_nonneg p.2; nlinarith))
  map_target' z hz := by
    change (z : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 at hz
    rw [hopfCollarInvFun, dite_eq_left hz]
    refine ⟨mem_univ _, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hsq := norm_sq_add_norm_sq_of_mem_sphere z
    have hpos : 0 < ‖(z : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    have hnn : 0 ≤ ‖(z : EuclideanSpace ℂ (Fin 2)) 1‖ := norm_nonneg _
    nlinarith
  left_inv' p hp := by
    obtain ⟨_, hw⟩ := hp
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hs : 0 < Real.sqrt (1 - ‖p.2‖ ^ 2) :=
      Real.sqrt_pos.mpr (by have := norm_nonneg p.2; nlinarith)
    have hz' : (Real.sqrt (1 - ‖p.2‖ ^ 2) : ℂ) * (p.1 : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') (Circle.coe_ne_zero p.1)
    change hopfCollarInvFun (hopfCollarToFun p) = p
    have h0 : (hopfCollarToFun p : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 := by
      rw [hopfCollarToFun, dite_eq_left hw, PiLp.toLp_apply, Matrix.cons_val_zero]
      exact hz'
    rw [hopfCollarInvFun, dite_eq_left h0]
    refine Prod.ext (Circle.ext ?_) ?_
    · change (hopfCollarToFun p : EuclideanSpace ℂ (Fin 2)) 0 /
          ‖(hopfCollarToFun p : EuclideanSpace ℂ (Fin 2)) 0‖ = (p.1 : ℂ)
      rw [hopfCollarToFun, dite_eq_left hw, PiLp.toLp_apply, Matrix.cons_val_zero]
      have hn : ‖(Real.sqrt (1 - ‖p.2‖ ^ 2) : ℂ) * (p.1 : ℂ)‖ = Real.sqrt (1 - ‖p.2‖ ^ 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, Circle.norm_coe, mul_one]
      rw [hn, mul_comm]
      exact mul_div_cancel_right₀ (p.1 : ℂ) (Complex.ofReal_ne_zero.mpr hs.ne')
    · change (hopfCollarToFun p : EuclideanSpace ℂ (Fin 2)) 1 = p.2
      rw [hopfCollarToFun, dite_eq_left hw, PiLp.toLp_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
  right_inv' z hz := by
    change (z : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 at hz
    have hsq := norm_sq_add_norm_sq_of_mem_sphere z
    have hpos : 0 < ‖(z : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    have hnn : 0 ≤ ‖(z : EuclideanSpace ℂ (Fin 2)) 1‖ := norm_nonneg _
    have hw : ‖(z : EuclideanSpace ℂ (Fin 2)) 1‖ < 1 := by nlinarith
    change hopfCollarToFun (hopfCollarInvFun z) = z
    rw [hopfCollarInvFun, dite_eq_left hz, hopfCollarToFun, dite_eq_left hw]
    apply Subtype.ext; ext i; fin_cases i
    · have hs : Real.sqrt (1 - ‖(z : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2) =
          ‖(z : EuclideanSpace ℂ (Fin 2)) 0‖ := by
        rw [show 1 - ‖(z : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2 =
            ‖(z : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 by linarith,
          Real.sqrt_sq (norm_nonneg _)]
      simp [hs, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
    · simp
  open_source := isOpen_univ.prod Metric.isOpen_ball
  open_target := by
    have hcont : Continuous (fun z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
        (z : EuclideanSpace ℂ (Fin 2)) 0) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).restrictScalars ℝ).continuous.comp
        continuous_subtype_val
    exact isOpen_compl_singleton.preimage hcont
  contMDiffOn_toFun := by
    let Usrc : Opens (Circle × ℂ) :=
      ⟨Set.univ ×ˢ Metric.ball (0 : ℂ) 1, isOpen_univ.prod Metric.isOpen_ball⟩
    have hp1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : Usrc ↦ (p.1.1 : ℂ)) :=
      contMDiff_coe_sphere.comp (contMDiff_fst.comp contMDiff_subtype_val)
    have hp2 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : Usrc ↦ p.1.2) :=
      contMDiff_snd.comp contMDiff_subtype_val
    have hrad_sub : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
        (fun p : Usrc ↦ 1 - ‖p.1.2‖ ^ 2) :=
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).of_le le_top).contMDiff.comp hp2
    have hsqrt_on : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.sqrt ({(0 : ℝ)}ᶜ) :=
      (contDiffOn_id.sqrt fun _ hx ↦ hx).contMDiffOn
    have hsqrt : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
        (fun p : Usrc ↦ Real.sqrt (1 - ‖p.1.2‖ ^ 2)) := by
      refine hsqrt_on.comp_contMDiff hrad_sub fun p ↦ ?_
      have hw : ‖p.1.2‖ < 1 := by simpa [Usrc, Metric.mem_ball, dist_zero_right] using p.2.2
      have hnn := norm_nonneg p.1.2
      simp only [mem_compl_iff, mem_singleton_iff]
      nlinarith
    have hmul : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : Usrc ↦ (Real.sqrt (1 - ‖p.1.2‖ ^ 2) : ℂ) * (p.1.1 : ℂ)) :=
      (contDiff_mul (𝕜 := ℝ)).contMDiff.comp
        ((Complex.ofRealCLM.contDiff.contMDiff.comp hsqrt).prodMk_space hp1)
    have hvec : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞
        (fun p : Usrc ↦
          WithLp.toLp 2 ![(Real.sqrt (1 - ‖p.1.2‖ ^ 2) : ℂ) * (p.1.1 : ℂ), p.1.2]) :=
      contMDiff_e0_e1_toLp.comp (hmul.prodMk hp2)
    have hmem : ∀ p : Usrc,
        WithLp.toLp 2 ![(Real.sqrt (1 - ‖p.1.2‖ ^ 2) : ℂ) * (p.1.1 : ℂ), p.1.2] ∈
          sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
      intro p
      have hw : ‖p.1.2‖ < 1 := by simpa [Usrc, Metric.mem_ball, dist_zero_right] using p.2.2
      have h1 : 0 ≤ 1 - ‖p.1.2‖ ^ 2 := by have := norm_nonneg p.1.2; nlinarith
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖WithLp.toLp 2
          ![(Real.sqrt (1 - ‖p.1.2‖ ^ 2) : ℂ) * (p.1.1 : ℂ), p.1.2]‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h1]
      have hnn : 0 ≤ ‖WithLp.toLp 2
          ![(Real.sqrt (1 - ‖p.1.2‖ ^ 2) : ℂ) * (p.1.1 : ℂ), p.1.2]‖ := norm_nonneg _
      nlinarith
    have hsphere : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
        (Set.codRestrict _ (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) hmem) :=
      hvec.codRestrict_sphere hmem
    have heq : (fun p : Usrc ↦ hopfCollarToFun (p : Circle × ℂ)) =
        Set.codRestrict _ (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) hmem := by
      funext p
      have hw : ‖(p : Circle × ℂ).2‖ < 1 := by
        simpa [Usrc, Metric.mem_ball, dist_zero_right] using p.2.2
      apply Subtype.ext
      rw [hopfCollarToFun, dite_eq_left hw]
      rfl
    have hsub : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
        (fun p : Usrc ↦ hopfCollarToFun (p : Circle × ℂ)) :=
      heq ▸ hsphere
    intro p hp
    exact (contMDiffAt_subtype_iff.mp (hsub ⟨p, hp⟩)).contMDiffWithinAt
  contMDiffOn_invFun := by
    have hcont : Continuous (fun z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
        (z : EuclideanSpace ℂ (Fin 2)) 0) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).restrictScalars ℝ).continuous.comp
        continuous_subtype_val
    let Utgt : Opens (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
      ⟨{z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (z : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0},
        isOpen_compl_singleton.preimage hcont⟩
    let U0 : Opens ℂ := ⟨({(0 : ℂ)}ᶜ), isOpen_compl_singleton⟩
    have hz0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞
        (fun z : Utgt ↦ (z.1 : EuclideanSpace ℂ (Fin 2)) 0) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).restrictScalars ℝ).contDiff.contMDiff.comp
        (contMDiff_coe_sphere.comp contMDiff_subtype_val)
    have hz1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞
        (fun z : Utgt ↦ ((z.1 : EuclideanSpace ℂ (Fin 2)) 1 : ℂ)) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).restrictScalars ℝ).contDiff.contMDiff.comp
        (contMDiff_coe_sphere.comp contMDiff_subtype_val)
    let g0 : Utgt → U0 := fun z ↦ ⟨(z.1 : EuclideanSpace ℂ (Fin 2)) 0, z.2⟩
    have hg0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g0 :=
      (ContMDiff.subtypeVal_comp_iff U0 g0).mp hz0
    have hg1 : ContMDiff (𝓡 3) (𝓡 1) ∞
        (fun z : Utgt ↦ (⟨NormedSpace.normalize ((z.1 : EuclideanSpace ℂ (Fin 2)) 0),
          (mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize_eq_one_iff.2 z.2) :
            _ ∈ sphere (0 : ℂ) 1)⟩ : sphere (0 : ℂ) 1)) :=
      (TauCeti.contMDiff_normalize_compl_zero.comp hg0).codRestrict_sphere _
    have heq : (fun z : Utgt ↦ hopfCollarInvFun (z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) =
        fun z : Utgt ↦
          ((⟨NormedSpace.normalize ((z.1 : EuclideanSpace ℂ (Fin 2)) 0),
            (mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize_eq_one_iff.2 z.2) :
              _ ∈ sphere (0 : ℂ) 1)⟩ : Circle),
            ((z.1 : EuclideanSpace ℂ (Fin 2)) 1 : ℂ)) := by
      funext z
      have hz : (z.1 : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 := z.2
      change hopfCollarInvFun z.1 = _
      rw [hopfCollarInvFun, dite_eq_left hz]
      refine Prod.ext (Circle.ext ?_) rfl
      simp [NormedSpace.normalize, Complex.real_smul, div_eq_inv_mul]
    have hsub : ContMDiff (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
        (fun z : Utgt ↦ hopfCollarInvFun (z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) :=
      heq ▸ hg1.prodMk hz1
    intro z hz
    exact (contMDiffAt_subtype_iff.mp (hsub ⟨z, hz⟩)).contMDiffWithinAt

/-- Defining data characterization of `Contact.hopfCollar`. -/
theorem hopfCollar_def :
    hopfCollar.source = Set.univ ×ˢ Metric.ball (0 : ℂ) 1 ∧
      hopfCollar.target =
        {z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (z : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0} ∧
      (∀ p : Circle × ℂ, ‖p.2‖ < 1 →
        (hopfCollar p : EuclideanSpace ℂ (Fin 2)) =
          WithLp.toLp 2 ![(Real.sqrt (1 - ‖p.2‖ ^ 2) : ℂ) * (p.1 : ℂ), p.2]) ∧
      (∀ z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        (z : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 →
          ((hopfCollar.symm z).1 : ℂ) =
            (z : EuclideanSpace ℂ (Fin 2)) 0 / ‖(z : EuclideanSpace ℂ (Fin 2)) 0‖ ∧
          (hopfCollar.symm z).2 = (z : EuclideanSpace ℂ (Fin 2)) 1) := by
  refine ⟨rfl, rfl, fun p hp ↦ ?_, fun z hz ↦ ?_⟩
  · change (hopfCollarToFun p : EuclideanSpace ℂ (Fin 2)) = _
    rw [hopfCollarToFun, dite_eq_left hp]
  · change ((hopfCollarInvFun z).1 : ℂ) = _ ∧ (hopfCollarInvFun z).2 = _
    rw [hopfCollarInvFun, dite_eq_left hz]
    exact ⟨rfl, rfl⟩

/-- Evaluation of `Contact.hopfCollar` on the radius-1 collar `Circle × Metric.ball 0 1`. -/
@[simp, grind =]
theorem hopfCollar_apply (b : Circle) {w : ℂ} (hw : ‖w‖ < 1) :
    (hopfCollar (b, w) : EuclideanSpace ℂ (Fin 2)) =
      WithLp.toLp 2 ![(Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * (b : ℂ), w] :=
  hopfCollar_def.2.2.1 (b, w) hw

private lemma hopfBinding_eq_unitSphereMap :
    (hopfBinding : Circle → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) =
      hopfLinearIsometry.unitSphereMap := by
  funext b
  have hb : (hopfLinearIsometry.unitSphereMap b : EuclideanSpace ℂ (Fin 2)) =
      hopfLinearIsometry (b : ℂ) :=
    hopfLinearIsometry.coe_unitSphereMap_apply
      (⟨(b : ℂ), mem_sphere_zero_iff_norm.mpr (Circle.norm_coe b)⟩ : sphere (0 : ℂ) 1)
  apply Subtype.ext
  rw [hopfBinding_apply, hb]
  ext i
  fin_cases i <;> simp [hopfLinearIsometry]

/-- The **Hopf binding** $i_B \colon \mathbb{S}^1 \hookrightarrow \mathbb{S}^3$, $b \mapsto (b, 0)$,
is a smooth embedding. -/
theorem isSmoothEmbedding_hopfBinding :
    IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ hopfBinding := by
  rw [hopfBinding_eq_unitSphereMap]
  exact hopfLinearIsometry.isSmoothEmbedding_unitSphereMap

private lemma mvfderiv_coe_sphere_mfderiv_hopfBinding_eqRec {x y : Circle} (h : x = y)
    (v : TangentSpace (𝓡 1) x) :
    mvfderiv (𝓡 3) ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2))
        (hopfBinding y) (mfderiv (𝓡 1) (𝓡 3) hopfBinding y (h ▸ v)) =
      mvfderiv (𝓡 3) ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2))
        (hopfBinding x) (mfderiv (𝓡 1) (𝓡 3) hopfBinding x v) := by
  subst h; rfl

private lemma mvfderiv_coe_sphere_mfderiv_hopfBinding_curve (b : Circle) :
    mvfderiv (𝓡 3) ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2))
        (hopfBinding (b * Circle.exp 0))
        (mfderiv (𝓡 1) (𝓡 3) hopfBinding (b * Circle.exp 0)
          (Manifold.curveVelocity (𝓡 1) (fun t : ℝ ↦ b * Circle.exp t) 0)) =
      Complex.I • (hopfBinding (b * Circle.exp 0) : EuclideanSpace ℂ (Fin 2)) := by
  let γ : ℝ → Circle := fun t ↦ b * Circle.exp t
  have hγ_sm : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ γ := contMDiff_const.mul contMDiff_circleExp
  have hγ_md : MDifferentiableAt 𝓘(ℝ) (𝓡 1) γ 0 := hγ_sm.mdifferentiableAt (by simp)
  have hi_md : MDifferentiableAt (𝓡 1) (𝓡 3) hopfBinding (γ 0) :=
    isSmoothEmbedding_hopfBinding.contMDiff.mdifferentiableAt (by simp)
  have hc_md : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2))
      ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2))
      (hopfBinding (γ 0)) :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)
  have hvel1 : mfderiv (𝓡 1) (𝓡 3) hopfBinding (γ 0) (Manifold.curveVelocity (𝓡 1) γ 0) =
      Manifold.curveVelocity (𝓡 3) (hopfBinding ∘ γ) 0 := by
    simpa only [Manifold.curveVelocityWithin_univ] using
      (Manifold.curveVelocityWithin_map (s := Set.univ) hi_md uniqueDiffWithinAt_univ
        hγ_md.mdifferentiableWithinAt).symm
  have hvel2 : mvfderiv (𝓡 3)
        ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2))
        (hopfBinding (γ 0)) (Manifold.curveVelocity (𝓡 3) (hopfBinding ∘ γ) 0) =
      deriv (fun t : ℝ ↦ (hopfBinding (γ t) : EuclideanSpace ℂ (Fin 2))) 0 := by
    have hic : MDifferentiableAt 𝓘(ℝ) (𝓡 3) (hopfBinding ∘ γ) 0 :=
      (isSmoothEmbedding_hopfBinding.contMDiff.comp hγ_sm).mdifferentiableAt (by simp)
    have hmap : mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2))
          ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2))
          (hopfBinding (γ 0)) (Manifold.curveVelocity (𝓡 3) (hopfBinding ∘ γ) 0) =
        Manifold.curveVelocity 𝓘(ℝ, EuclideanSpace ℂ (Fin 2))
          (fun t : ℝ ↦ (hopfBinding (γ t) : EuclideanSpace ℂ (Fin 2))) 0 := by
      have hm := Manifold.curveVelocityWithin_map (s := Set.univ) hc_md
        uniqueDiffWithinAt_univ hic.mdifferentiableWithinAt
      rw [Manifold.curveVelocityWithin_univ, Manifold.curveVelocityWithin_univ] at hm
      exact hm.symm
    have hder : (Manifold.curveVelocity 𝓘(ℝ, EuclideanSpace ℂ (Fin 2))
          (fun t : ℝ ↦ (hopfBinding (γ t) : EuclideanSpace ℂ (Fin 2))) 0 :
          EuclideanSpace ℂ (Fin 2)) =
        deriv (fun t : ℝ ↦ (hopfBinding (γ t) : EuclideanSpace ℂ (Fin 2))) 0 :=
      Manifold.curveVelocity_eq_deriv
    exact (mvfderiv_apply_eq_mfderiv_apply _ _ _).trans (hmap.trans hder)
  change mvfderiv (𝓡 3) ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2))
      (hopfBinding (γ 0)) (mfderiv (𝓡 1) (𝓡 3) hopfBinding (γ 0)
        (Manifold.curveVelocity (𝓡 1) γ 0)) =
    Complex.I • (hopfBinding (γ 0) : EuclideanSpace ℂ (Fin 2))
  rw [hvel1, hvel2]
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), (0 : ℂ)]
  have heq : (fun t : ℝ ↦ (hopfBinding (γ t) : EuclideanSpace ℂ (Fin 2))) =
      fun t : ℝ ↦ ((b : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) • e₀ := by
    funext t; ext i; fin_cases i <;>
      simp [γ, e₀, Circle.coe_mul, Circle.coe_exp, PiLp.toLp_apply]
  rw [heq]
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
      (1 * Complex.I * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) (1 * Complex.I) 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const Complex.I)
    simpa [mul_comm] using hlin.cexp
  have hd_mul : HasDerivAt (fun t : ℝ ↦ (b : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      ((b : ℂ) * Complex.I) 0 := by
    simpa [zero_mul, Complex.exp_zero, one_mul, mul_one] using hd_exp.const_mul (b : ℂ)
  have hd_sm : HasDerivAt
      (fun t : ℝ ↦ ((b : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) • e₀)
      (((b : ℂ) * Complex.I) • e₀) 0 :=
    hd_mul.smul_const e₀
  rw [hd_sm.deriv]
  ext i; fin_cases i <;>
    simp [γ, e₀, mul_comm]

/-- The pulled-back one-form $i_B^* \alpha_{\mathrm{std}}$ is a contact form on $\mathbb{S}^1$. -/
theorem isContactForm_mpullback_hopfBinding :
    (SmoothForm.mpullback hopfBinding isSmoothEmbedding_hopfBinding.contMDiff
      hopfStdForm).IsContactForm := by
  let β := SmoothForm.mpullback hopfBinding isSmoothEmbedding_hopfBinding.contMDiff hopfStdForm
  rw [SmoothForm.isContactForm_iff]
  intro b
  have hb0 : b * Circle.exp 0 = b := by simp
  let v₀ := Manifold.curveVelocity (𝓡 1) (fun t : ℝ ↦ b * Circle.exp t) 0
  let v : TangentSpace (𝓡 1) b := hb0 ▸ v₀
  have hv_val : β.1 b ![v] = (2⁻¹ : ℝ) := by
    simp only [β, SmoothForm.mpullback_apply]
    have harg : (fun i : Fin 1 ↦ mfderiv (𝓡 1) (𝓡 3) hopfBinding b (![v] i)) =
        ![mfderiv (𝓡 1) (𝓡 3) hopfBinding b v] := by ext i; fin_cases i; rfl
    rw [harg, hopfStdForm, SymplecticForm.sphereContactForm_apply]
    dsimp only [v, v₀]
    rw [mvfderiv_coe_sphere_mfderiv_hopfBinding_eqRec hb0,
      mvfderiv_coe_sphere_mfderiv_hopfBinding_curve b, hb0,
      show ((stdComplexEuclideanSymplecticForm 2).toBilinForm
          (hopfBinding b : EuclideanSpace ℂ (Fin 2)))
          (Complex.I • (hopfBinding b : EuclideanSpace ℂ (Fin 2))) =
          realInnerC (hopfBinding b : EuclideanSpace ℂ (Fin 2))
            (hopfBinding b : EuclideanSpace ℂ (Fin 2)) from
        stdComplexEuclideanSymplecticForm_I_smul_right _ _]
    have hnorm : realInnerC (hopfBinding b : EuclideanSpace ℂ (Fin 2))
        (hopfBinding b : EuclideanSpace ℂ (Fin 2)) = 1 := by
      rw [TauCeti.realInnerC_self, norm_eq_of_mem_sphere, one_pow]
    rw [hnorm, mul_one]
  refine ⟨⟨v, by rw [hv_val]; norm_num⟩, fun u hu _ ↦ ?_⟩
  have h1 : Module.finrank ℝ (TangentSpace (𝓡 1) b) = 1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1; simp
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hz : β.1 b ![v] = 0 := by
      have hup : (![v] : Fin 1 → TangentSpace (𝓡 1) b) = 0 := by
        ext i; fin_cases i; exact h0
      change (β.1 b : (Fin 1 → TangentSpace (𝓡 1) b) → ℝ) ![v] = 0
      rw [hup, ContinuousAlternatingMap.map_zero]
    linarith [hv_val]
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' v hv_ne).mp h1 u
  have hcu : (![c • v] : Fin 1 → TangentSpace (𝓡 1) b) =
      Function.update ![v] 0 (c • v) := by ext i; fin_cases i; rfl
  have hvup : Function.update ![v] 0 v = ![v] := by ext i; fin_cases i; rfl
  have hsmul : β.1 b ![c • v] = c * β.1 b ![v] := by
    rw [hcu]
    have hm := (β.1 b).map_update_smul ![v] 0 c v
    rw [hvup] at hm
    simpa [smul_eq_mul] using hm
  change β.1 b ![c • v] = 0 at hu
  rw [hsmul, hv_val, mul_eq_zero] at hu
  rcases hu with rfl | hhalf
  · simp
  · norm_num at hhalf

/-- `Contact.hopfCollar` is a radius-$1$ open book collar for
`(Contact.hopfBinding, Contact.hopfPageProj)`. -/
theorem isOpenBookCollar_hopfCollar :
    IsOpenBookCollar (𝓡 1) (𝓡 3) hopfBinding hopfPageProj 1 hopfCollar := by
  refine ⟨one_pos, Subset.rfl, fun b ↦ ?_, fun b w hw hw0 ↦ ?_⟩
  · apply Subtype.ext
    rw [hopfCollar_apply b (by simp), hopfBinding_apply]
    simp
  · rw [Metric.mem_ball, dist_zero_right] at hw
    have h1 : (hopfCollar (b, w) : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0 := by
      rw [hopfCollar_apply b hw]; simpa [PiLp.toLp_apply]
    rw [hopfPageProj_apply h1, hopfCollar_apply b hw]
    simp

private lemma contMDiffOn_hopfPageProj :
    ContMDiffOn (𝓡 3) (𝓡 1) ∞ hopfPageProj (Set.range hopfBinding)ᶜ := by
  have hclosed : IsClosed (Set.range hopfBinding) :=
    (isCompact_range isSmoothEmbedding_hopfBinding.isEmbedding.continuous).isClosed
  let U1 : Opens (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    ⟨(Set.range hopfBinding)ᶜ, hclosed.isOpen_compl⟩
  let U0 : Opens ℂ := ⟨({(0 : ℂ)}ᶜ), isOpen_compl_singleton⟩
  have hz1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun z : U1 ↦ (z.1 : EuclideanSpace ℂ (Fin 2)) 1) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).restrictScalars ℝ).contDiff.contMDiff.comp
      (contMDiff_coe_sphere.comp contMDiff_subtype_val)
  have hz1_ne : ∀ z : U1, (z.1 : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0 := fun z ↦ by
    intro h0; exact z.2 ((mem_range_hopfBinding_iff z.1).mpr h0)
  let g0 : U1 → U0 := fun z ↦ ⟨(z.1 : EuclideanSpace ℂ (Fin 2)) 1, hz1_ne z⟩
  have hg0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g0 := (ContMDiff.subtypeVal_comp_iff U0 g0).mp hz1
  have hnorm : ContMDiff (𝓡 3) (𝓡 1) ∞
      (fun z : U1 ↦ (⟨NormedSpace.normalize ((z.1 : EuclideanSpace ℂ (Fin 2)) 1),
        (mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize_eq_one_iff.2 (hz1_ne z)) :
          _ ∈ sphere (0 : ℂ) 1)⟩ : sphere (0 : ℂ) 1)) :=
    (TauCeti.contMDiff_normalize_compl_zero.comp hg0).codRestrict_sphere _
  have heq : (fun z : U1 ↦ hopfPageProj z.1) =
      fun z : U1 ↦ (⟨NormedSpace.normalize ((z.1 : EuclideanSpace ℂ (Fin 2)) 1),
        (mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize_eq_one_iff.2 (hz1_ne z)) :
          _ ∈ sphere (0 : ℂ) 1)⟩ : Circle) := by
    funext z; apply Subtype.ext
    rw [hopfPageProj_apply (hz1_ne z)]
    simp [NormedSpace.normalize, Complex.real_smul, div_eq_inv_mul]
  have hsub : ContMDiff (𝓡 3) (𝓡 1) ∞ (fun z : U1 ↦ hopfPageProj z.1) := heq ▸ hnorm
  intro z hz
  exact (contMDiffAt_subtype_iff.mp (hsub ⟨z, hz⟩)).contMDiffWithinAt

private lemma circleAngularForm_mfderiv_hopfPageProj_reebVectorField
    {z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} (hz : z ∉ Set.range hopfBinding) :
    circleAngularForm (hopfPageProj z)
      ![mfderiv (𝓡 3) (𝓡 1) hopfPageProj z (hopfStdForm.reebVectorField z)] = 2 := by
  have hz1 : (z : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0 := by
    intro h0; exact hz ((mem_range_hopfBinding_iff z).mpr h0)
  let γ : ℝ → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    fun t ↦ ⟨Circle.exp (2 * t) • (z : EuclideanSpace ℂ (Fin 2)), by
      rw [mem_sphere_zero_iff_norm]
      change ‖(Circle.exp (2 * t) : ℂ) • (z : EuclideanSpace ℂ (Fin 2))‖ = 1
      rw [norm_smul, Circle.norm_coe, one_mul, norm_eq_of_mem_sphere]⟩
  have hγ_sm : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ := by
    refine ContMDiff.codRestrict_sphere ?_ _
    have hexp : ContDiff ℝ ∞ (fun t : ℝ ↦ (Circle.exp (2 * t) : ℂ)) := by
      change ContDiff ℝ ∞ (fun t : ℝ ↦ Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I))
      exact Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)
    let sCLM : ℂ →ₗ[ℝ] EuclideanSpace ℂ (Fin 2) :=
      { toFun := fun c ↦ c • (z : EuclideanSpace ℂ (Fin 2))
        map_add' := fun a b ↦ add_smul a b _
        map_smul' := fun r c ↦ smul_assoc r c _ }
    exact sCLM.toContinuousLinearMap.contDiff.contMDiff.comp hexp.contMDiff
  have hγ0 : γ 0 = z := by
    apply Subtype.ext
    change (Circle.exp (2 * 0) : ℂ) • (z : EuclideanSpace ℂ (Fin 2)) = _
    simp
  have hreeb_amb : mvfderiv (𝓡 3)
        ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2)) z
        (hopfStdForm.reebVectorField z) =
      (2 : ℝ) • (Complex.I • (z : EuclideanSpace ℂ (Fin 2))) := by
    rw [hopfStdForm]
    exact (stdComplexEuclideanSymplecticForm 2).mvfderiv_reebVectorField_sphereContactForm
      (fun u v ↦ by
        rw [stdComplexEuclideanSymplecticForm_I_smul_right]
        linarith [norm_add_sq_real u v, TauCeti.norm_sq_add_realInnerC u v]) z
  have hvel_amb : mvfderiv (𝓡 3)
        ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2)) z
        (hγ0 ▸ Manifold.curveVelocity (𝓡 3) γ 0) =
      (2 : ℝ) • (Complex.I • (z : EuclideanSpace ℂ (Fin 2))) := by
    have htr : mvfderiv (𝓡 3)
          ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2)) z
          (hγ0 ▸ Manifold.curveVelocity (𝓡 3) γ 0) =
        mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2))
          ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2))
          (γ 0) (Manifold.curveVelocity (𝓡 3) γ 0) := by
      have aux : ∀ (y₁ y₂ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) (h : y₁ = y₂)
          (u : TangentSpace (𝓡 3) y₁),
          mvfderiv (𝓡 3)
            ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2))
            y₂ (h ▸ u) =
          mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2))
            ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2))
            y₁ u := by
        intro y₁ y₂ h u; subst h; exact mvfderiv_apply_eq_mfderiv_apply _ _ _
      exact aux (γ 0) z hγ0 (Manifold.curveVelocity (𝓡 3) γ 0)
    rw [htr]
    have hmap := Manifold.curveVelocityWithin_map (s := Set.univ)
      ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)) uniqueDiffWithinAt_univ
      (hγ_sm.mdifferentiableAt (x := (0 : ℝ)) (by simp)).mdifferentiableWithinAt
    rw [Manifold.curveVelocityWithin_univ, Manifold.curveVelocityWithin_univ] at hmap
    rw [← hmap, Manifold.curveVelocity_eq_deriv]
    have heq_γ : (fun t : ℝ ↦ (γ t : EuclideanSpace ℂ (Fin 2))) =
        fun t : ℝ ↦ Complex.exp ((t : ℂ) * (2 * Complex.I)) •
          (z : EuclideanSpace ℂ (Fin 2)) := by
      funext t
      change (Circle.exp (2 * t) : ℂ) • (z : EuclideanSpace ℂ (Fin 2)) = _
      rw [Circle.coe_exp]
      push_cast; ring_nf
    rw [show (Subtype.val ∘ γ) =
        fun t : ℝ ↦ Complex.exp ((t : ℂ) * (2 * Complex.I)) •
          (z : EuclideanSpace ℂ (Fin 2)) from heq_γ]
    have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * (2 * Complex.I)) (1 * (2 * Complex.I)) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const (2 * Complex.I)
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * (2 * Complex.I)))
        (2 * Complex.I) 0 := by
      simpa [zero_mul, Complex.exp_zero] using hlin.cexp
    have hd_sm : HasDerivAt
        (fun t : ℝ ↦ Complex.exp ((t : ℂ) * (2 * Complex.I)) •
          (z : EuclideanSpace ℂ (Fin 2)))
        ((2 * Complex.I) • (z : EuclideanSpace ℂ (Fin 2))) 0 :=
      hexp.smul_const (z : EuclideanSpace ℂ (Fin 2))
    rw [hd_sm.deriv]
    rw [show (2 * Complex.I) • (z : EuclideanSpace ℂ (Fin 2)) =
        ((2 : ℝ) : ℂ) • (Complex.I • (z : EuclideanSpace ℂ (Fin 2))) by
      rw [smul_smul]; norm_cast]
    rfl
  have hreeb_eq : hopfStdForm.reebVectorField z = hγ0 ▸ Manifold.curveVelocity (𝓡 3) γ 0 :=
    injective_mvfderiv_subtypeVal_sphere z (hreeb_amb.trans hvel_amb.symm)
  have hclosed : IsClosed (Set.range hopfBinding) :=
    (isCompact_range isSmoothEmbedding_hopfBinding.isEmbedding.continuous).isClosed
  have hπ_md : MDifferentiableAt (𝓡 3) (𝓡 1) hopfPageProj z :=
    (contMDiffOn_hopfPageProj.contMDiffAt
      (hclosed.isOpen_compl.mem_nhds hz)).mdifferentiableAt (by simp)
  have hπγ : (fun t : ℝ ↦ hopfPageProj (γ t)) =
      fun t : ℝ ↦ hopfPageProj z * Circle.exp (2 * t) := by
    funext t
    have hnz : (γ t : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0 := by
      change (Circle.exp (2 * t) : ℂ) * (z : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0
      exact mul_ne_zero (Circle.coe_ne_zero _) hz1
    apply Subtype.ext
    rw [hopfPageProj_apply hnz, Circle.coe_mul, hopfPageProj_apply hz1]
    change ((Circle.exp (2 * t) : ℂ) * (z : EuclideanSpace ℂ (Fin 2)) 1) /
        ‖(Circle.exp (2 * t) : ℂ) * (z : EuclideanSpace ℂ (Fin 2)) 1‖ =
      ((z : EuclideanSpace ℂ (Fin 2)) 1 / ‖(z : EuclideanSpace ℂ (Fin 2)) 1‖) *
        (Circle.exp (2 * t) : ℂ)
    rw [norm_mul, Circle.norm_coe, one_mul]
    ring
  let η : ℝ → Circle := fun t ↦ hopfPageProj z * Circle.exp (2 * t)
  have hη0 : η 0 = hopfPageProj z := by simp [η]
  have hpush : mfderiv (𝓡 3) (𝓡 1) hopfPageProj z (hopfStdForm.reebVectorField z) =
      hη0 ▸ Manifold.curveVelocity (𝓡 1) η 0 := by
    rw [hreeb_eq]
    have aux2 : ∀ (y₁ y₂ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) (h : y₁ = y₂)
        (u : TangentSpace (𝓡 3) y₁),
        MDifferentiableAt (𝓡 3) (𝓡 1) hopfPageProj y₂ →
        mfderiv (𝓡 3) (𝓡 1) hopfPageProj y₂ (h ▸ u) =
          (congrArg hopfPageProj h) ▸ mfderiv (𝓡 3) (𝓡 1) hopfPageProj y₁ u := by
      intro y₁ y₂ h u _; subst h; rfl
    rw [aux2 (γ 0) z hγ0 (Manifold.curveVelocity (𝓡 3) γ 0) hπ_md]
    have hmap := Manifold.curveVelocityWithin_map (s := Set.univ)
      (hγ0.symm ▸ hπ_md) uniqueDiffWithinAt_univ
      (hγ_sm.mdifferentiableAt (by simp)).mdifferentiableWithinAt
    rw [Manifold.curveVelocityWithin_univ, Manifold.curveVelocityWithin_univ] at hmap
    rw [← hmap]
    have aux3 : ∀ (f g : ℝ → Circle) (hfg : f = g) (w : Circle)
        (hf : f 0 = w) (hg : g 0 = w),
        hf ▸ Manifold.curveVelocity (𝓡 1) f 0 = hg ▸ Manifold.curveVelocity (𝓡 1) g 0 := by
      intro f g hfg w hf hg; subst hfg; rfl
    exact aux3 (hopfPageProj ∘ γ) η hπγ (hopfPageProj z) (congrArg hopfPageProj hγ0) hη0
  rw [hpush]
  have hη_sm : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ η :=
    contMDiff_const.mul (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff)
  have hc_aux : ∀ (w₁ w₂ : Circle) (h : w₁ = w₂) (u : TangentSpace (𝓡 1) w₁),
      circleAngularForm w₂ ![mfderiv (𝓡 1) (𝓡 1) id w₂ (h ▸ u)] =
        circleAngularForm w₁ ![u] := by
    intro w₁ w₂ h u; subst h; simp
  have htr_id : circleAngularForm (hopfPageProj z) ![hη0 ▸ Manifold.curveVelocity (𝓡 1) η 0] =
      circleAngularForm (η 0) ![Manifold.curveVelocity (𝓡 1) η 0] := by
    have h1 := hc_aux (η 0) (hopfPageProj z) hη0 (Manifold.curveVelocity (𝓡 1) η 0)
    simpa using h1
  rw [htr_id, circleAngularForm_def, mpullback_apply]
  have hderiv_η : mvfderiv (𝓡 1) (fun w : Circle ↦ (w : ℂ)) (η 0)
        (Manifold.curveVelocity (𝓡 1) η 0) =
      (hopfPageProj z : ℂ) * (2 * Complex.I) := by
    have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle ↦ (w : ℂ)) := contMDiff_coe_sphere
    have hmap : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle ↦ (w : ℂ)) (η 0)
          (Manifold.curveVelocity (𝓡 1) η 0) =
        Manifold.curveVelocity 𝓘(ℝ, ℂ) (fun t : ℝ ↦ (η t : ℂ)) 0 := by
      have hm := Manifold.curveVelocityWithin_map (s := Set.univ)
        (hcoe.mdifferentiableAt (by simp)) uniqueDiffWithinAt_univ
        (hη_sm.mdifferentiableAt (x := (0 : ℝ)) (by simp)).mdifferentiableWithinAt
      rw [Manifold.curveVelocityWithin_univ, Manifold.curveVelocityWithin_univ] at hm
      exact hm.symm
    have hder : (Manifold.curveVelocity 𝓘(ℝ, ℂ) (fun t : ℝ ↦ (η t : ℂ)) 0 : ℂ) =
        deriv (fun t : ℝ ↦ (η t : ℂ)) 0 :=
      Manifold.curveVelocity_eq_deriv
    have hmv : mvfderiv (𝓡 1) (fun w : Circle ↦ (w : ℂ)) (η 0)
          (Manifold.curveVelocity (𝓡 1) η 0) =
        mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle ↦ (w : ℂ)) (η 0)
          (Manifold.curveVelocity (𝓡 1) η 0) :=
      mvfderiv_apply_eq_mfderiv_apply _ _ _
    refine (hmv.trans (hmap.trans hder)).trans ?_
    have heq_η : (fun t : ℝ ↦ (η t : ℂ)) =
        fun t : ℝ ↦ (hopfPageProj z : ℂ) * Complex.exp ((t : ℂ) * (2 * Complex.I)) := by
      funext t
      change (hopfPageProj z : ℂ) * (Circle.exp (2 * t) : ℂ) = _
      rw [Circle.coe_exp]
      push_cast; ring_nf
    rw [heq_η]
    have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * (2 * Complex.I)) (1 * (2 * Complex.I)) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const (2 * Complex.I)
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * (2 * Complex.I)))
        (2 * Complex.I) 0 := by
      simpa [zero_mul, Complex.exp_zero] using hlin.cexp
    exact (hexp.const_mul (hopfPageProj z : ℂ)).deriv
  have harg_eq : (fun i : Fin 1 ↦ mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle ↦ (w : ℂ)) (η 0)
        (![Manifold.curveVelocity (𝓡 1) η 0] i)) =
      ![(hopfPageProj z : ℂ) * (2 * Complex.I)] := by
    ext i; fin_cases i
    change mvfderiv (𝓡 1) (fun w : Circle ↦ (w : ℂ)) (η 0) (Manifold.curveVelocity (𝓡 1) η 0) = _
    exact hderiv_η
  rw [harg_eq, planeAngularForm_apply, hη0]
  have hnorm_sq : (hopfPageProj z : ℂ).re ^ 2 + (hopfPageProj z : ℂ).im ^ 2 = 1 := by
    have hn := Circle.normSq_coe (hopfPageProj z)
    rw [Complex.normSq_apply] at hn
    nlinarith
  simp only [Matrix.cons_val_zero, Complex.mul_im, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, add_zero, sub_zero, zero_sub]
  linarith

/-- `(Contact.hopfBinding, Contact.hopfPageProj)` is an open book decomposition of
$\mathbb{S}^3$. -/
theorem isOpenBookDecomposition_hopf :
    IsOpenBookDecomposition (𝓡 1) (𝓡 3) hopfBinding hopfPageProj := by
  refine ⟨isSmoothEmbedding_hopfBinding, inferInstance, inferInstance,
    (isCompact_range isSmoothEmbedding_hopfBinding.isEmbedding.continuous).isClosed,
    by simp, contMDiffOn_hopfPageProj, fun z hz ↦ ?_,
    ⟨1, hopfCollar, isOpenBookCollar_hopfCollar⟩⟩
  let uR := mfderiv (𝓡 3) (𝓡 1) hopfPageProj z (hopfStdForm.reebVectorField z)
  have huR_ne : uR ≠ 0 := by
    intro h0
    have hval := circleAngularForm_mfderiv_hopfPageProj_reebVectorField hz
    have hup : (![uR] : Fin 1 → TangentSpace (𝓡 1) (hopfPageProj z)) = 0 := by
      ext i; fin_cases i; exact h0
    change (circleAngularForm (hopfPageProj z) :
      (Fin 1 → TangentSpace (𝓡 1) (hopfPageProj z)) → ℝ) ![uR] = 2 at hval
    rw [hup, ContinuousAlternatingMap.map_zero] at hval
    norm_num at hval
  have h1 : Module.finrank ℝ (TangentSpace (𝓡 1) (hopfPageProj z)) = 1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1; simp
  intro w
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' uR huR_ne).mp h1 w
  exact ⟨c • hopfStdForm.reebVectorField z, by simp [uR]⟩

/-- The standard contact form $\alpha_{\mathrm{std}}$ on $\mathbb{S}^3$ is **Giroux-compatible**
with the Hopf open book `(Contact.hopfBinding, Contact.hopfPageProj)`. -/
theorem isGirouxCompatible_hopf :
    IsGirouxCompatible (𝓡 1) (𝓡 3) hopfStdForm hopfBinding hopfPageProj := by
  refine ⟨isOpenBookDecomposition_hopf,
    (stdComplexEuclideanSymplecticForm 2).isContactForm_sphereContactForm,
    ⟨isSmoothEmbedding_hopfBinding.contMDiff, isContactForm_mpullback_hopfBinding⟩,
    fun z hz ↦ by rw [circleAngularForm_mfderiv_hopfPageProj_reebVectorField hz]; norm_num,
    ⟨1, hopfCollar, isOpenBookCollar_hopfCollar, fun b ↦ ?_⟩⟩
  have hdiff_at : ∀ v : ℂ,
      mvfderiv (𝓡 3) ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2))
          (hopfBinding b)
          (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) hopfCollar (b, (0 : ℂ))
            ((0, v) : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b, (0 : ℂ)))) =
        WithLp.toLp 2 ![(0 : ℂ), v] := by
    intro v
    have hb0_src : (b, (0 : ℂ)) ∈ hopfCollar.source := by
      rw [hopfCollar_def.1]; exact ⟨mem_univ b, mem_ball_self one_pos⟩
    have hcol_md : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) hopfCollar (b, (0 : ℂ)) :=
      hopfCollar.mdifferentiableAt (by simp) hb0_src
    have hcoe_md : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2))
        ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2))
        (hopfCollar (b, (0 : ℂ))) :=
      (contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)
    have hcomp_md : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2))
        (fun p : Circle × ℂ ↦ (hopfCollar p : EuclideanSpace ℂ (Fin 2))) (b, (0 : ℂ)) :=
      hcoe_md.comp (b, (0 : ℂ)) hcol_md
    have h0_eq : hopfCollar (b, (0 : ℂ)) = hopfBinding b :=
      isOpenBookCollar_hopfCollar.2.2.1 b
    have hmv : mvfderiv (𝓡 3)
          ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2))
          (hopfBinding b)
          (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) hopfCollar (b, (0 : ℂ))
            ((0, v) : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b, (0 : ℂ)))) =
        mvfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ))
          (fun p : Circle × ℂ ↦ (hopfCollar p : EuclideanSpace ℂ (Fin 2))) (b, (0 : ℂ))
          ((0, v) : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b, (0 : ℂ))) := by
      have hmf := mfderiv_comp_apply_of_eq (b, (0 : ℂ)) hcoe_md hcol_md rfl
        ((0, v) : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b, (0 : ℂ)))
      have hmf1 : mvfderiv (𝓡 3)
            ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2))
            (hopfCollar (b, (0 : ℂ)))
            (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) hopfCollar (b, (0 : ℂ))
              ((0, v) : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b, (0 : ℂ)))) =
          mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2))
            ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2))
            (hopfCollar (b, (0 : ℂ)))
            (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) hopfCollar (b, (0 : ℂ))
              ((0, v) : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b, (0 : ℂ)))) :=
        mvfderiv_apply_eq_mfderiv_apply _ _ _
      have hmf2 : mvfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ))
            (fun p : Circle × ℂ ↦ (hopfCollar p : EuclideanSpace ℂ (Fin 2))) (b, (0 : ℂ))
            ((0, v) : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b, (0 : ℂ))) =
          mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2))
            (((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2)) ∘
              hopfCollar)
            (b, (0 : ℂ))
            ((0, v) : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b, (0 : ℂ))) :=
        mvfderiv_apply_eq_mfderiv_apply _ _ _
      have hmf' : mvfderiv (𝓡 3)
          ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2))
          (hopfCollar (b, (0 : ℂ)))
          (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) hopfCollar (b, (0 : ℂ))
            ((0, v) : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b, (0 : ℂ)))) =
          mvfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ))
            (fun p : Circle × ℂ ↦ (hopfCollar p : EuclideanSpace ℂ (Fin 2))) (b, (0 : ℂ))
            ((0, v) : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b, (0 : ℂ))) :=
        hmf1.trans (hmf.symm.trans hmf2.symm)
      rw [h0_eq] at hmf'
      exact hmf'
    let vT : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) := v
    have hcur := TauCeti.mvfderiv_curry_right (I := 𝓡 1) (J := 𝓘(ℝ, ℂ))
      (f := fun p : Circle × ℂ ↦ (hopfCollar p : EuclideanSpace ℂ (Fin 2))) b (0 : ℂ) hcomp_md
    have hcur_apply := congrArg (fun L ↦ L vT) hcur
    have hev_eq : mvfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ))
        (fun p : Circle × ℂ ↦ (hopfCollar p : EuclideanSpace ℂ (Fin 2))) (b, (0 : ℂ))
        ((0, v) : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b, (0 : ℂ))) =
        mvfderiv 𝓘(ℝ, ℂ) (fun w : ℂ ↦ (hopfCollar (b, w) : EuclideanSpace ℂ (Fin 2))) 0 vT :=
      hcur_apply.symm
    have hfdev : mvfderiv 𝓘(ℝ, ℂ)
          (fun w : ℂ ↦ (hopfCollar (b, w) : EuclideanSpace ℂ (Fin 2))) 0 vT =
        fderiv ℝ (fun w : ℂ ↦ (hopfCollar (b, w) : EuclideanSpace ℂ (Fin 2))) 0 v :=
      TauCeti.mvfderiv_eq_fderiv_apply _ 0 vT
    rw [hmv, hev_eq, hfdev]
    have hev : (fun w : ℂ ↦ (hopfCollar (b, w) : EuclideanSpace ℂ (Fin 2))) =ᶠ[𝓝 (0 : ℂ)]
        fun w : ℂ ↦ WithLp.toLp 2 ![(Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * (b : ℂ), w] := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact hopfCollar_apply b hw
    rw [hev.fderiv_eq]
    have hnorm0 : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) (0 : ℂ →L[ℝ] ℝ) 0 := by
      simpa using (hasStrictFDerivAt_norm_sq (0 : ℂ)).hasFDerivAt
    have hsub0 : HasFDerivAt (fun w : ℂ ↦ 1 - ‖w‖ ^ 2) (0 : ℂ →L[ℝ] ℝ) 0 :=
      ((hasFDerivAt_const (1 : ℝ) (0 : ℂ)).sub hnorm0).congr_fderiv (sub_zero _)
    have hsqrt_f :=
      (Real.hasDerivAt_sqrt (by norm_num : 1 - ‖(0 : ℂ)‖ ^ 2 ≠ 0)).hasFDerivAt
    have hsqrt0 : HasFDerivAt (fun w : ℂ ↦ Real.sqrt (1 - ‖w‖ ^ 2)) (0 : ℂ →L[ℝ] ℝ) 0 :=
      (hsqrt_f.comp 0 hsub0).congr_fderiv (ContinuousLinearMap.comp_zero _)
    have hmul0 : HasFDerivAt
        (fun w : ℂ ↦ (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * (b : ℂ)) (0 : ℂ →L[ℝ] ℂ) 0 := by
      have h1 : HasFDerivAt (fun w : ℂ ↦ (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ)) (0 : ℂ →L[ℝ] ℂ) 0 :=
        ((Complex.ofRealCLM.hasFDerivAt (x := Real.sqrt (1 - ‖(0 : ℂ)‖ ^ 2))).comp 0
          hsqrt0).congr_fderiv (ContinuousLinearMap.comp_zero _)
      exact (h1.mul_const (b : ℂ)).congr_fderiv (smul_zero _)
    let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), (0 : ℂ)]
    let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(0 : ℂ), (1 : ℂ)]
    have heq_lin : (fun w : ℂ ↦
          WithLp.toLp 2 ![(Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * (b : ℂ), w]) =
        fun w : ℂ ↦
          ((Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * (b : ℂ)) • e₀ + w • e₁ := by
      funext w; ext i; fin_cases i <;> simp [e₀, e₁]
    have hl₁ : HasFDerivAt (fun w : ℂ ↦ ((Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * (b : ℂ)) • e₀)
        (0 : ℂ →L[ℝ] EuclideanSpace ℂ (Fin 2)) 0 :=
      (hmul0.smul_const e₀).congr_fderiv ContinuousLinearMap.zero_smulRight
    let L₁ : ℂ →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
      (ContinuousLinearMap.id ℝ ℂ).smulRight e₁
    have hl₂ : HasFDerivAt (fun w : ℂ ↦ w • e₁) L₁ 0 :=
      (hasFDerivAt_id (0 : ℂ)).smul_const e₁
    have hsum : HasFDerivAt
        (fun w : ℂ ↦ ((Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * (b : ℂ)) • e₀ + w • e₁)
        L₁ 0 :=
      (hl₁.add hl₂).congr_fderiv (zero_add _)
    rw [heq_lin, hsum.fderiv]
    ext i; fin_cases i <;> simp [L₁, e₁]
  dsimp only [hopfStdForm]
  have hm := SymplecticForm.mextDeriv_sphereContactForm_apply
    (stdComplexEuclideanSymplecticForm 2) (hopfBinding b)
    (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) hopfCollar (b, (0 : ℂ))
      ((0, (1 : ℂ)) : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b, (0 : ℂ))))
    (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) hopfCollar (b, (0 : ℂ))
      ((0, Complex.I) : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b, (0 : ℂ))))
  refine lt_of_lt_of_eq ?_
    (hm.trans (congrArg₂ ((stdComplexEuclideanSymplecticForm 2).toBilinForm · ·)
      (hdiff_at 1) (hdiff_at Complex.I))).symm
  have hI : WithLp.toLp 2 ![(0 : ℂ), Complex.I] =
      Complex.I • WithLp.toLp 2 ![(0 : ℂ), (1 : ℂ)] := by
    ext i; fin_cases i <;> simp
  have hval := stdComplexEuclideanSymplecticForm_I_smul_right
    (WithLp.toLp 2 ![(0 : ℂ), (1 : ℂ)]) (WithLp.toLp 2 ![(0 : ℂ), (1 : ℂ)])
  dsimp only at hval
  rw [hI, hval]
  have hnorm : realInnerC (WithLp.toLp 2 ![(0 : ℂ), (1 : ℂ)])
      (WithLp.toLp 2 ![(0 : ℂ), (1 : ℂ)]) = 1 := by
    rw [TauCeti.realInnerC_self, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  rw [hnorm]; norm_num

end HopfOpenBook

/-! ### 2. Closed-Torus Exact-Page Obstructions to Empty-Binding Open Books -/

section TorusEmptyBindingObstruction

/-- On the two-torus $(\mathbb{R}/\mathbb{Z}) \times (\mathbb{R}/\mathbb{Z})$, no exact two-form
$d\beta$ is symplectic. -/
theorem not_isSymplectic_mextDeriv_addCircleProd
    (β : SmoothForm (𝓘(ℝ).prod 𝓘(ℝ)) (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ℝ 1) :
    ¬ SmoothTwoForm.IsSymplectic (mextDerivₗ (𝓘(ℝ).prod 𝓘(ℝ)) 1 β) := by
  intro hsymp
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 * 1 := by simp
  exact hsymp.ne_mextDerivₗ hdim (le_refl 1) β rfl

/-- On the pi-torus $\mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^{\mathrm{Fin}\,2}$, no exact two-form
$d\beta$ is symplectic. -/
theorem not_isSymplectic_mextDeriv_torus
    (β : SmoothForm (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (Fin 2 → AddCircle (1 : ℝ)) ℝ 1) :
    ¬ SmoothTwoForm.IsSymplectic (mextDerivₗ (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 1 β) := by
  intro hsymp
  have hdim : Module.finrank ℝ (Fin 2 → ℝ) = 2 * 1 := by simp
  exact hsymp.ne_mextDerivₗ hdim (le_refl 1) β rfl

/-- On $\mathbb{S}^1 \times \mathbb{S}^1$, no exact two-form $d\beta$ is symplectic. -/
theorem not_isSymplectic_mextDeriv_circleProd
    (β : SmoothForm ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ℝ 1) :
    ¬ SmoothTwoForm.IsSymplectic (mextDerivₗ ((𝓡 1).prod (𝓡 1)) 1 β) := by
  intro hsymp
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 * 1 := by
    simp
  exact hsymp.ne_mextDerivₗ hdim (le_refl 1) β rfl

/-- **Exact-page obstruction for empty-binding circle fibrations**: for any compact nonempty
boundaryless Hausdorff $C^\infty$ two-manifold $F$ and any smooth $1$-form $\alpha$ on
$\mathbb{S}^1 \times F$, the fiber pullback $\iota_{z_0}^*(d\alpha)$ along
$\iota_{z_0}(x) = (z_0, x)$ is never symplectic on $F$. -/
theorem not_pageSymplectic_closed_fiber_prod
    {E H F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
    [BoundarylessManifold I F] [CompactSpace F] [Nonempty F] [T2Space F]
    (hdim : Module.finrank ℝ E = 2)
    (α : SmoothForm ((𝓡 1).prod I) (Circle × F) ℝ 1) (z₀ : Circle) :
    ¬ SmoothTwoForm.IsSymplectic
      (SmoothForm.mpullback (fun x : F ↦ (z₀, x)) (contMDiff_const.prodMk contMDiff_id)
        (mextDerivₗ ((𝓡 1).prod I) 1 α)) := by
  let ι : F → Circle × F := fun x ↦ (z₀, x)
  have hι : ContMDiff I ((𝓡 1).prod I) ∞ ι := contMDiff_const.prodMk contMDiff_id
  intro hsymp
  have hpull : SmoothForm.mpullback ι hι (mextDerivₗ ((𝓡 1).prod I) 1 α) =
      mextDerivₗ I 1 (SmoothForm.mpullback ι hι α) :=
    (SmoothForm.mextDerivₗ_mpullback ι hι 1 α).symm
  exact hsymp.ne_mextDerivₗ (by rw [hdim]) (le_refl 1) (SmoothForm.mpullback ι hι α) hpull

/-- **Empty-binding Giroux obstruction on $\mathbb{S}^1 \times \mathbb{T}^2$**: on
$\mathbb{S}^1 \times (\mathbb{R}/\mathbb{Z})^2$ with $\pi = \mathrm{pr}_1$, no contact one-form
$\alpha$ has Reeb vector field pairing positively with $\pi^* d\theta$ everywhere along any
fiber $\{z_0\} \times (\mathbb{R}/\mathbb{Z})^2$. -/
theorem not_reeb_transverse_closed_fiber_torus
    (α : SmoothForm ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ)))
      (Circle × (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) ℝ 1)
    (hα : α.IsContactForm) (z₀ : Circle) :
    ¬ ∀ x : AddCircle (1 : ℝ) × AddCircle (1 : ℝ),
      0 < circleAngularForm (Prod.fst (z₀, x))
        ![mfderiv ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) (𝓡 1) Prod.fst (z₀, x)
          (α.reebVectorField (z₀, x))] := by
  intro hpos
  let ι : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) →
      Circle × (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) := fun x ↦ (z₀, x)
  have hι : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) ∞ ι :=
    contMDiff_const.prodMk contMDiff_id
  let σ := SmoothForm.mpullback ι hι (mextDerivₗ ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) 1 α)
  have hclosed : SmoothForm.IsClosed σ := by
    rw [show σ = mextDerivₗ (𝓘(ℝ).prod 𝓘(ℝ)) 1 (SmoothForm.mpullback ι hι α) from
      (SmoothForm.mextDerivₗ_mpullback ι hι 1 α).symm]
    exact SmoothForm.isClosed_mextDerivₗ _
  have hnd : SmoothTwoForm.IsNondegenerate σ := by
    rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
    intro x v hperp
    have hprod_ι : mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) ι x =
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓡 1) (fun _ ↦ z₀) x).prod
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) id x) :=
      mfderiv_prodMk ((contMDiff_const (n := ∞)).mdifferentiableAt (by simp))
        ((contMDiff_id (n := ∞)).mdifferentiableAt (by simp))
    let v₀ : TangentSpace ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) (z₀, x) := (0, v)
    have hv_mf :
        mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) ι x v = v₀ := by
      have hp := congrArg (fun L ↦ L v) hprod_ι
      have hpr : (((mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓡 1) (fun _ ↦ z₀) x).prod
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) id x)) v :
            TangentSpace ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) (z₀, x)) = (0, v) := by
        rw [ContinuousLinearMap.prod_apply, mfderiv_const, mfderiv_id]
        rfl
      exact hp.trans hpr
    have hfst_apply : ∀ u : TangentSpace ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) (z₀, x),
        mfderiv ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) (𝓡 1) Prod.fst (z₀, x) u = u.1 := fun u ↦ by
      change mfderiv ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) (𝓡 1) (id ∘ Prod.fst) (z₀, x) u = u.1
      rw [TauCeti.mfderiv_comp_fst id (z₀, x), mfderiv_id]
      rfl
    have hv_mem : v₀ ∈
        pageTangentSpace ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) Prod.fst (z₀, x) := by
      rw [mem_pageTangentSpace_iff, hfst_apply v₀]
      rfl
    have hnd_pt := nondegenerate_restrict_mextDeriv_pageTangentSpace hα (hpos x)
    have hsep := hnd_pt.1 ⟨v₀, hv_mem⟩ fun ⟨u, hu⟩ ↦ by
      have hu1 : u.1 = 0 := by rwa [mem_pageTangentSpace_iff, hfst_apply] at hu
      let u₂ : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x := u.2
      have hu_mf :
          mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) ι x u₂ = u := by
        have hp := congrArg (fun L ↦ L u₂) hprod_ι
        have hpr : (((mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓡 1) (fun _ ↦ z₀) x).prod
            (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) id x)) u₂ :
              TangentSpace ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) (z₀, x)) = (0, u₂) := by
          rw [ContinuousLinearMap.prod_apply, mfderiv_const, mfderiv_id]
          rfl
        have hp_eq : ((0, u₂) : TangentSpace ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) (z₀, x)) = u :=
          Prod.ext (by simp [hu1]) rfl
        exact hp.trans (hpr.trans hp_eq)
      let σ₂ : SmoothForm (𝓘(ℝ).prod 𝓘(ℝ)) (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ℝ 2 := σ
      let αd : SmoothForm ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ)))
          (Circle × (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) ℝ 2 :=
        mextDerivₗ ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) 1 α
      have hLHS : (αd.bilinFormAt (z₀, x)) v₀ u =
          αd.1 (z₀, x)
            ![mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) ι x v,
              mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) ι x u₂] := by
        have h1 := SmoothForm.bilinFormAt_apply αd (z₀, x) v₀ u
        have h2 := SmoothBundleForm.eval₂_apply αd (z₀, x) v₀ u
        have h3 : αd.1 (z₀, x) ![v₀, u] =
            αd.1 (z₀, x)
              ![mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) ι x v,
                mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) ι x u₂] := by
          congr 1; ext i; fin_cases i <;> [exact hv_mf.symm; exact hu_mf.symm]
        exact h1.trans (h2.trans h3)
      have heq : σ₂.1 x ![v, u₂] = 0 :=
        (SmoothBundleForm.eval₂_apply σ₂ x v u₂).symm.trans (hperp u₂)
      have harg : (fun i : Fin 2 ↦
          mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) ι x (![v, u₂] i)) =
          ![mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) ι x v,
            mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) ι x u₂] := by
        ext i; fin_cases i <;> rfl
      have hpull : αd.1 (z₀, x)
            ![mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) ι x v,
              mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) ((𝓡 1).prod (𝓘(ℝ).prod 𝓘(ℝ))) ι x u₂] = 0 := by
        rw [← harg]
        simpa [σ₂, σ, αd, SmoothForm.mpullback_apply] using heq
      exact hLHS.trans hpull
    have h0eq : v₀ = 0 := congrArg Subtype.val hsep
    exact congrArg Prod.snd h0eq
  exact not_pageSymplectic_closed_fiber_prod (by simp) α z₀ ⟨hclosed, hnd⟩

end TorusEmptyBindingObstruction

/-! ### 3. Giroux's Three-Dimensional Open Book Existence Theorem -/

section GirouxExistence

/-- **Giroux's three-dimensional open book existence theorem**
(E. Giroux, *Géométrie de contact : de la dimension trois vers les dimensions supérieures*,
Proceedings of the International Congress of Mathematicians (Beijing, 2002), Vol. II, Higher
Education Press, 2002, pp. 405–414, Theorem 3; see also H. Geiges, *An Introduction to Contact
Topology*, Cambridge University Press, 2008, Sections 4.4.2 and 7.3, and J. B. Etnyre,
*Lectures on open book decompositions and contact structures*, Clay Mathematics Proceedings **5**,
2006, pp. 103–141).

Every compact, connected, Hausdorff, boundaryless $C^\infty$ contact three-manifold `(Y, α)`
admits a compact boundaryless $C^\infty$ one-manifold `B`, an open book decomposition `(i_B, π)`
of `Y`, and a strictly positive smooth conformal factor `g : C^∞⟮I, Y; ℝ⟯` such that the
rescaled contact form `SmoothForm.funSMulₗ g α` is Giroux-compatible with `(i_B, π)`. -/
theorem giroux_exists_compatible_openBook_three_dim.{u₁, u₂, u₃}
    {E : Type u₁} {H : Type u₂} {Y : Type u₃}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
    [BoundarylessManifold I Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    (hdim : Module.finrank ℝ E = 3)
    {α : SmoothForm I Y ℝ 1} (hα : α.IsContactForm) :
    ∃ (B : Type u₃) (instTop : TopologicalSpace B),
      let _ := instTop
      ∃ (instT2 : T2Space B),
        let _ := instT2
        ∃ (instChart : ChartedSpace (EuclideanSpace ℝ (Fin 1)) B),
          let _ := instChart
          ∃ (instMan : IsManifold (𝓡 1) ∞ B),
            let _ := instMan
            ∃ (i_B : B → Y) (π : Y → Circle) (g : C^∞⟮I, Y; ℝ⟯),
              (∀ y : Y, 0 < g y) ∧ IsGirouxCompatible (𝓡 1) I (SmoothForm.funSMulₗ g α) i_B π :=
  PaperLib.Contact.giroux_exists_compatible_openBook_three_dim_direct I hdim hα

/-- **Codimension-two contact binding submanifolds on closed contact three-manifolds**: every
closed connected cooriented contact three-manifold `(Y, α)` admits a nonempty compact boundaryless
Hausdorff $C^\infty$ one-manifold `B` and a codimension-two smooth embedding `i_B : B → Y` with
closed image such that the unrescaled pullback `i_B^* α` is a contact one-form on `B`. -/
theorem exists_contactSubmanifold_codim_two_of_three_dim.{u₁, u₂, u₃}
    {E : Type u₁} {H : Type u₂} {Y : Type u₃}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
    [BoundarylessManifold I Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    (hdim : Module.finrank ℝ E = 3)
    {α : SmoothForm I Y ℝ 1} (hα : α.IsContactForm) :
    ∃ (B : Type u₃) (instTop : TopologicalSpace B),
      let _ := instTop
      ∃ (instT2 : T2Space B),
        let _ := instT2
        ∃ (instChart :
            ChartedSpace (EuclideanSpace ℝ (Fin 1)) B),
          let _ := instChart
          ∃ (instMan : IsManifold (𝓡 1) ∞ B),
            let _ := instMan
            ∃ (i_B : B → Y) (hi_B : ContMDiff (𝓡 1) I ∞ i_B),
              Nonempty B ∧ CompactSpace B ∧ IsSmoothEmbedding (𝓡 1) I ∞ i_B ∧
                IsClosed (Set.range i_B) ∧
                Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) + 2 = Module.finrank ℝ E ∧
                (SmoothForm.mpullback i_B hi_B α).IsContactForm := by
  obtain ⟨B, instTop, instT2, instChart, instMan, i_B, π, g, hg_pos, hgi⟩ :=
    giroux_exists_compatible_openBook_three_dim I hdim hα
  let _ := instTop
  let _ := instT2
  let _ := instChart
  let _ := instMan
  let hi_B : ContMDiff (𝓡 1) I ∞ i_B := hgi.isOpenBookDecomposition.contMDiff_binding
  have hcf_rescaled :
      (SmoothForm.mpullback i_B hi_B (SmoothForm.funSMulₗ g α)).IsContactForm :=
    hgi.isContactForm_mpullback_binding
  have hsm : ∀ b : B,
      (SmoothForm.mpullback i_B hi_B (SmoothForm.funSMulₗ g α)).1 b =
        g (i_B b) • (SmoothForm.mpullback i_B hi_B α).1 b := fun b ↦ by
    ext v
    simp [SmoothForm.coe_funSMulₗ]
  have hg_sm : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) 1 (fun b : B ↦ g (i_B b)) :=
    (g.contMDiff.comp hi_B).of_le (by simp)
  have hcf_unrescaled : (SmoothForm.mpullback i_B hi_B α).IsContactForm :=
    (SmoothForm.isContactForm_iff_of_eq_smul hg_sm
      (fun b ↦ (hg_pos (i_B b)).ne') hsm).mp hcf_rescaled
  exact ⟨B, instTop, instT2, instChart, instMan, i_B, hi_B,
    hgi.isOpenBookDecomposition.nonempty, hgi.isOpenBookDecomposition.compactSpace,
    hgi.isOpenBookDecomposition.isSmoothEmbedding, hgi.isOpenBookDecomposition.isClosed_range,
    hgi.isOpenBookDecomposition.finrank_add_two, hcf_unrescaled⟩

/-- **Conformal open book with symplectic pages on closed contact three-manifolds**: every closed
connected cooriented contact three-manifold `(Y, α)` admits a strictly positive smooth conformal
rescaling `β = g • α` (preserving `ker β = ker α`) and a supporting open book `(i_B, π)` such
that away from `Set.range i_B`, `T_y Y = ker(dπ_y) ⊕ ℝ · R_β(y)` and `(dβ)_y` restricts to a
nondegenerate symplectic bilinear form on `ker(dπ_y)`. -/
theorem exists_conformal_openBook_symplectic_pages_three_dim.{u₁, u₂, u₃}
    {E : Type u₁} {H : Type u₂} {Y : Type u₃}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
    [BoundarylessManifold I Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    (hdim : Module.finrank ℝ E = 3)
    {α : SmoothForm I Y ℝ 1} (hα : α.IsContactForm) :
    ∃ (B : Type u₃) (instTop : TopologicalSpace B),
      let _ := instTop
      ∃ (instT2 : T2Space B),
        let _ := instT2
        ∃ (instChart : ChartedSpace (EuclideanSpace ℝ (Fin 1)) B),
          let _ := instChart
          ∃ (instMan : IsManifold (𝓡 1) ∞ B),
            let _ := instMan
            ∃ (i_B : B → Y) (π : Y → Circle) (g : C^∞⟮I, Y; ℝ⟯),
              let β := SmoothForm.funSMulₗ g α
              (∀ y : Y, 0 < g y) ∧
                β.IsContactForm ∧
                β.kerDistribution = α.kerDistribution ∧
                IsOpenBookDecomposition (𝓡 1) I i_B π ∧
                ∀ y ∉ Set.range i_B,
                  IsCompl (pageTangentSpace I π y) (ℝ ∙ β.reebVectorField y) ∧
                    (((mextDerivₗ I 1 β).bilinFormAt y).restrict
                      (pageTangentSpace I π y)).Nondegenerate := by
  obtain ⟨B, instTop, instT2, instChart, instMan, i_B, π, g, hg_pos, hgi⟩ :=
    giroux_exists_compatible_openBook_three_dim I hdim hα
  let _ := instTop
  let _ := instT2
  let _ := instChart
  let _ := instMan
  have hker : (SmoothForm.funSMulₗ g α).kerDistribution = α.kerDistribution :=
    SmoothForm.kerDistribution_of_eq_smul (fun y ↦ (hg_pos y).ne')
      fun y ↦ congrFun (SmoothForm.coe_funSMulₗ g α) y
  exact ⟨B, instTop, instT2, instChart, instMan, i_B, π, g, hg_pos,
    hgi.isContactForm, hker, hgi.isOpenBookDecomposition, fun _ hy ↦
      ⟨hgi.isCompl_pageTangentSpace_span_reebVectorField hy,
        hgi.nondegenerate_restrict_pageTangentSpace hy⟩⟩

end GirouxExistence

end Contact
