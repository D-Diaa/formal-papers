module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Geometry.Contact.Jacobi
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Contact.Standard
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Contact Lax Pairs, Zero-Curvature Compatibility, and Symplectic Reduction

Coordinate partial derivative calculus on `TauCeti.CoordinateSpace`, quasilinear dispersionless
PDE systems, the positive-sign Darboux contact form $\alpha = dz + p\,dx$ on $\mathbb{R}^3$ via
`TauCeti.Geometry.Contact`, contact Lax pairs and Sergyeyev's compatibility theorem on
$\mathbb{R}^5$, chain-rule expansions, and $(2+1)$D symplectic Hamiltonian Lax reductions under
standard Lean axioms.

## Main declarations
* `PaperLib.ContactLaxPair.coordinateDeriv_singleton_mul`,
  `PaperLib.ContactLaxPair.coordinateDeriv_pair_comm_of_contDiffOn`:
  coordinate partial derivative API.
* `PaperLib.ContactLaxPair.dispersionlessResidual`,
  `PaperLib.ContactLaxPair.IsDispersionlessSolutionOn`,
  `PaperLib.ContactLaxPair.darbouxPlusContactForm`:
  dispersionless PDE systems and Darboux contact bridge.
* `PaperLib.ContactLaxPair.isCompatibleContactLaxPairOn_iff`,
  `PaperLib.ContactLaxPair.contactZeroCurvature_comp_state`,
  `PaperLib.ContactLaxPair.isCompatibleHamiltonianLaxPairOn_of_contact_pullback`:
  Sergyeyev's theorem, chain-rule expansion, and $(2+1)$D symplectic reduction.

## References
* A. Sergyeyev, *Lett. Math. Phys.* 108 (2018), 357-376; D. E. Blair, *Riemannian Geometry of
  Contact and Symplectic Manifolds*, 2nd ed., Birkhäuser, 2010.
-/

public section
noncomputable section
open scoped ContDiff Manifold
namespace PaperLib.ContactLaxPair

local notation "cS" => TauCeti.CoordinateSpace
local notation "cD" => TauCeti.coordinateDeriv

private def coordCLM (d : ℕ) (j : Fin d) : cS d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).toContinuousLinearMap

private def mkCoordCLM {d₁ d₂ : ℕ} (L : Fin d₂ → cS d₁ →L[ℝ] ℝ) : cS d₁ →L[ℝ] cS d₂ :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d₂ ↦ ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi L)

/-! ### Local coordinate partial derivative API -/
section CoordinateCalculus
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma cd1 (i : Fin d) (f : cS d → E) (q : cS d) :
    cD [i] f q = fderiv ℝ f q (EuclideanSpace.single i 1) := by
  simp [TauCeti.coordinateDeriv_cons]

theorem coordinateDeriv_singleton_const (i : Fin d) (c : E) (q : cS d) :
    cD [i] (fun _ : cS d ↦ c) q = 0 := by
  simpa using congrFun (TauCeti.coordinateDeriv_const c (α := [i]) (by simp)) q

theorem coordinateDeriv_singleton_coord (i j : Fin d) (x : cS d) :
    cD [i] (fun q : cS d ↦ q j) x = if j = i then 1 else 0 := by
  rw [cd1, show (fun q : cS d ↦ q j) = coordCLM d j from rfl, (coordCLM d j).fderiv]
  change (EuclideanSpace.single i (1 : ℝ)) j = if j = i then 1 else 0; simp [eq_comm]

theorem coordinateDeriv_singleton_add {f g : cS d → E} {q : cS d} (i : Fin d)
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    cD [i] (fun r ↦ f r + g r) q = cD [i] f q + cD [i] g q := by
  rw [cd1, cd1, cd1, ← Pi.add_def, (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv, add_apply,
    hf.hasFDerivAt.fderiv, hg.hasFDerivAt.fderiv]

theorem coordinateDeriv_singleton_sub {f g : cS d → E} {q : cS d} (i : Fin d)
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    cD [i] (fun r ↦ f r - g r) q = cD [i] f q - cD [i] g q := by
  rw [cd1, cd1, cd1, ← Pi.sub_def, (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv, sub_apply,
    hf.hasFDerivAt.fderiv, hg.hasFDerivAt.fderiv]

theorem coordinateDeriv_singleton_neg (i : Fin d) (f : cS d → E) (q : cS d) :
    cD [i] (fun r ↦ -f r) q = -cD [i] f q := congrFun (TauCeti.coordinateDeriv_neg [i] f) q

theorem coordinateDeriv_singleton_const_smul (i : Fin d) (c : ℝ) (f : cS d → E) (q : cS d) :
    cD [i] (fun r ↦ c • f r) q = c • cD [i] f q :=
  congrFun (TauCeti.coordinateDeriv_const_smul [i] f c) q

theorem coordinateDeriv_singleton_mul {f g : cS d → ℝ} {q : cS d} (i : Fin d)
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    cD [i] (fun r ↦ f r * g r) q = cD [i] f q * g q + f q * cD [i] g q := by
  rw [cd1, cd1, cd1, ← Pi.mul_def, (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

theorem coordinateDeriv_singleton_pow {f : cS d → ℝ} {q : cS d} (i : Fin d)
    (hf : DifferentiableAt ℝ f q) (m : ℕ) :
    cD [i] (fun r ↦ f r ^ m) q = (m : ℝ) * f q ^ (m - 1) * cD [i] f q := by
  rw [cd1, cd1, (hf.hasFDerivAt.pow m).fderiv]; simp [smul_eq_mul, mul_assoc]

theorem coordinateDeriv_singleton_inv {f : cS d → ℝ} {q : cS d} (i : Fin d)
    (hf : DifferentiableAt ℝ f q) (hq : f q ≠ 0) :
    cD [i] (fun r ↦ (f r)⁻¹) q = -cD [i] f q / f q ^ 2 := by
  rw [cd1, cd1]; change fderiv ℝ ((fun x : ℝ ↦ x⁻¹) ∘ f) q _ = _
  rw [((hasDerivAt_inv hq).comp_hasFDerivAt q hf.hasFDerivAt).fderiv, smul_apply, smul_eq_mul]
  ring

theorem coordinateDeriv_singleton_div {f g : cS d → ℝ} {q : cS d} (i : Fin d)
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (hq : g q ≠ 0) :
    cD [i] (fun r ↦ f r / g r) q = (cD [i] f q * g q - f q * cD [i] g q) / g q ^ 2 := by
  rw [show (fun r ↦ f r / g r) = fun r ↦ f r * (g r)⁻¹ from funext fun _ ↦ div_eq_mul_inv ..,
    coordinateDeriv_singleton_mul i hf (hg.fun_inv hq), coordinateDeriv_singleton_inv i hg hq]
  have hsq : g q ^ 2 ≠ 0 := pow_ne_zero 2 hq; field_simp [hq, hsq]; ring

theorem coordinateDeriv_singleton_sum {ι : Type*} (s : Finset ι) {f : ι → cS d → E} {q : cS d}
    (i : Fin d) (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) q) :
    cD [i] (fun r ↦ ∑ a ∈ s, f a r) q = ∑ a ∈ s, cD [i] (f a) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coordinateDeriv_singleton_const]
  | insert a s ha ih =>
      have hfs : ∀ b ∈ s, DifferentiableAt ℝ (f b) q :=
        fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
      simp only [Finset.sum_insert ha]
      rw [coordinateDeriv_singleton_add i (hf a (Finset.mem_insert_self a s))
        (DifferentiableAt.fun_sum hfs), ih hfs]

theorem coordinateDeriv_singleton_comp_clm {d₁ d₂ : ℕ} (L : cS d₁ →L[ℝ] cS d₂)
    {f : cS d₂ → E} {q : cS d₁} (i : Fin d₁) (hf : DifferentiableAt ℝ f (L q)) :
    cD [i] (fun r ↦ f (L r)) q = fderiv ℝ f (L q) (L (EuclideanSpace.single i 1)) := by
  rw [cd1]; change fderiv ℝ (f ∘ L) q _ = _
  rw [(hf.hasFDerivAt.comp q L.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]

theorem coordinateDeriv_singleton_comp_clm_of_map_single_eq_zero {d₁ d₂ : ℕ}
    (L : cS d₁ →L[ℝ] cS d₂) (f : cS d₂ → E) (q : cS d₁) (i : Fin d₁)
    (hL : L (EuclideanSpace.single i 1) = 0) : cD [i] (fun r ↦ f (L r)) q = 0 := by
  rw [cd1]; by_cases hg : DifferentiableAt ℝ (fun r ↦ f (L r)) q
  · have hline : HasDerivAt (fun t : ℝ ↦ q + t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1)).const_add q
    have hg0 : HasFDerivAt (fun r ↦ f (L r)) (fderiv ℝ (fun r ↦ f (L r)) q)
        (q + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by simpa using hg.hasFDerivAt
    have hcomp := hg0.comp_hasDerivAt (0 : ℝ) hline
    rw [show ((fun r ↦ f (L r)) ∘ fun t : ℝ ↦ q + t • EuclideanSpace.single i (1 : ℝ)) =
        fun _ : ℝ ↦ f (L q) by funext t; simp [map_add, map_smul, hL]] at hcomp
    simpa using hcomp.unique (hasDerivAt_const (0 : ℝ) (f (L q)))
  · rw [fderiv_zero_of_not_differentiableAt hg, zero_apply]

theorem coordinateDeriv_singleton_comp_clm_of_map_single_eq_single {d₁ d₂ : ℕ}
    (L : cS d₁ →L[ℝ] cS d₂) {f : cS d₂ → E} {q : cS d₁} (i : Fin d₁) (j : Fin d₂)
    (hL : L (EuclideanSpace.single i 1) = EuclideanSpace.single j 1)
    (hf : DifferentiableAt ℝ f (L q)) : cD [i] (fun r ↦ f (L r)) q = cD [j] f (L q) := by
  rw [coordinateDeriv_singleton_comp_clm L i hf, hL, ← cd1]

theorem contDiffOn_coordinateDeriv_singleton {Ω : Set (cS d)} (hΩ : IsOpen Ω) {n : ℕ∞}
    {f : cS d → E} (hf : ContDiffOn ℝ (n + 1) f Ω) (i : Fin d) : ContDiffOn ℝ n (cD [i] f) Ω := by
  rw [show cD [i] f = (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single i 1)) ∘ fderiv ℝ f
    from funext fun q ↦ cd1 i f q]
  exact (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single i 1)).contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen hΩ le_rfl)

theorem coordinateDeriv_pair_comm_of_contDiffAt {f : cS d → E} {q : cS d}
    (hf : ContDiffAt ℝ 2 f q) (i j : Fin d) : cD [i] (cD [j] f) q = cD [j] (cD [i] f) q := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hstep (a b : Fin d) : cD [a] (cD [b] f) q =
      fderiv ℝ (fderiv ℝ f) q (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    rw [cd1, show cD [b] f =
      (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single b 1)) ∘ fderiv ℝ f from
      funext fun y ↦ cd1 b f y,
      ((ContinuousLinearMap.apply ℝ E (EuclideanSpace.single b 1)).hasFDerivAt.comp q
        hdf.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [hstep i j, hstep j i]
  exact hf.isSymmSndFDerivAt (n := 2) (by simp) (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)

theorem coordinateDeriv_pair_comm_of_contDiffOn {Ω : Set (cS d)} (hΩ : IsOpen Ω) {f : cS d → E}
    (hf : ContDiffOn ℝ 2 f Ω) {q : cS d} (hq : q ∈ Ω) (i j : Fin d) :
    cD [i] (cD [j] f) q = cD [j] (cD [i] f) q :=
  coordinateDeriv_pair_comm_of_contDiffAt (hf.contDiffAt (hΩ.mem_nhds hq)) i j
end CoordinateCalculus

/-! ### First-order dispersionless PDE systems -/
section Dispersionless
variable {d M N : ℕ}
local notation "MatSys" => Fin d → cS N → Matrix (Fin M) (Fin N) ℝ
/-- Residual vector $\sum_\mu A_\mu(u(q))\,\partial_\mu u(q)$ of a dispersionless PDE system. -/
def dispersionlessResidual (A : MatSys) (u : cS d → cS N) (q : cS d) : Fin M → ℝ :=
  ∑ μ : Fin d, (A μ (u q)).mulVec (fun j ↦ cD [μ] (fun r ↦ u r j) q)

theorem dispersionlessResidual_def (A : MatSys) (u : cS d → cS N) : dispersionlessResidual A u =
    fun q ↦ ∑ μ : Fin d, (A μ (u q)).mulVec (fun j ↦ cD [μ] (fun r ↦ u r j) q) := (rfl)

@[simp] theorem dispersionlessResidual_apply (A : MatSys) (u : cS d → cS N) (q : cS d) :
    dispersionlessResidual A u q =
      ∑ μ : Fin d, (A μ (u q)).mulVec (fun j ↦ cD [μ] (fun r ↦ u r j) q) := (rfl)

/-- Classical satisfaction of $\sum_\mu A_\mu(u)\,\partial_\mu u = 0$ on $\Omega$. -/
def IsDispersionlessSolutionOn (A : MatSys) (u : cS d → cS N) (Ω : Set (cS d)) : Prop :=
  ∀ q ∈ Ω, dispersionlessResidual A u q = 0

theorem isDispersionlessSolutionOn_def (A : MatSys) (u : cS d → cS N) (Ω : Set (cS d)) :
    IsDispersionlessSolutionOn A u Ω = (∀ q ∈ Ω, dispersionlessResidual A u q = 0) := (rfl)

theorem isDispersionlessSolutionOn_iff (A : MatSys) (u : cS d → cS N) (Ω : Set (cS d)) :
    IsDispersionlessSolutionOn A u Ω ↔ ∀ q ∈ Ω, dispersionlessResidual A u q = 0 := Iff.rfl

theorem IsDispersionlessSolutionOn.mono {A : MatSys} {u : cS d → cS N} {Ω₁ Ω₂ : Set (cS d)}
    (h : IsDispersionlessSolutionOn A u Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    IsDispersionlessSolutionOn A u Ω₁ := fun q hq ↦ h q (hsub hq)

theorem isDispersionlessSolutionOn_const (A : MatSys) (c : cS N) (Ω : Set (cS d)) :
    IsDispersionlessSolutionOn A (fun _ ↦ c) Ω := by
  intro q _; ext m
  simp [dispersionlessResidual_apply, Matrix.mulVec, dotProduct, coordinateDeriv_singleton_const]
end Dispersionless

/-! ### Positive-sign Darboux contact geometry on `ℝ × ℝ × ℝ` -/
section Darboux
local notation "R3" => ℝ × ℝ × ℝ
local notation "I3" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "dX" h:max q:max => deriv (fun x ↦ h (x, q.2.1, q.2.2)) q.1
local notation "dZ" h:max q:max => deriv (fun z ↦ h (q.1, z, q.2.2)) q.2.1
local notation "dP" h:max q:max => deriv (fun p ↦ h (q.1, q.2.1, p)) q.2.2
private def darbouxPlusCLE : R3 ≃L[ℝ] R3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q ↦ (-q.2.2, q.1, q.2.1), invFun := fun r ↦ (r.2.1, r.2.2, -r.1)
      left_inv := fun ⟨_, _, _⟩ ↦ by simp, right_inv := fun ⟨_, _, _⟩ ↦ by simp
      map_add' := fun ⟨_, _, _⟩ ⟨_, _, _⟩ ↦ by simp [add_comm]
      map_smul' := fun _ ⟨_, _, _⟩ ↦ by simp }

private def darbouxPlusCLM : R3 →L[ℝ] R3 := darbouxPlusCLE.toContinuousLinearMap

/-- Positive-sign Darboux contact one-form $\alpha = dz + p\,dx$ on $\mathbb{R}^3$. -/
def darbouxPlusContactForm : TauCeti.SmoothForm I3 R3 ℝ 1 :=
  TauCeti.SmoothForm.mpullback darbouxPlusCLM darbouxPlusCLM.contDiff.contMDiff
    TauCeti.standardContactForm

@[simp] theorem darbouxPlusContactForm_apply (q : R3) (v : TangentSpace I3 q) :
    darbouxPlusContactForm.1 q ![v] = v.2.1 + q.2.2 * v.1 := by
  have hv : (fun i : Fin 1 ↦ mfderiv I3 I3 darbouxPlusCLM q (![v] i)) =
      ![mfderiv I3 I3 darbouxPlusCLM q v] := by ext i; fin_cases i; rfl
  rw [darbouxPlusContactForm, TauCeti.SmoothForm.mpullback_apply, hv,
    TauCeti.standardContactForm_apply, darbouxPlusCLM.mfderiv_eq]
  change (darbouxPlusCLM v).2.2 - (darbouxPlusCLM q).1 * (darbouxPlusCLM v).2.1 = _
  simp [darbouxPlusCLM, darbouxPlusCLE]

private lemma mextDeriv_darbouxPlusContactForm_apply (q : R3) (v w : TangentSpace I3 q) :
    TauCeti.mextDeriv darbouxPlusContactForm.1 q ![v, w] = v.2.2 * w.1 - w.2.2 * v.1 := by
  have hd := TauCeti.SmoothForm.eval₂_mpullback darbouxPlusCLM darbouxPlusCLM.contDiff.contMDiff
    (TauCeti.mextDerivₗ I3 1 TauCeti.standardContactForm) q v w
  rw [← TauCeti.SmoothForm.mextDerivₗ_mpullback] at hd
  simp only [TauCeti.SmoothBundleForm.eval₂_apply, TauCeti.mextDerivₗ_apply] at hd
  change (TauCeti.mextDeriv (TauCeti.SmoothForm.mpullback darbouxPlusCLM
    darbouxPlusCLM.contDiff.contMDiff TauCeti.standardContactForm).1 q) ![v, w] = _
  rw [hd, TauCeti.mextDeriv_standardContactForm_apply, darbouxPlusCLM.mfderiv_eq]
  change (darbouxPlusCLM w).1 * (darbouxPlusCLM v).2.1 -
      (darbouxPlusCLM v).1 * (darbouxPlusCLM w).2.1 = _
  simp [darbouxPlusCLM, darbouxPlusCLE]; ring

theorem isContactForm_darbouxPlusContactForm : darbouxPlusContactForm.IsContactForm := by
  refine TauCeti.isContactForm_standardContactForm.mpullback darbouxPlusCLM
    darbouxPlusCLM.contDiff.contMDiff fun q ↦ ?_
  rw [darbouxPlusCLM.mfderiv_eq]; exact darbouxPlusCLE.bijective

theorem reebVectorField_darbouxPlusContactForm (q : R3) :
    darbouxPlusContactForm.reebVectorField q = ((0, 1, 0) : R3) := by
  have h := TauCeti.isContactForm_standardContactForm.mfderiv_reebVectorField_mpullback
    darbouxPlusCLM darbouxPlusCLM.contDiff.contMDiff
    (fun r ↦ by rw [darbouxPlusCLM.mfderiv_eq]; exact darbouxPlusCLE.bijective) q
  rw [darbouxPlusCLM.mfderiv_eq, TauCeti.reebVectorField_standardContactForm,
    TauCeti.standardReebField_apply] at h
  exact darbouxPlusCLE.injective (h.trans (by simp [darbouxPlusCLM, darbouxPlusCLE]; rfl))

/-- Coordinate contact Hamiltonian vector field $X_h = (h_p,\, h - p h_p,\, p h_z - h_x)$. -/
def darbouxContactHamiltonianVF (h : R3 → ℝ) (q : R3) : TangentSpace I3 q :=
  ((dP h q, h q - q.2.2 * dP h q, q.2.2 * dZ h q - dX h q) : R3)

theorem darbouxContactHamiltonianVF_def (h : R3 → ℝ) : darbouxContactHamiltonianVF h =
    fun q ↦ ((dP h q, h q - q.2.2 * dP h q, q.2.2 * dZ h q - dX h q) : R3) := (rfl)

@[simp] theorem darbouxContactHamiltonianVF_apply (h : R3 → ℝ) (q : R3) :
    (darbouxContactHamiltonianVF h q : R3) =
      (dP h q, h q - q.2.2 * dP h q, q.2.2 * dZ h q - dX h q) := (rfl)

private lemma mvfderiv_real3_apply {h : R3 → ℝ} {q : R3}
    (hh : DifferentiableAt ℝ h q) (v : TangentSpace I3 q) :
    mvfderiv I3 h q v = dX h q * (v : R3).1 + dZ h q * (v : R3).2.1 + dP h q * (v : R3).2.2 := by
  rw [TauCeti.mvfderiv_eq_fderiv_apply]
  have hx :=
    (hh.hasFDerivAt.comp q.1 (hasFDerivAt_prodMk_left q.1 (q.2.1, q.2.2))).hasDerivAt.deriv
  have hz := (hh.hasFDerivAt.comp q.2.1 ((hasFDerivAt_prodMk_right q.1 (q.2.1, q.2.2)).comp q.2.1
    (hasFDerivAt_prodMk_left q.2.1 q.2.2))).hasDerivAt.deriv
  have hp := (hh.hasFDerivAt.comp q.2.2 ((hasFDerivAt_prodMk_right q.1 (q.2.1, q.2.2)).comp q.2.2
    (hasFDerivAt_prodMk_right q.2.1 q.2.2))).hasDerivAt.deriv
  change fderiv ℝ h q v = deriv (h ∘ fun x ↦ (x, q.2.1, q.2.2)) q.1 * (v : R3).1 +
    deriv (h ∘ ((fun r ↦ (q.1, r)) ∘ fun z ↦ (z, q.2.2))) q.2.1 * (v : R3).2.1 +
    deriv (h ∘ ((fun r ↦ (q.1, r)) ∘ fun p ↦ (q.2.1, p))) q.2.2 * (v : R3).2.2
  rw [hx, hz, hp]
  have hv : (v : R3) = (v : R3).1 • ((1, (0 : ℝ × ℝ)) : R3) +
      (v : R3).2.1 • ((0, 1, 0) : R3) + (v : R3).2.2 • ((0, 0, 1) : R3) := by
    rcases v with ⟨_, _, _⟩; exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, smul_eq_mul]; ring

theorem isContactHamiltonianVectorField_darbouxPlusContactForm {h : R3 → ℝ}
    (hh : Differentiable ℝ h) :
    darbouxPlusContactForm.IsContactHamiltonianVectorField h (darbouxContactHamiltonianVF h) := by
  rw [TauCeti.SmoothForm.isContactHamiltonianVectorField_iff]; refine fun q ↦ ⟨?_, fun v ↦ ?_⟩
  · rw [darbouxPlusContactForm_apply]
    change (darbouxContactHamiltonianVF h q : R3).2.1 +
      q.2.2 * (darbouxContactHamiltonianVF h q : R3).1 = h q
    rw [darbouxContactHamiltonianVF_apply]; ring
  · rw [mextDeriv_darbouxPlusContactForm_apply, mvfderiv_real3_apply (hh q),
      mvfderiv_real3_apply (hh q), reebVectorField_darbouxPlusContactForm,
      darbouxPlusContactForm_apply]
    change (darbouxContactHamiltonianVF h q : R3).2.2 * (v : R3).1 -
      (v : R3).2.2 * (darbouxContactHamiltonianVF h q : R3).1 = _
    rw [darbouxContactHamiltonianVF_apply]
    simp only [mul_zero, mul_one, zero_add, add_zero]; ring

theorem contactHamiltonianVectorField_darbouxPlusContactForm {h : R3 → ℝ}
    (hh : Differentiable ℝ h) :
    darbouxPlusContactForm.contactHamiltonianVectorField h = darbouxContactHamiltonianVF h :=
  (isContactForm_darbouxPlusContactForm.isContactHamiltonianVectorField_iff_eq.mp
    (isContactHamiltonianVectorField_darbouxPlusContactForm hh)).symm

theorem jacobiBracket_darbouxPlusContactForm {f g : R3 → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (q : R3) :
    darbouxPlusContactForm.jacobiBracket f g q =
      dP f q * dX g q - dP g q * dX f q - q.2.2 * (dP f q * dZ g q - dP g q * dZ f q) +
        f q * dZ g q - g q * dZ f q := by
  rw [isContactForm_darbouxPlusContactForm.jacobiBracket_eq_mvfderiv,
    contactHamiltonianVectorField_darbouxPlusContactForm hf, mvfderiv_real3_apply (hg q),
    mvfderiv_real3_apply (hf q), reebVectorField_darbouxPlusContactForm,
    darbouxContactHamiltonianVF_apply]
  simp only [mul_zero, mul_one, zero_add, add_zero]; ring
end Darboux

/-! ### Contact Lax pairs on `TauCeti.CoordinateSpace 5` -/

/-- Contact vector operator $X_h(\chi) = h_p \chi_x + (p h_z - h_x)\chi_p + (h - p h_p)\chi_z$. -/
def contactVectorOp (h χ : cS 5 → ℝ) (q : cS 5) : ℝ :=
  cD [4] h q * cD [0] χ q + (q 4 * cD [2] h q - cD [0] h q) * cD [4] χ q +
    (h q - q 4 * cD [4] h q) * cD [2] χ q

theorem contactVectorOp_def (h χ : cS 5 → ℝ) : contactVectorOp h χ = fun q ↦
    cD [4] h q * cD [0] χ q + (q 4 * cD [2] h q - cD [0] h q) * cD [4] χ q +
      (h q - q 4 * cD [4] h q) * cD [2] χ q := (rfl)

@[simp] theorem contactVectorOp_apply (h χ : cS 5 → ℝ) (q : cS 5) : contactVectorOp h χ q =
    cD [4] h q * cD [0] χ q + (q 4 * cD [2] h q - cD [0] h q) * cD [4] χ q +
      (h q - q 4 * cD [4] h q) * cD [2] χ q := (rfl)

/-- Contact bracket $\{f, g\}_c = f_p g_x - g_p f_x - p(f_p g_z - g_p f_z) + f g_z - g f_z$. -/
def contactBracket (f g : cS 5 → ℝ) (q : cS 5) : ℝ :=
  cD [4] f q * cD [0] g q - cD [4] g q * cD [0] f q -
    q 4 * (cD [4] f q * cD [2] g q - cD [4] g q * cD [2] f q) +
    f q * cD [2] g q - g q * cD [2] f q

theorem contactBracket_def (f g : cS 5 → ℝ) : contactBracket f g = fun q ↦
    cD [4] f q * cD [0] g q - cD [4] g q * cD [0] f q -
      q 4 * (cD [4] f q * cD [2] g q - cD [4] g q * cD [2] f q) +
      f q * cD [2] g q - g q * cD [2] f q := (rfl)

@[simp] theorem contactBracket_apply (f g : cS 5 → ℝ) (q : cS 5) : contactBracket f g q =
    cD [4] f q * cD [0] g q - cD [4] g q * cD [0] f q -
      q 4 * (cD [4] f q * cD [2] g q - cD [4] g q * cD [2] f q) +
      f q * cD [2] g q - g q * cD [2] f q := (rfl)

theorem contactBracket_self (f : cS 5 → ℝ) (q : cS 5) : contactBracket f f q = 0 := by
  simp only [contactBracket_apply]; ring

theorem contactBracket_swap (f g : cS 5 → ℝ) (q : cS 5) :
    contactBracket f g q = -contactBracket g f q := by simp only [contactBracket_apply]; ring

theorem contactVectorOp_recovery (h : cS 5 → ℝ) (q : cS 5) :
    contactVectorOp h (fun r ↦ r 2) q + q 4 * contactVectorOp h (fun r ↦ r 0) q = h q := by
  simp only [contactVectorOp_apply, coordinateDeriv_singleton_coord]; norm_num

/-- First contact Lax operator $L_f(\chi) = \partial_y \chi - X_f(\chi)$. -/
def contactLaxL (f χ : cS 5 → ℝ) (q : cS 5) : ℝ := cD [1] χ q - contactVectorOp f χ q

theorem contactLaxL_def (f χ : cS 5 → ℝ) :
    contactLaxL f χ = fun q ↦ cD [1] χ q - contactVectorOp f χ q := (rfl)

@[simp] theorem contactLaxL_apply (f χ : cS 5 → ℝ) (q : cS 5) :
    contactLaxL f χ q = cD [1] χ q - contactVectorOp f χ q := (rfl)

/-- Second contact Lax operator $M_g(\chi) = \partial_t \chi - X_g(\chi)$. -/
def contactLaxM (g χ : cS 5 → ℝ) (q : cS 5) : ℝ := cD [3] χ q - contactVectorOp g χ q

theorem contactLaxM_def (g χ : cS 5 → ℝ) :
    contactLaxM g χ = fun q ↦ cD [3] χ q - contactVectorOp g χ q := (rfl)

@[simp] theorem contactLaxM_apply (g χ : cS 5 → ℝ) (q : cS 5) :
    contactLaxM g χ q = cD [3] χ q - contactVectorOp g χ q := (rfl)

/-- Contact zero-curvature functional $\partial_t f - \partial_y g + \{f, g\}_c$. -/
def contactZeroCurvature (f g : cS 5 → ℝ) (q : cS 5) : ℝ :=
  cD [3] f q - cD [1] g q + contactBracket f g q

theorem contactZeroCurvature_def (f g : cS 5 → ℝ) :
    contactZeroCurvature f g = fun q ↦ cD [3] f q - cD [1] g q + contactBracket f g q := (rfl)

@[simp] theorem contactZeroCurvature_apply (f g : cS 5 → ℝ) (q : cS 5) :
    contactZeroCurvature f g q = cD [3] f q - cD [1] g q + contactBracket f g q := (rfl)

/-- Local $C^2$ operator compatibility $[L_f, M_g]\chi = 0$ on $\Omega \subseteq \mathbb{R}^5$. -/
def IsCompatibleContactLaxPairOn (f g : cS 5 → ℝ) (Ω : Set (cS 5)) : Prop :=
  ∀ χ : cS 5 → ℝ, ContDiffOn ℝ 2 χ Ω →
    ∀ q ∈ Ω, contactLaxL f (contactLaxM g χ) q = contactLaxM g (contactLaxL f χ) q

theorem isCompatibleContactLaxPairOn_def (f g : cS 5 → ℝ) (Ω : Set (cS 5)) :
    IsCompatibleContactLaxPairOn f g Ω = (∀ χ : cS 5 → ℝ, ContDiffOn ℝ 2 χ Ω →
      ∀ q ∈ Ω, contactLaxL f (contactLaxM g χ) q = contactLaxM g (contactLaxL f χ) q) := (rfl)

theorem isCompatibleContactLaxPairOn_iff_lax_comm (f g : cS 5 → ℝ) (Ω : Set (cS 5)) :
    IsCompatibleContactLaxPairOn f g Ω ↔ ∀ χ : cS 5 → ℝ, ContDiffOn ℝ 2 χ Ω →
      ∀ q ∈ Ω, contactLaxL f (contactLaxM g χ) q = contactLaxM g (contactLaxL f χ) q := Iff.rfl

private lemma diffAt_of_c2 {d : ℕ} {Ω : Set (cS d)} (hΩ : IsOpen Ω) {f : cS d → ℝ}
    (hf : ContDiffOn ℝ 2 f Ω) {q : cS d} (hq : q ∈ Ω) : DifferentiableAt ℝ f q :=
  (hf.contDiffAt (hΩ.mem_nhds hq)).differentiableAt two_ne_zero

private lemma diffAt_cd_of_c2 {d : ℕ} {Ω : Set (cS d)} (hΩ : IsOpen Ω) {f : cS d → ℝ}
    (hf : ContDiffOn ℝ 2 f Ω) (i : Fin d) {q : cS d} (hq : q ∈ Ω) :
    DifferentiableAt ℝ (cD [i] f) q :=
  ((contDiffOn_coordinateDeriv_singleton hΩ (n := 1)
    ((by norm_num : ((1 : ℕ∞) + 1 : WithTop ℕ∞) = 2) ▸ hf) i).contDiffAt
    (hΩ.mem_nhds hq)).differentiableAt one_ne_zero

private lemma diffAt_contactVectorOp {Ω : Set (cS 5)} (hΩ : IsOpen Ω) {h χ : cS 5 → ℝ}
    (hh : ContDiffOn ℝ 2 h Ω) (hχ : ContDiffOn ℝ 2 χ Ω) {q : cS 5} (hq : q ∈ Ω) :
    DifferentiableAt ℝ (contactVectorOp h χ) q := by
  have hp : DifferentiableAt ℝ (fun r : cS 5 ↦ r 4) q := (coordCLM 5 4).differentiableAt
  have d := @diffAt_cd_of_c2 5 Ω hΩ; rw [contactVectorOp_def]
  exact (((d hh 4 hq).fun_mul (d hχ 0 hq)).fun_add (((hp.fun_mul (d hh 2 hq)).fun_sub
    (d hh 0 hq)).fun_mul (d hχ 4 hq))).fun_add
    (((diffAt_of_c2 hΩ hh hq).fun_sub (hp.fun_mul (d hh 4 hq))).fun_mul (d hχ 2 hq))

private lemma cd_contactVectorOp {Ω : Set (cS 5)} (hΩ : IsOpen Ω) {h χ : cS 5 → ℝ}
    (hh : ContDiffOn ℝ 2 h Ω) (hχ : ContDiffOn ℝ 2 χ Ω) {q : cS 5} (hq : q ∈ Ω) (μ : Fin 5) :
    cD [μ] (contactVectorOp h χ) q = cD [μ] (cD [4] h) q * cD [0] χ q +
      cD [4] h q * cD [μ] (cD [0] χ) q + (((if (4 : Fin 5) = μ then (1 : ℝ) else 0) * cD [2] h q +
        q 4 * cD [μ] (cD [2] h) q - cD [μ] (cD [0] h) q) * cD [4] χ q +
        (q 4 * cD [2] h q - cD [0] h q) * cD [μ] (cD [4] χ) q) +
      ((cD [μ] h q - ((if (4 : Fin 5) = μ then (1 : ℝ) else 0) * cD [4] h q +
        q 4 * cD [μ] (cD [4] h) q)) * cD [2] χ q +
        (h q - q 4 * cD [4] h q) * cD [μ] (cD [2] χ) q) := by
  have hh0 := diffAt_of_c2 hΩ hh hq; have d := @diffAt_cd_of_c2 5 Ω hΩ
  have hp : DifferentiableAt ℝ (fun r : cS 5 ↦ r 4) q := (coordCLM 5 4).differentiableAt
  have d0h := d hh 0 hq; have d2h := d hh 2 hq; have d4h := d hh 4 hq
  have d0c := d hχ 0 hq; have d2c := d hχ 2 hq; have d4c := d hχ 4 hq
  have cA := @coordinateDeriv_singleton_add 5 ℝ _ _
  have cB := @coordinateDeriv_singleton_sub 5 ℝ _ _; have cM := @coordinateDeriv_singleton_mul 5
  rw [contactVectorOp_def, cA μ ((d4h.fun_mul d0c).fun_add (((hp.fun_mul d2h).fun_sub d0h).fun_mul
    d4c)) ((hh0.fun_sub (hp.fun_mul d4h)).fun_mul d2c), cA μ (d4h.fun_mul d0c)
    (((hp.fun_mul d2h).fun_sub d0h).fun_mul d4c), cM μ d4h d0c,
    cM μ ((hp.fun_mul d2h).fun_sub d0h) d4c, cB μ (hp.fun_mul d2h) d0h, cM μ hp d2h,
    cM μ (hh0.fun_sub (hp.fun_mul d4h)) d2c, cB μ hh0 (hp.fun_mul d4h), cM μ hp d4h,
    coordinateDeriv_singleton_coord μ 4 q]

theorem contactVectorOp_commutator {f g χ : cS 5 → ℝ} {Ω : Set (cS 5)} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 2 f Ω) (hg : ContDiffOn ℝ 2 g Ω) (hχ : ContDiffOn ℝ 2 χ Ω)
    {q : cS 5} (hq : q ∈ Ω) :
    contactVectorOp f (contactVectorOp g χ) q - contactVectorOp g (contactVectorOp f χ) q =
      contactVectorOp (contactBracket f g) χ q := by
  have cm := @coordinateDeriv_pair_comm_of_contDiffOn 5 ℝ _ _ Ω hΩ
  have hf0 := diffAt_of_c2 hΩ hf hq; have hg0 := diffAt_of_c2 hΩ hg hq
  have hp : DifferentiableAt ℝ (fun r : cS 5 ↦ r 4) q := (coordCLM 5 4).differentiableAt
  have d := @diffAt_cd_of_c2 5 Ω hΩ; have d0f := d hf 0 hq; have d2f := d hf 2 hq
  have d4f := d hf 4 hq; have d0g := d hg 0 hq; have d2g := d hg 2 hq; have d4g := d hg 4 hq
  have hfg2 := (d4f.fun_mul d2g).fun_sub (d4g.fun_mul d2f)
  have cA := @coordinateDeriv_singleton_add 5 ℝ _ _
  have cB := @coordinateDeriv_singleton_sub 5 ℝ _ _; have cM := @coordinateDeriv_singleton_mul 5
  simp only [contactVectorOp_apply]
  rw [cd_contactVectorOp hΩ hg hχ hq 0, cd_contactVectorOp hΩ hg hχ hq 4,
    cd_contactVectorOp hΩ hg hχ hq 2, cd_contactVectorOp hΩ hf hχ hq 0,
    cd_contactVectorOp hΩ hf hχ hq 4, cd_contactVectorOp hΩ hf hχ hq 2]
  simp only [contactBracket_def, fun μ ↦ cB μ ((((d4f.fun_mul d0g).fun_sub
    (d4g.fun_mul d0f)).fun_sub (hp.fun_mul hfg2)).fun_add (hf0.fun_mul d2g)) (hg0.fun_mul d2f),
    fun μ ↦ cA μ (((d4f.fun_mul d0g).fun_sub (d4g.fun_mul d0f)).fun_sub (hp.fun_mul hfg2))
      (hf0.fun_mul d2g), fun μ ↦ cB μ ((d4f.fun_mul d0g).fun_sub (d4g.fun_mul d0f))
      (hp.fun_mul hfg2), fun μ ↦ cB μ (d4f.fun_mul d0g) (d4g.fun_mul d0f),
    fun μ ↦ cM μ d4f d0g, fun μ ↦ cM μ d4g d0f, fun μ ↦ cM μ hp hfg2,
    fun μ ↦ cB μ (d4f.fun_mul d2g) (d4g.fun_mul d2f), fun μ ↦ cM μ d4f d2g,
    fun μ ↦ cM μ d4g d2f, fun μ ↦ cM μ hf0 d2g, fun μ ↦ cM μ hg0 d2f,
    fun μ ↦ coordinateDeriv_singleton_coord μ 4 q]; norm_num
  rw [cm hf hq 4 0, cm hf hq 4 2, cm hf hq 2 0, cm hg hq 4 0, cm hg hq 4 2, cm hg hq 2 0,
    cm hχ hq 4 0, cm hχ hq 4 2, cm hχ hq 2 0]; ring

theorem contactLax_commutator {f g χ : cS 5 → ℝ} {Ω : Set (cS 5)} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 2 f Ω) (hg : ContDiffOn ℝ 2 g Ω) (hχ : ContDiffOn ℝ 2 χ Ω)
    {q : cS 5} (hq : q ∈ Ω) :
    contactLaxL f (contactLaxM g χ) q - contactLaxM g (contactLaxL f χ) q =
      contactVectorOp (contactZeroCurvature f g) χ q := by
  have d := @diffAt_cd_of_c2 5 Ω hΩ; have d1c := d hχ 1 hq; have d3c := d hχ 3 hq
  have dXg := diffAt_contactVectorOp hΩ hg hχ hq; have dXf := diffAt_contactVectorOp hΩ hf hχ hq
  have d3f := d hf 3 hq; have d1g := d hg 1 hq
  have hp : DifferentiableAt ℝ (fun r : cS 5 ↦ r 4) q := (coordCLM 5 4).differentiableAt
  have dbr : DifferentiableAt ℝ (contactBracket f g) q := by
    rw [contactBracket_def]
    exact (((((d hf 4 hq).fun_mul (d hg 0 hq)).fun_sub ((d hg 4 hq).fun_mul (d hf 0 hq))).fun_sub
      (hp.fun_mul (((d hf 4 hq).fun_mul (d hg 2 hq)).fun_sub ((d hg 4 hq).fun_mul
        (d hf 2 hq))))).fun_add ((diffAt_of_c2 hΩ hf hq).fun_mul (d hg 2 hq))).fun_sub
      ((diffAt_of_c2 hΩ hg hq).fun_mul (d hf 2 hq))
  have hne {h : cS 5 → ℝ} (hh : ContDiffOn ℝ 2 h Ω) {μ : Fin 5} (hμ : (4 : Fin 5) ≠ μ) :
      cD [μ] (contactVectorOp h χ) q =
        contactVectorOp (cD [μ] h) χ q + contactVectorOp h (cD [μ] χ) q := by
    rw [cd_contactVectorOp hΩ hh hχ hq μ, ite_eq_right_iff.mpr fun e ↦ absurd e hμ]
    simp only [zero_mul, zero_add, contactVectorOp_apply,
      coordinateDeriv_pair_comm_of_contDiffOn hΩ hh hq μ,
      coordinateDeriv_pair_comm_of_contDiffOn hΩ hχ hq μ]; ring
  have hrsub (h : cS 5 → ℝ) {u₁ u₂ : cS 5 → ℝ} (hu₁ : DifferentiableAt ℝ u₁ q)
      (hu₂ : DifferentiableAt ℝ u₂ q) : contactVectorOp h (fun r ↦ u₁ r - u₂ r) q =
        contactVectorOp h u₁ q - contactVectorOp h u₂ q := by
    simp only [contactVectorOp_apply, coordinateDeriv_singleton_sub _ hu₁ hu₂]; ring
  have cA := @coordinateDeriv_singleton_add 5 ℝ _ _
  have cB := @coordinateDeriv_singleton_sub 5 ℝ _ _
  rw [contactLaxL_apply, contactLaxM_apply, contactLaxM_def, contactLaxL_def, cB 1 d3c dXg,
    cB 3 d1c dXf, hrsub f d3c dXg, hrsub g d1c dXf, hne hg (by decide), hne hf (by decide),
    coordinateDeriv_pair_comm_of_contDiffOn hΩ hχ hq 1 3]
  have hlin : contactVectorOp (contactZeroCurvature f g) χ q =
      contactVectorOp (cD [3] f) χ q - contactVectorOp (cD [1] g) χ q +
        contactVectorOp (contactBracket f g) χ q := by
    rw [contactVectorOp_apply, contactZeroCurvature_def, cA 4 (d3f.fun_sub d1g) dbr,
      cA 2 (d3f.fun_sub d1g) dbr, cA 0 (d3f.fun_sub d1g) dbr, cB 4 d3f d1g, cB 2 d3f d1g,
      cB 0 d3f d1g]; simp only [contactVectorOp_apply]; ring
  rw [hlin, ← contactVectorOp_commutator hΩ hf hg hχ hq]; ring

/-- **Sergyeyev's Contact Lax Compatibility Theorem.** -/
theorem isCompatibleContactLaxPairOn_iff {f g : cS 5 → ℝ} {Ω : Set (cS 5)} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 2 f Ω) (hg : ContDiffOn ℝ 2 g Ω) :
    IsCompatibleContactLaxPairOn f g Ω ↔ ∀ q ∈ Ω, contactZeroCurvature f g q = 0 := by
  constructor
  · intro hcompat q hq
    have hc0 : ContDiffOn ℝ 2 (fun r : cS 5 ↦ r 0) Ω := (coordCLM 5 0).contDiff.contDiffOn
    have hc2 : ContDiffOn ℝ 2 (fun r : cS 5 ↦ r 2) Ω := (coordCLM 5 2).contDiff.contDiffOn
    have hz0 : contactVectorOp (contactZeroCurvature f g) (fun r ↦ r 0) q = 0 := by
      rw [← contactLax_commutator hΩ hf hg hc0 hq, sub_eq_zero]; exact hcompat _ hc0 q hq
    have hz2 : contactVectorOp (contactZeroCurvature f g) (fun r ↦ r 2) q = 0 := by
      rw [← contactLax_commutator hΩ hf hg hc2 hq, sub_eq_zero]; exact hcompat _ hc2 q hq
    rw [← contactVectorOp_recovery (contactZeroCurvature f g) q, hz2, hz0]; ring
  · intro hz χ hχ q hq; rw [← sub_eq_zero, contactLax_commutator hΩ hf hg hχ hq]
    have hev : contactZeroCurvature f g =ᶠ[nhds q] (0 : cS 5 → ℝ) :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hq) fun r hr ↦ hz r hr
    have hd (i : Fin 5) : cD [i] (contactZeroCurvature f g) q = 0 := by
      simpa using (hev.coordinateDeriv [i]).eq_of_nhds
    rw [contactVectorOp_apply, hz q hq, hd 0, hd 2, hd 4]; ring

/-! ### Chain-rule zero-curvature expansion and `(2+1)`D symplectic Hamiltonian reduction -/

/-- Continuous linear spacetime projection $(x, y, z, t, p) \mapsto (x, y, z, t)$. -/
def spacetimeProj : cS 5 →L[ℝ] cS 4 := mkCoordCLM fun i : Fin 4 ↦ coordCLM 5 i.castSucc

theorem spacetimeProj_def (q : cS 5) : spacetimeProj q = WithLp.toLp 2 ![q 0, q 1, q 2, q 3] := by
  ext i; fin_cases i <;> rfl

theorem spacetimeProj_apply (q : cS 5) (i : Fin 4) : spacetimeProj q i = q i.castSucc := (rfl)

@[simp] theorem spacetimeProj_apply_zero (q : cS 5) : spacetimeProj q 0 = q 0 := (rfl)

@[simp] theorem spacetimeProj_apply_one (q : cS 5) : spacetimeProj q 1 = q 1 := (rfl)

@[simp] theorem spacetimeProj_apply_two (q : cS 5) : spacetimeProj q 2 = q 2 := (rfl)

@[simp] theorem spacetimeProj_apply_three (q : cS 5) : spacetimeProj q 3 = q 3 := (rfl)

section ChainRule
local notation "stP" q:max => spacetimeProj q
private lemma comp_state_spacetime {N : ℕ} {F : ℝ × cS N → ℝ} {u : cS 4 → cS N} {q : cS 5}
    (hF : DifferentiableAt ℝ F (q 4, u (stP q))) (hu : DifferentiableAt ℝ u (stP q)) (μ : Fin 4) :
    cD [μ.castSucc] (fun r ↦ F (r 4, u (stP r))) q =
      ∑ i : Fin N, cD [i] (fun w ↦ F (q 4, w)) (u (stP q)) * cD [μ] (fun s ↦ u s i) (stP q) := by
  have hs : spacetimeProj (EuclideanSpace.single μ.castSucc 1) = EuclideanSpace.single μ 1 := by
    ext i; simp [spacetimeProj_apply, Fin.castSucc_inj]
  have hcomp := hF.hasFDerivAt.comp q
    ((coordCLM 5 4).hasFDerivAt.prodMk (hu.hasFDerivAt.comp q spacetimeProj.hasFDerivAt))
  rw [cd1]; change fderiv ℝ (F ∘ fun r ↦ (coordCLM 5 4 r, (u ∘ spacetimeProj) r)) q _ = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, hs, show coordCLM 5 4 (EuclideanSpace.single μ.castSucc 1) = 0
      by fin_cases μ <;> simp [coordCLM]]
  set U := u (stP q); let L := (fderiv ℝ F (q 4, U)).comp (ContinuousLinearMap.inr ℝ ℝ (cS N))
  set v : cS N := fderiv ℝ u (stP q) (EuclideanSpace.single μ 1)
  change L v = _; rw [L.apply_eq_sum_single v]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hv : v i = cD [μ] (fun s ↦ u s i) (stP q) := by
    rw [cd1]; change (coordCLM N i ∘ fderiv ℝ u (stP q)) _ = fderiv ℝ (coordCLM N i ∘ u) (stP q) _
    rw [((coordCLM N i).hasFDerivAt.comp (stP q) hu.hasFDerivAt).fderiv]; rfl
  have hFi : L (EuclideanSpace.single i 1) = cD [i] (fun w ↦ F (q 4, w)) U := by
    rw [cd1]; change L _ = fderiv ℝ (F ∘ fun w ↦ (q 4, w)) U _
    rw [(hF.hasFDerivAt.comp U (hasFDerivAt_prodMk_right (q 4) U)).fderiv]
  rw [hv, hFi, smul_eq_mul, mul_comm]

private lemma comp_state_spectral {N : ℕ} {F : ℝ × cS N → ℝ} {u : cS 4 → cS N} {q : cS 5}
    (hF : DifferentiableAt ℝ F (q 4, u (stP q))) (hu : DifferentiableAt ℝ u (stP q)) :
    cD [4] (fun r ↦ F (r 4, u (stP r))) q = deriv (fun p ↦ F (p, u (stP q))) (q 4) := by
  have hs4 : spacetimeProj (EuclideanSpace.single 4 1) = 0 := by
    ext i; fin_cases i <;> simp [spacetimeProj_apply]
  have hcomp := hF.hasFDerivAt.comp q
    ((coordCLM 5 4).hasFDerivAt.prodMk (hu.hasFDerivAt.comp q spacetimeProj.hasFDerivAt))
  have hslice :=
    (hF.hasFDerivAt.comp (q 4) (hasFDerivAt_prodMk_left (q 4) (u (stP q)))).hasDerivAt.deriv
  rw [cd1]; change fderiv ℝ (F ∘ fun r ↦ (coordCLM 5 4 r, (u ∘ spacetimeProj) r)) q _ =
    deriv (F ∘ fun p ↦ (p, u (stP q))) (q 4)
  rw [hcomp.fderiv, hslice, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, hs4, map_zero,
    show coordCLM 5 4 (EuclideanSpace.single 4 1) = 1 by simp [coordCLM]]; rfl

theorem contactZeroCurvature_comp_state {N : ℕ} {F G : ℝ × cS N → ℝ} {u : cS 4 → cS N} {q : cS 5}
    (hF : DifferentiableAt ℝ F (q 4, u (stP q))) (hG : DifferentiableAt ℝ G (q 4, u (stP q)))
    (hu : DifferentiableAt ℝ u (stP q)) :
    contactZeroCurvature (fun r ↦ F (r 4, u (stP r))) (fun r ↦ G (r 4, u (stP r))) q =
      ∑ i : Fin N, (cD [i] (fun w ↦ F (q 4, w)) (u (stP q)) * cD [3] (fun s ↦ u s i) (stP q) -
        cD [i] (fun w ↦ G (q 4, w)) (u (stP q)) * cD [1] (fun s ↦ u s i) (stP q) +
        (deriv (fun p ↦ F (p, u (stP q))) (q 4) * cD [i] (fun w ↦ G (q 4, w)) (u (stP q)) -
          deriv (fun p ↦ G (p, u (stP q))) (q 4) * cD [i] (fun w ↦ F (q 4, w)) (u (stP q))) *
          cD [0] (fun s ↦ u s i) (stP q) +
        ((F (q 4, u (stP q)) - q 4 * deriv (fun p ↦ F (p, u (stP q))) (q 4)) *
            cD [i] (fun w ↦ G (q 4, w)) (u (stP q)) -
          (G (q 4, u (stP q)) - q 4 * deriv (fun p ↦ G (p, u (stP q))) (q 4)) *
            cD [i] (fun w ↦ F (q 4, w)) (u (stP q))) * cD [2] (fun s ↦ u s i) (stP q)) := by
  have hF3 := comp_state_spacetime hF hu 3; change cD [3] _ q = _ at hF3
  have hG1 := comp_state_spacetime hG hu 1; change cD [1] _ q = _ at hG1
  have hF0 := comp_state_spacetime hF hu 0; change cD [0] _ q = _ at hF0
  have hG0 := comp_state_spacetime hG hu 0; change cD [0] _ q = _ at hG0
  have hF2 := comp_state_spacetime hF hu 2; change cD [2] _ q = _ at hF2
  have hG2 := comp_state_spacetime hG hu 2; change cD [2] _ q = _ at hG2
  rw [contactZeroCurvature_apply, contactBracket_apply, hF3, hG1, hF0, hG0, hF2, hG2,
    comp_state_spectral hF hu, comp_state_spectral hG hu]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
end ChainRule

/-- Symplectic Hamiltonian vector operator $\tilde{X}_h(\chi) = h_p \chi_x - h_x \chi_p$. -/
def hamiltonianVectorOp (h χ : cS 4 → ℝ) (q : cS 4) : ℝ :=
  cD [3] h q * cD [0] χ q - cD [0] h q * cD [3] χ q

theorem hamiltonianVectorOp_def (h χ : cS 4 → ℝ) :
    hamiltonianVectorOp h χ = fun q ↦ cD [3] h q * cD [0] χ q - cD [0] h q * cD [3] χ q := (rfl)

@[simp] theorem hamiltonianVectorOp_apply (h χ : cS 4 → ℝ) (q : cS 4) :
    hamiltonianVectorOp h χ q = cD [3] h q * cD [0] χ q - cD [0] h q * cD [3] χ q := (rfl)

/-- Canonical $(p, x)$ Poisson bracket $\{f, g\}_{p,x} = f_p g_x - g_p f_x$ on $\mathbb{R}^4$. -/
def poissonBracketXP (f g : cS 4 → ℝ) (q : cS 4) : ℝ :=
  cD [3] f q * cD [0] g q - cD [3] g q * cD [0] f q

theorem poissonBracketXP_def (f g : cS 4 → ℝ) :
    poissonBracketXP f g = fun q ↦ cD [3] f q * cD [0] g q - cD [3] g q * cD [0] f q := (rfl)

@[simp] theorem poissonBracketXP_apply (f g : cS 4 → ℝ) (q : cS 4) :
    poissonBracketXP f g q = cD [3] f q * cD [0] g q - cD [3] g q * cD [0] f q := (rfl)

/-- First $(2+1)$D symplectic Lax operator $\partial_y \chi - \tilde{X}_f(\chi)$. -/
def hamiltonianLaxL (f χ : cS 4 → ℝ) (q : cS 4) : ℝ := cD [1] χ q - hamiltonianVectorOp f χ q

theorem hamiltonianLaxL_def (f χ : cS 4 → ℝ) :
    hamiltonianLaxL f χ = fun q ↦ cD [1] χ q - hamiltonianVectorOp f χ q := (rfl)

@[simp] theorem hamiltonianLaxL_apply (f χ : cS 4 → ℝ) (q : cS 4) :
    hamiltonianLaxL f χ q = cD [1] χ q - hamiltonianVectorOp f χ q := (rfl)

/-- Second $(2+1)$D symplectic Lax operator $\partial_t \chi - \tilde{X}_g(\chi)$. -/
def hamiltonianLaxM (g χ : cS 4 → ℝ) (q : cS 4) : ℝ := cD [2] χ q - hamiltonianVectorOp g χ q

theorem hamiltonianLaxM_def (g χ : cS 4 → ℝ) :
    hamiltonianLaxM g χ = fun q ↦ cD [2] χ q - hamiltonianVectorOp g χ q := (rfl)

@[simp] theorem hamiltonianLaxM_apply (g χ : cS 4 → ℝ) (q : cS 4) :
    hamiltonianLaxM g χ q = cD [2] χ q - hamiltonianVectorOp g χ q := (rfl)

/-- Symplectic zero-curvature functional $\partial_t f - \partial_y g + \{f, g\}_{p,x}$. -/
def hamiltonianZeroCurvature (f g : cS 4 → ℝ) (q : cS 4) : ℝ :=
  cD [2] f q - cD [1] g q + poissonBracketXP f g q

theorem hamiltonianZeroCurvature_def (f g : cS 4 → ℝ) : hamiltonianZeroCurvature f g =
    fun q ↦ cD [2] f q - cD [1] g q + poissonBracketXP f g q := (rfl)

@[simp] theorem hamiltonianZeroCurvature_apply (f g : cS 4 → ℝ) (q : cS 4) :
    hamiltonianZeroCurvature f g q = cD [2] f q - cD [1] g q + poissonBracketXP f g q := (rfl)

/-- Local $C^2$ compatibility $[\tilde{L}_f, \tilde{M}_g]\chi = 0$ on $\Omega_4$. -/
def IsCompatibleHamiltonianLaxPairOn (f g : cS 4 → ℝ) (Ω₄ : Set (cS 4)) : Prop :=
  ∀ χ : cS 4 → ℝ, ContDiffOn ℝ 2 χ Ω₄ → ∀ q ∈ Ω₄,
    hamiltonianLaxL f (hamiltonianLaxM g χ) q = hamiltonianLaxM g (hamiltonianLaxL f χ) q

theorem isCompatibleHamiltonianLaxPairOn_def (f g : cS 4 → ℝ) (Ω₄ : Set (cS 4)) :
    IsCompatibleHamiltonianLaxPairOn f g Ω₄ = (∀ χ : cS 4 → ℝ, ContDiffOn ℝ 2 χ Ω₄ → ∀ q ∈ Ω₄,
      hamiltonianLaxL f (hamiltonianLaxM g χ) q =
        hamiltonianLaxM g (hamiltonianLaxL f χ) q) := (rfl)

theorem isCompatibleHamiltonianLaxPairOn_iff_lax_comm (f g : cS 4 → ℝ) (Ω₄ : Set (cS 4)) :
    IsCompatibleHamiltonianLaxPairOn f g Ω₄ ↔ ∀ χ : cS 4 → ℝ, ContDiffOn ℝ 2 χ Ω₄ → ∀ q ∈ Ω₄,
      hamiltonianLaxL f (hamiltonianLaxM g χ) q =
        hamiltonianLaxM g (hamiltonianLaxL f χ) q := Iff.rfl

/-- Continuous linear projection $(x, y, z, t, p) \mapsto (x, y, t, p)$ forgetting $z$. -/
def dropZSpectralProj : cS 5 →L[ℝ] cS 4 :=
  mkCoordCLM ![coordCLM 5 0, coordCLM 5 1, coordCLM 5 3, coordCLM 5 4]

theorem dropZSpectralProj_def (q : cS 5) :
    dropZSpectralProj q = WithLp.toLp 2 ![q 0, q 1, q 3, q 4] := by ext i; fin_cases i <;> rfl

@[simp] theorem dropZSpectralProj_apply_zero (q : cS 5) : dropZSpectralProj q 0 = q 0 := (rfl)

@[simp] theorem dropZSpectralProj_apply_one (q : cS 5) : dropZSpectralProj q 1 = q 1 := (rfl)

@[simp] theorem dropZSpectralProj_apply_two (q : cS 5) : dropZSpectralProj q 2 = q 3 := (rfl)

@[simp] theorem dropZSpectralProj_apply_three (q : cS 5) : dropZSpectralProj q 3 = q 4 := (rfl)

theorem hamiltonianLax_commutator {f₀ g₀ χ : cS 4 → ℝ} {Ω₄ : Set (cS 4)} (hΩ₄ : IsOpen Ω₄)
    (hf₀ : ContDiffOn ℝ 2 f₀ Ω₄) (hg₀ : ContDiffOn ℝ 2 g₀ Ω₄) (hχ : ContDiffOn ℝ 2 χ Ω₄)
    {q : cS 4} (hq : q ∈ Ω₄) :
    hamiltonianLaxL f₀ (hamiltonianLaxM g₀ χ) q - hamiltonianLaxM g₀ (hamiltonianLaxL f₀ χ) q =
      hamiltonianVectorOp (hamiltonianZeroCurvature f₀ g₀) χ q := by
  have cm := @coordinateDeriv_pair_comm_of_contDiffOn 4 ℝ _ _ Ω₄ hΩ₄
  have d := @diffAt_cd_of_c2 4 Ω₄ hΩ₄; have d1c := d hχ 1 hq; have d2c := d hχ 2 hq
  have d0c := d hχ 0 hq; have d3c := d hχ 3 hq; have d0f := d hf₀ 0 hq; have d3f := d hf₀ 3 hq
  have d2f := d hf₀ 2 hq; have d1g := d hg₀ 1 hq; have d0g := d hg₀ 0 hq; have d3g := d hg₀ 3 hq
  have dXg : DifferentiableAt ℝ (hamiltonianVectorOp g₀ χ) q := by
    rw [hamiltonianVectorOp_def]; exact (d3g.fun_mul d0c).fun_sub (d0g.fun_mul d3c)
  have dXf : DifferentiableAt ℝ (hamiltonianVectorOp f₀ χ) q := by
    rw [hamiltonianVectorOp_def]; exact (d3f.fun_mul d0c).fun_sub (d0f.fun_mul d3c)
  have dpb : DifferentiableAt ℝ (poissonBracketXP f₀ g₀) q := by
    rw [poissonBracketXP_def]; exact (d3f.fun_mul d0g).fun_sub (d3g.fun_mul d0f)
  have cA := @coordinateDeriv_singleton_add 4 ℝ _ _
  have cB := @coordinateDeriv_singleton_sub 4 ℝ _ _; have cM := @coordinateDeriv_singleton_mul 4
  rw [hamiltonianLaxL_apply, hamiltonianLaxM_apply, hamiltonianLaxM_def, hamiltonianLaxL_def,
    cB 1 d2c dXg, cB 2 d1c dXf, hamiltonianVectorOp_apply, hamiltonianVectorOp_apply,
    hamiltonianVectorOp_apply, cB 0 d2c dXg, cB 3 d2c dXg, cB 0 d1c dXf, cB 3 d1c dXf]
  simp only [hamiltonianVectorOp_def,
    fun μ ↦ cB μ (d3g.fun_mul d0c) (d0g.fun_mul d3c), fun μ ↦ cM μ d3g d0c, fun μ ↦ cM μ d0g d3c,
    fun μ ↦ cB μ (d3f.fun_mul d0c) (d0f.fun_mul d3c), fun μ ↦ cM μ d3f d0c, fun μ ↦ cM μ d0f d3c]
  rw [hamiltonianZeroCurvature_def, cA 3 (d2f.fun_sub d1g) dpb, cA 0 (d2f.fun_sub d1g) dpb,
    cB 3 d2f d1g, cB 0 d2f d1g, poissonBracketXP_def, cB 3 (d3f.fun_mul d0g) (d3g.fun_mul d0f),
    cB 0 (d3f.fun_mul d0g) (d3g.fun_mul d0f), cM 3 d3f d0g, cM 3 d3g d0f, cM 0 d3f d0g,
    cM 0 d3g d0f, cm hf₀ hq 3 2, cm hf₀ hq 2 0, cm hf₀ hq 3 0, cm hg₀ hq 3 1, cm hg₀ hq 1 0,
    cm hg₀ hq 3 0, cm hχ hq 2 1, cm hχ hq 2 0, cm hχ hq 3 2, cm hχ hq 1 0, cm hχ hq 3 1,
    cm hχ hq 3 0]; ring

theorem isCompatibleHamiltonianLaxPairOn_of_hamiltonianZeroCurvature_eq_zero
    {f₀ g₀ : cS 4 → ℝ} {Ω₄ : Set (cS 4)} (hΩ₄ : IsOpen Ω₄)
    (hf₀ : ContDiffOn ℝ 2 f₀ Ω₄) (hg₀ : ContDiffOn ℝ 2 g₀ Ω₄)
    (hz : ∀ q ∈ Ω₄, hamiltonianZeroCurvature f₀ g₀ q = 0) :
    IsCompatibleHamiltonianLaxPairOn f₀ g₀ Ω₄ := by
  intro χ hχ q hq; rw [← sub_eq_zero, hamiltonianLax_commutator hΩ₄ hf₀ hg₀ hχ hq]
  have hev : hamiltonianZeroCurvature f₀ g₀ =ᶠ[nhds q] (0 : cS 4 → ℝ) :=
    Filter.eventuallyEq_of_mem (hΩ₄.mem_nhds hq) fun r hr ↦ hz r hr
  have hd (i : Fin 4) : cD [i] (hamiltonianZeroCurvature f₀ g₀) q = 0 := by
    simpa using (hev.coordinateDeriv [i]).eq_of_nhds
  rw [hamiltonianVectorOp_apply, hd 0, hd 3]; ring

theorem isCompatibleHamiltonianLaxPairOn_of_contact_pullback
    {f₀ g₀ : cS 4 → ℝ} {Ω₄ : Set (cS 4)} (hΩ₄ : IsOpen Ω₄)
    (hf₀ : ContDiffOn ℝ 2 f₀ Ω₄) (hg₀ : ContDiffOn ℝ 2 g₀ Ω₄)
    (hcompat : IsCompatibleContactLaxPairOn (f₀ ∘ dropZSpectralProj) (g₀ ∘ dropZSpectralProj)
      (dropZSpectralProj ⁻¹' Ω₄)) :
    (∀ q ∈ Ω₄, hamiltonianZeroCurvature f₀ g₀ q = 0) ∧
      IsCompatibleHamiltonianLaxPairOn f₀ g₀ Ω₄ := by
  let embedZ : cS 4 →L[ℝ] cS 5 :=
    mkCoordCLM ![coordCLM 4 0, coordCLM 4 1, 0, coordCLM 4 2, coordCLM 4 3]
  have hembed (q : cS 4) : dropZSpectralProj (embedZ q) = q := by ext i; fin_cases i <;> rfl
  have hs (a : Fin 5) (b : Fin 4) {h : cS 4 → ℝ} {r : cS 5}
      (dh : DifferentiableAt ℝ h (dropZSpectralProj r))
      (hab : dropZSpectralProj (EuclideanSpace.single a 1) = EuclideanSpace.single b 1 := by
        ext i; fin_cases i <;> simp [dropZSpectralProj, mkCoordCLM, coordCLM]) :
      cD [a] (fun s ↦ h (dropZSpectralProj s)) r = cD [b] h (dropZSpectralProj r) :=
    coordinateDeriv_singleton_comp_clm_of_map_single_eq_single dropZSpectralProj a b hab dh
  have hs2 : dropZSpectralProj (EuclideanSpace.single 2 1) = 0 := by
    ext i; fin_cases i <;> simp [dropZSpectralProj, mkCoordCLM, coordCLM]
  have hz₅ := (isCompatibleContactLaxPairOn_iff (hΩ₄.preimage dropZSpectralProj.continuous)
    (hf₀.comp dropZSpectralProj.contDiff.contDiffOn fun _ h ↦ h)
    (hg₀.comp dropZSpectralProj.contDiff.contDiffOn fun _ h ↦ h)).mp hcompat
  have hz₄ : ∀ q ∈ Ω₄, hamiltonianZeroCurvature f₀ g₀ q = 0 := by
    intro q hq
    have h0 := hz₅ (embedZ q) (by change dropZSpectralProj (embedZ q) ∈ Ω₄; rwa [hembed])
    have df : DifferentiableAt ℝ f₀ (dropZSpectralProj (embedZ q)) := by
      rw [hembed]; exact diffAt_of_c2 hΩ₄ hf₀ hq
    have dg : DifferentiableAt ℝ g₀ (dropZSpectralProj (embedZ q)) := by
      rw [hembed]; exact diffAt_of_c2 hΩ₄ hg₀ hq
    change contactZeroCurvature (fun s ↦ f₀ (dropZSpectralProj s))
      (fun s ↦ g₀ (dropZSpectralProj s)) (embedZ q) = 0 at h0
    rw [contactZeroCurvature_apply, contactBracket_apply, hs 3 2 df, hs 1 1 dg, hs 4 3 df,
      hs 0 0 df, coordinateDeriv_singleton_comp_clm_of_map_single_eq_zero dropZSpectralProj f₀ _
        2 hs2, hs 4 3 dg, hs 0 0 dg,
      coordinateDeriv_singleton_comp_clm_of_map_single_eq_zero dropZSpectralProj g₀ _ 2 hs2,
      hembed] at h0
    rw [hamiltonianZeroCurvature_apply, poissonBracketXP_apply]; linarith
  exact ⟨hz₄,
    isCompatibleHamiltonianLaxPairOn_of_hamiltonianZeroCurvature_eq_zero hΩ₄ hf₀ hg₀ hz₄⟩

/-! ### Non-vacuity and sharpness witnesses -/
theorem isCompatibleContactLaxPairOn_linearShift :
    IsCompatibleContactLaxPairOn (fun q : cS 5 ↦ q 4 + q 3) (fun q : cS 5 ↦ -q 0) Set.univ := by
  have hf : ContDiffOn ℝ 2 (fun q : cS 5 ↦ q 4 + q 3) Set.univ :=
    ((coordCLM 5 4).contDiff.add (coordCLM 5 3).contDiff).contDiffOn
  have hg : ContDiffOn ℝ 2 (fun q : cS 5 ↦ -q 0) Set.univ :=
    (coordCLM 5 0).contDiff.neg.contDiffOn
  rw [isCompatibleContactLaxPairOn_iff isOpen_univ hf hg]; intro q _
  have d4 : DifferentiableAt ℝ (fun r : cS 5 ↦ r 4) q := (coordCLM 5 4).differentiableAt
  have d3 : DifferentiableAt ℝ (fun r : cS 5 ↦ r 3) q := (coordCLM 5 3).differentiableAt
  have cA := @coordinateDeriv_singleton_add 5 ℝ _ _
  have cN := @coordinateDeriv_singleton_neg 5 ℝ _ _
  rw [contactZeroCurvature_apply, contactBracket_apply, cA 3 d4 d3, cA 4 d4 d3, cA 0 d4 d3,
    cA 2 d4 d3, cN 1 _ q, cN 4 _ q, cN 0 _ q, cN 2 _ q]
  simp only [coordinateDeriv_singleton_coord]; norm_num

theorem not_isCompatibleContactLaxPairOn_time_zero :
    ¬ IsCompatibleContactLaxPairOn (fun q : cS 5 ↦ q 3) 0 Set.univ := by
  have hf : ContDiffOn ℝ 2 (fun q : cS 5 ↦ q 3) Set.univ := (coordCLM 5 3).contDiff.contDiffOn
  have hg : ContDiffOn ℝ 2 (0 : cS 5 → ℝ) Set.univ := contDiff_const.contDiffOn
  rw [isCompatibleContactLaxPairOn_iff isOpen_univ hf hg]; intro h
  have h0 := h 0 (Set.mem_univ 0); rw [contactZeroCurvature_apply, contactBracket_apply] at h0
  simp only [TauCeti.coordinateDeriv_zero, Pi.zero_apply, coordinateDeriv_singleton_coord] at h0
  norm_num at h0
end PaperLib.ContactLaxPair
