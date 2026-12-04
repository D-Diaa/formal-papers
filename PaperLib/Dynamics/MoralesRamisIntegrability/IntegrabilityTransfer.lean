module

public import PaperLib.Dynamics.MoralesRamisIntegrability.LiouvilleIntegrability

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Domain Restriction, One-DOF Integrability, Shift Invariance, and Homothety Scaling

Under standard Lean axioms, structural transfer laws for complex-meromorphic functions, first
integrals, Liouville
families, meromorphic Liouville integrability, Darboux points, and Yoshida coefficients:

- **Open-Subdomain Restriction**: `Dynamics.IsComplexMeromorphicOn.mono`,
  `Dynamics.IsComplexMeromorphicFirstIntegral.mono`, `Dynamics.IsMeromorphicLiouvilleFamily.mono`,
  `Dynamics.IsMeromorphicallyIntegrable.mono`, and
  `Dynamics.not_isMeromorphicallyIntegrable_of_subset` restrict meromorphicity, first integrals,
  Liouville families, and meromorphic integrability to open subdomains (contrapositively lifting
  non-integrability from open subdomains).
- **Unconditional One-Degree-of-Freedom Integrability**:
  `Dynamics.isMeromorphicallyIntegrable_fin_one` proves that every complex-analytic potential on an
  open subset $\Omega \subseteq \mathbb{C}^1$ is unconditionally complex-meromorphically Liouville
  integrable on $\Omega$.
- **Constant Potential Shift Invariance**: `Dynamics.complexGrad_add_const`,
  `Dynamics.complexHessian_add_const`, `Dynamics.isDarbouxPoint_add_const_iff`,
  `Dynamics.isYoshidaCoefficient_add_const_iff`, and
  `Dynamics.isMeromorphicallyIntegrable_add_const_iff` establish invariance of gradients, Hessians,
  Darboux points, Yoshida coefficients, and meromorphic Liouville integrability under adding a
  complex constant $a \in \mathbb{C}$ to the potential.
- **Homothety Scaling**: `Dynamics.complexHessian_smul_of_isComplexHomogeneousOn`,
  `Dynamics.IsDarbouxPoint.smul_of_zpow_eq_one`, and
  `Dynamics.isYoshidaCoefficient_smul_iff_of_zpow_eq_one` establish the degree-$(k - 2)$ scaling law
  for the complex Hessian along nonzero rays in an open scaling cone and the invariance of Darboux
  points and Yoshida spectra under scaling by $(k - 2)$-th roots of unity.

## Main declarations

- `Dynamics.IsComplexMeromorphicOn.mono`, `Dynamics.IsComplexMeromorphicFirstIntegral.mono`,
  `Dynamics.IsMeromorphicLiouvilleFamily.mono`, `Dynamics.IsMeromorphicallyIntegrable.mono`,
  `Dynamics.not_isMeromorphicallyIntegrable_of_subset`: open-subdomain restriction and
  non-integrability lifting.
- `Dynamics.isMeromorphicallyIntegrable_fin_one`: unconditional one-degree-of-freedom meromorphic
  Liouville integrability.
- `Dynamics.complexGrad_add_const`, `Dynamics.complexHessian_add_const`,
  `Dynamics.isDarbouxPoint_add_const_iff`, `Dynamics.isYoshidaCoefficient_add_const_iff`,
  `Dynamics.isMeromorphicallyIntegrable_add_const_iff`: constant potential shift invariance.
- `Dynamics.complexHessian_smul_of_isComplexHomogeneousOn`,
  `Dynamics.IsDarbouxPoint.smul_of_zpow_eq_one`,
  `Dynamics.isYoshidaCoefficient_smul_iff_of_zpow_eq_one`: homothety scaling of complex Hessians,
  Darboux points, and Yoshida coefficients.
-/

@[expose] public section

namespace Dynamics

section OpenSubdomainRestriction

private lemma subset_closure_inter_of_isOpen {X : Type*} [TopologicalSpace X]
    {D S : Set X} (hD : IsOpen D) (hsub : D ⊆ closure S) :
    D ⊆ closure (S ∩ D) := by
  intro z hzD
  rw [mem_closure_iff]
  intro V hV hzV
  obtain ⟨w, ⟨hwV, hwD⟩, hwS⟩ :=
    mem_closure_iff.mp (hsub hzD) (V ∩ D) (hV.inter hD) ⟨hzV, hzD⟩
  exact ⟨w, hwV, hwS, hwD⟩

/-- Restricting a complex-meromorphic function $F$ on $(D_2, R)$ to an open subdomain
$D_1 \subseteq D_2$ yields a complex-meromorphic function on $(D_1, R \cap D_1)$. -/
theorem IsComplexMeromorphicOn.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → ℂ} {D₁ D₂ R : Set E} (h : IsComplexMeromorphicOn F D₂ R)
    (hD₁ : IsOpen D₁) (hsub : D₁ ⊆ D₂) :
    IsComplexMeromorphicOn F D₁ (R ∩ D₁) := by
  have hloc := (isComplexMeromorphicOn_iff.mp h).2.2.2.2
  refine isComplexMeromorphicOn_iff.mpr
    ⟨Set.inter_subset_right, h.isOpen_regularLocus.inter hD₁,
      subset_closure_inter_of_isOpen hD₁ (hsub.trans h.subset_closure),
      h.analyticOnNhd.mono Set.inter_subset_left, fun z₀ hz₀ ↦ ?_⟩
  obtain ⟨W, P, Q, hW_open, hz₀W, -, hP, hQ, hPQ⟩ := hloc z₀ (hsub hz₀)
  exact ⟨W ∩ D₁, P, Q, hW_open.inter hD₁, ⟨hz₀W, hz₀⟩, Set.inter_subset_right,
    hP.mono Set.inter_subset_left, hQ.mono Set.inter_subset_left,
    fun z hz ↦ hPQ z ⟨hz.1.1, hz.2.1⟩⟩

/-- Restricting a complex-meromorphic first integral $F$ of $H$ on $(D_2, R)$ to an open subdomain
$D_1 \subseteq D_2$ yields a complex-meromorphic first integral on $(D_1, R \cap D_1)$. -/
theorem IsComplexMeromorphicFirstIntegral.mono {n : ℕ}
    {H F : (Fin n → ℂ) × (Fin n → ℂ) → ℂ} {D₁ D₂ R : Set ((Fin n → ℂ) × (Fin n → ℂ))}
    (h : IsComplexMeromorphicFirstIntegral H F D₂ R) (hD₁ : IsOpen D₁) (hsub : D₁ ⊆ D₂) :
    IsComplexMeromorphicFirstIntegral H F D₁ (R ∩ D₁) :=
  isComplexMeromorphicFirstIntegral_iff.mpr
    ⟨h.analyticOnNhd_hamiltonian.mono Set.inter_subset_left, h.meromorphicOn.mono hD₁ hsub,
      fun z hz ↦ h.poissonBracket_eq_zero z hz.1⟩

/-- Restricting a complex-meromorphic Liouville family $(F, R, W)$ for $(H, D_2)$ to an open
subdomain $D_1 \subseteq D_2$ yields a complex-meromorphic Liouville family
$(F, R \cap D_1, W \cap D_1)$ for $(H, D_1)$. -/
theorem IsMeromorphicLiouvilleFamily.mono {n : ℕ} [NeZero n]
    {H : (Fin n → ℂ) × (Fin n → ℂ) → ℂ} {D₁ D₂ R W : Set ((Fin n → ℂ) × (Fin n → ℂ))}
    {F : Fin n → (Fin n → ℂ) × (Fin n → ℂ) → ℂ}
    (hF : IsMeromorphicLiouvilleFamily H D₂ F R W) (hD₁ : IsOpen D₁) (hsub : D₁ ⊆ D₂) :
    IsMeromorphicLiouvilleFamily H D₁ F (R ∩ D₁) (W ∩ D₁) :=
  isMeromorphicLiouvilleFamily_iff.mpr
    ⟨fun z hz ↦ hF.apply_zero_eq z hz.1,
      fun i ↦ (hF.meromorphicOn i).mono hD₁ hsub,
      fun i j z hz ↦ hF.poissonBracket_eq_zero i j z hz.1,
      Set.inter_subset_inter_left D₁ hF.subset_regularLocus,
      hF.isOpen_indepLocus.inter hD₁,
      subset_closure_inter_of_isOpen hD₁ (hsub.trans hF.subset_closure_indepLocus),
      fun z hz ↦ hF.linearIndependent_fderiv z hz.1⟩

/-- Meromorphic Liouville integrability of a natural Hamiltonian potential $U$ on $\Omega_2$
restricts to every open subdomain $\Omega_1 \subseteq \Omega_2$. -/
theorem IsMeromorphicallyIntegrable.mono {n : ℕ} [NeZero n]
    {U : (Fin n → ℂ) → ℂ} {Ω₁ Ω₂ : Set (Fin n → ℂ)}
    (h : IsMeromorphicallyIntegrable U Ω₂) (hΩ₁ : IsOpen Ω₁) (hsub : Ω₁ ⊆ Ω₂) :
    IsMeromorphicallyIntegrable U Ω₁ := by
  obtain ⟨F, R, W, hF⟩ := isMeromorphicallyIntegrable_iff.mp h
  have hphase : complexPhaseDomain Ω₁ ⊆ complexPhaseDomain Ω₂ := fun z hz ↦
    mem_complexPhaseDomain_iff.mpr (hsub (mem_complexPhaseDomain_iff.mp hz))
  exact IsMeromorphicallyIntegrable.of_liouvilleFamily
    (hF.mono (isOpen_complexPhaseDomain hΩ₁) hphase)

/-- Contrapositive of open-subdomain restriction: if a potential $U$ fails to be
complex-meromorphically Liouville integrable on an open subdomain $\Omega_1 \subseteq \Omega_2$,
then $U$ is not complex-meromorphically Liouville integrable on $\Omega_2$. -/
theorem not_isMeromorphicallyIntegrable_of_subset {n : ℕ} [NeZero n]
    {U : (Fin n → ℂ) → ℂ} {Ω₁ Ω₂ : Set (Fin n → ℂ)}
    (hΩ₁ : IsOpen Ω₁) (hsub : Ω₁ ⊆ Ω₂) (hnot : ¬ IsMeromorphicallyIntegrable U Ω₁) :
    ¬ IsMeromorphicallyIntegrable U Ω₂ :=
  fun h ↦ hnot (h.mono hΩ₁ hsub)

end OpenSubdomainRestriction

section OneDOFIntegrability

private noncomputable def finOneMomProj : (Fin 1 → ℂ) × (Fin 1 → ℂ) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1)).comp
    (ContinuousLinearMap.fst ℂ (Fin 1 → ℂ) (Fin 1 → ℂ))

private lemma hasFDerivAt_kineticEnergy_fin_one (z : (Fin 1 → ℂ) × (Fin 1 → ℂ)) :
    HasFDerivAt (fun w : (Fin 1 → ℂ) × (Fin 1 → ℂ) ↦ complexKineticEnergy w.1)
      (z.1 0 • finOneMomProj) z := by
  have hfun : (fun w : (Fin 1 → ℂ) × (Fin 1 → ℂ) ↦ complexKineticEnergy w.1) =
      fun w ↦ (2 : ℂ)⁻¹ * finOneMomProj w ^ 2 := by
    ext w
    simp [complexKineticEnergy_apply, finOneMomProj]
  rw [hfun]
  have hraw : HasFDerivAt (fun w : (Fin 1 → ℂ) × (Fin 1 → ℂ) ↦ (2 : ℂ)⁻¹ * finOneMomProj w ^ 2)
      ((2 : ℂ)⁻¹ • (((2 : ℕ) • finOneMomProj z ^ (2 - 1)) • finOneMomProj)) z :=
    HasFDerivAt.const_mul (HasFDerivAt.pow finOneMomProj.hasFDerivAt 2) (2 : ℂ)⁻¹
  have hlin : (2 : ℂ)⁻¹ • (((2 : ℕ) • finOneMomProj z ^ (2 - 1)) • finOneMomProj) =
      z.1 0 • finOneMomProj := by
    apply ContinuousLinearMap.ext
    intro v
    simp [finOneMomProj, smul_eq_mul]
    ring
  rwa [hlin] at hraw

/-- **Unconditional One-Degree-of-Freedom Meromorphic Liouville Integrability**: every
complex-analytic potential $U : (\mathrm{Fin}\, 1 \to \mathbb{C}) \to \mathbb{C}$ on an open
configuration domain $\Omega \subseteq \mathbb{C}^1$ is complex-meromorphically Liouville
integrable on $\Omega$, with $F_0 = H_U$ and independence locus
$\{(p, q) \in \mathbb{C}^1 \times \Omega \mid p_0 \ne 0\}$. -/
theorem isMeromorphicallyIntegrable_fin_one {U : (Fin 1 → ℂ) → ℂ} {Ω : Set (Fin 1 → ℂ)}
    (hΩ : IsOpen Ω) (hU : AnalyticOnNhd ℂ U Ω) :
    IsMeromorphicallyIntegrable U Ω := by
  let H := naturalHamiltonian U
  let D := complexPhaseDomain Ω
  let W : Set ((Fin 1 → ℂ) × (Fin 1 → ℂ)) := D ∩ {z | finOneMomProj z ≠ 0}
  have hD : IsOpen D := isOpen_complexPhaseDomain hΩ
  have hH_an : AnalyticOnNhd ℂ H D := by
    intro z hz
    have hT : AnalyticAt ℂ (fun w : (Fin 1 → ℂ) × (Fin 1 → ℂ) ↦ complexKineticEnergy w.1) z := by
      have hfun : (fun w : (Fin 1 → ℂ) × (Fin 1 → ℂ) ↦ complexKineticEnergy w.1) =
          fun w ↦ (2 : ℂ)⁻¹ * finOneMomProj w ^ 2 := by
        ext w
        simp [complexKineticEnergy_apply, finOneMomProj]
      rw [hfun]
      exact analyticAt_const.mul ((finOneMomProj.analyticAt z).pow 2)
    have hU' : AnalyticAt ℂ (fun w : (Fin 1 → ℂ) × (Fin 1 → ℂ) ↦ U w.2) z :=
      (hU z.2 (mem_complexPhaseDomain_iff.mp hz)).comp
        ((ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) (Fin 1 → ℂ)).analyticAt z)
    exact hT.add hU'
  refine IsMeromorphicallyIntegrable.of_liouvilleFamily
    (F := Function.const (Fin 1) H) (R := D) (W := W) (isMeromorphicLiouvilleFamily_iff.mpr
      ⟨fun z ↦ imp_intro rfl,
        fun i ↦ isComplexMeromorphicOn_of_analyticOnNhd hD hH_an,
        fun i j z ↦ imp_intro (complexPoissonBracket_self H z),
        Set.inter_subset_left,
        hD.inter (isOpen_ne.preimage finOneMomProj.continuous), ?_, ?_⟩)
  · intro z hzD
    rw [mem_closure_iff]
    intro V hV hzV
    by_cases hz0 : finOneMomProj z ≠ 0
    · exact ⟨z, hzV, hzD, hz0⟩
    · push Not at hz0
      obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.mp hV z hzV
      let ε : ℂ := ((r / 2 : ℝ) : ℂ)
      let e₀ : Fin 1 → ℂ := Pi.single 0 1
      let w : (Fin 1 → ℂ) × (Fin 1 → ℂ) := (z.1 + ε • e₀, z.2)
      refine ⟨w, hball ?_, mem_complexPhaseDomain_iff.mpr (mem_complexPhaseDomain_iff.mp hzD), ?_⟩
      · rw [Metric.mem_ball, Prod.dist_eq]
        refine max_lt ?_ (by simpa [w] using hr0)
        dsimp only [w]
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
        have hε : ‖ε‖ = r / 2 := by simp [ε, abs_of_pos hr0]
        have he0 : ‖e₀‖ = 1 := by
          dsimp only [e₀]
          rw [Pi.norm_single, norm_one]
        rw [hε, he0, mul_one]
        exact half_lt_self hr0
      · change (z.1 + ε • e₀) 0 ≠ 0
        have hz10 : z.1 0 = 0 := hz0
        rw [Pi.add_apply, hz10, zero_add, Pi.smul_apply, smul_eq_mul]
        simp only [e₀, Pi.single_eq_same, mul_one]
        exact Complex.ofReal_ne_zero.mpr (half_pos hr0).ne'
  · rintro z ⟨hzD, hz0⟩
    have hH_fd : HasFDerivAt H
        (z.1 0 • finOneMomProj +
          (fderiv ℂ U z.2).comp (ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) (Fin 1 → ℂ))) z := by
      have hU_fd : HasFDerivAt (fun w : (Fin 1 → ℂ) × (Fin 1 → ℂ) ↦ U w.2)
          ((fderiv ℂ U z.2).comp (ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) (Fin 1 → ℂ))) z :=
        (hU z.2 (mem_complexPhaseDomain_iff.mp hzD)).differentiableAt.hasFDerivAt.comp z
          (ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) (Fin 1 → ℂ)).hasFDerivAt
      exact (hasFDerivAt_kineticEnergy_fin_one z).add hU_fd
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hv := DFunLike.congr_fun hg (Pi.single 0 1, 0)
    rw [Fin.sum_univ_one] at hv
    simp [finOneMomProj, hH_fd.fderiv] at hv
    have hg0 : g 0 = 0 := hv.resolve_right hz0
    rwa [Subsingleton.elim i 0]

end OneDOFIntegrability

section ConstantShiftInvariance

/-- Adding a complex constant $a \in \mathbb{C}$ to a potential $U$ leaves its complex coordinate
gradient $\nabla U$ unchanged at every point $c \in \mathbb{C}^n$. -/
theorem complexGrad_add_const {n : ℕ} (U : (Fin n → ℂ) → ℂ) (a : ℂ) (c : Fin n → ℂ) :
    complexGrad (fun q ↦ U q + a) c = complexGrad U c := by
  ext i
  simp only [complexGrad_apply, fderiv_add_const]

/-- Adding a complex constant $a \in \mathbb{C}$ to a potential $U$ leaves its complex Hessian
endomorphism $D^2 U(c)$ unchanged at every point $c \in \mathbb{C}^n$. -/
theorem complexHessian_add_const {n : ℕ} (U : (Fin n → ℂ) → ℂ) (a : ℂ) (c : Fin n → ℂ) :
    complexHessian (fun q ↦ U q + a) c = complexHessian U c := by
  have hfd : fderiv ℂ (fun q ↦ U q + a) = fderiv ℂ U := funext fun q ↦ fderiv_add_const a
  apply LinearMap.ext
  intro v
  ext i
  simp only [complexHessian_apply, hfd]

/-- Adding a complex constant $a \in \mathbb{C}$ to a potential $U$ preserves complex Darboux
points on any configuration domain $\Omega \subseteq \mathbb{C}^n$. -/
theorem isDarbouxPoint_add_const_iff {n : ℕ} {U : (Fin n → ℂ) → ℂ} {a : ℂ}
    {Ω : Set (Fin n → ℂ)} {c : Fin n → ℂ} :
    IsDarbouxPoint (fun q ↦ U q + a) Ω c ↔ IsDarbouxPoint U Ω c := by
  have han : AnalyticAt ℂ (fun q ↦ U q + a) c ↔ AnalyticAt ℂ U c :=
    ⟨fun h ↦ by
        have hsub : AnalyticAt ℂ (fun q ↦ (U q + a) - a) c := h.sub analyticAt_const
        simpa [add_sub_cancel_right] using hsub,
      fun h ↦ h.add analyticAt_const⟩
  simp only [isDarbouxPoint_iff, han, complexGrad_add_const]

/-- Adding a complex constant $a \in \mathbb{C}$ to a potential $U$ preserves Yoshida coefficients
at every point $c \in \mathbb{C}^n$. -/
theorem isYoshidaCoefficient_add_const_iff {n : ℕ} {U : (Fin n → ℂ) → ℂ} {a : ℂ}
    {c : Fin n → ℂ} {lam : ℂ} :
    IsYoshidaCoefficient (fun q ↦ U q + a) c lam ↔ IsYoshidaCoefficient U c lam := by
  simp only [isYoshidaCoefficient_iff, complexHessian_add_const]

private lemma isComplexMeromorphicOn_add_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : E → ℂ} {D R : Set E} (h : IsComplexMeromorphicOn F D R) (a : ℂ) :
    IsComplexMeromorphicOn (fun z ↦ F z + a) D R := by
  have hloc := (isComplexMeromorphicOn_iff.mp h).2.2.2.2
  refine isComplexMeromorphicOn_iff.mpr
    ⟨h.subset, h.isOpen_regularLocus, h.subset_closure,
      fun z hz ↦ (h.analyticOnNhd z hz).add analyticAt_const, fun z₀ hz₀ ↦ ?_⟩
  obtain ⟨W, P, Q, hW_open, hz₀W, hW_sub, hP, hQ, hPQ⟩ := hloc z₀ hz₀
  refine ⟨W, fun z ↦ P z + a * Q z, Q, hW_open, hz₀W, hW_sub,
    fun z hz ↦ (hP z hz).add (analyticAt_const.mul (hQ z hz)), hQ, fun z hz ↦ ?_⟩
  obtain ⟨hQz, hmul⟩ := hPQ z hz
  refine ⟨hQz, ?_⟩
  calc Q z * (F z + a) = Q z * F z + a * Q z := by ring
    _ = P z + a * Q z := by rw [hmul]

private lemma isMeromorphicallyIntegrable_add_const {n : ℕ} [NeZero n]
    {U : (Fin n → ℂ) → ℂ} {a : ℂ} {Ω : Set (Fin n → ℂ)}
    (h : IsMeromorphicallyIntegrable U Ω) :
    IsMeromorphicallyIntegrable (fun q ↦ U q + a) Ω := by
  obtain ⟨F, R, W, hF⟩ := isMeromorphicallyIntegrable_iff.mp h
  let G : Fin n → (Fin n → ℂ) × (Fin n → ℂ) → ℂ :=
    fun i ↦ if i = 0 then (fun z ↦ F 0 z + a) else F i
  have hG_fd : ∀ (i : Fin n) (z : (Fin n → ℂ) × (Fin n → ℂ)),
      fderiv ℂ (G i) z = fderiv ℂ (F i) z := fun i z ↦ by
    by_cases hi : i = 0
    · subst hi
      simp only [G, ite_true, fderiv_add_const]
    · simp only [G, hi, ite_false]
  refine IsMeromorphicallyIntegrable.of_liouvilleFamily (F := G) (R := R) (W := W)
    (isMeromorphicLiouvilleFamily_iff.mpr ⟨?_, ?_, ?_, hF.subset_regularLocus,
      hF.isOpen_indepLocus, hF.subset_closure_indepLocus, ?_⟩)
  · intro z hz
    simp only [G, ite_true, naturalHamiltonian_apply, hF.apply_zero_eq z hz, add_assoc]
  · intro i
    by_cases hi : i = 0
    · subst hi
      simpa only [G, ite_true] using isComplexMeromorphicOn_add_const (hF.meromorphicOn 0) a
    · simpa only [G, hi, ite_false] using hF.meromorphicOn i
  · intro i j z hz
    simp only [complexPoissonBracket_apply, hG_fd]
    exact hF.poissonBracket_eq_zero i j z hz
  · intro z hz
    simpa only [hG_fd] using hF.linearIndependent_fderiv z hz

/-- Adding a complex constant $a \in \mathbb{C}$ to a potential $U$ preserves complex-meromorphic
Liouville integrability on every configuration domain $\Omega \subseteq \mathbb{C}^n$. -/
theorem isMeromorphicallyIntegrable_add_const_iff {n : ℕ} [NeZero n]
    {U : (Fin n → ℂ) → ℂ} {a : ℂ} {Ω : Set (Fin n → ℂ)} :
    IsMeromorphicallyIntegrable (fun q ↦ U q + a) Ω ↔ IsMeromorphicallyIntegrable U Ω :=
  ⟨fun h ↦ by
    have h' := isMeromorphicallyIntegrable_add_const (a := -a) h
    simpa [add_neg_cancel_right] using h',
   isMeromorphicallyIntegrable_add_const⟩

end ConstantShiftInvariance

section HomothetyScaling

/-- **Homothety Scaling Law of the Complex Hessian**: if $U : (\mathrm{Fin}\, n \to \mathbb{C}) \to
\mathbb{C}$ is complex-analytic and homogeneous of integer degree $k \in \mathbb{Z}$ on an open
scaling cone $\Omega \subseteq \mathbb{C}^n$, then for all $c \in \Omega$ and
$\zeta \in \mathbb{C} \setminus \{0\}$,
$D^2 U(\zeta c) = \zeta^{k - 2} D^2 U(c)$. -/
theorem complexHessian_smul_of_isComplexHomogeneousOn {n : ℕ} {k : ℤ}
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)} (hcone : IsOpenScalingCone Ω)
    (hhom : IsComplexHomogeneousOn k U Ω) (hU : AnalyticOnNhd ℂ U Ω)
    {c : Fin n → ℂ} (hc : c ∈ Ω) {ζ : ℂ} (hζ : ζ ≠ 0) :
    complexHessian U (ζ • c) = (ζ ^ (k - 2)) • complexHessian U c := by
  apply LinearMap.ext
  intro v
  ext i
  simp only [complexHessian_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  let g : (Fin n → ℂ) → ℂ := fun q ↦ fderiv ℂ U q (Pi.single i 1)
  have hhom' : IsComplexHomogeneousOn (k - 1) g Ω :=
    fun ξ hξ q hq ↦ fderiv_smul_apply_of_isComplexHomogeneousOn hcone hhom hU hξ hq (Pi.single i 1)
  have hg_an : AnalyticOnNhd ℂ g Ω := fun q hq ↦ by
    simpa [Function.comp_def, g] using
      ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)).analyticAt (fderiv ℂ U q)).comp
        ((hU.fderiv_of_isOpen hcone.isOpen) q hq)
  have hg_fd : ∀ q ∈ Ω, fderiv ℂ g q v = fderiv ℂ (fderiv ℂ U) q v (Pi.single i 1) := fun q hq ↦ by
    have hfd : HasFDerivAt g
        ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)).comp (fderiv ℂ (fderiv ℂ U) q)) q := by
      simpa [Function.comp_def, g] using
        (ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)).hasFDerivAt.comp q
          (((hU.fderiv_of_isOpen hcone.isOpen) q hq).differentiableAt.hasFDerivAt)
    simpa using DFunLike.congr_fun hfd.fderiv v
  have hscale := fderiv_smul_apply_of_isComplexHomogeneousOn hcone hhom' hg_an hζ hc v
  rw [hg_fd (ζ • c) (hcone.smul_mem hζ hc), hg_fd c hc] at hscale
  have hexp : k - 1 - 1 = k - 2 := by omega
  rwa [hexp] at hscale

/-- **Scaling Symmetry of Complex Darboux Points**: if $c$ is a complex Darboux point of a
degree-$k$ complex-homogeneous analytic potential $U$ on an open scaling cone
$\Omega \subseteq \mathbb{C}^n$, and $\zeta \in \mathbb{C} \setminus \{0\}$ satisfies
$\zeta^{k - 2} = 1$, then $\zeta c$ is also a complex Darboux point of $U$ on $\Omega$. -/
theorem IsDarbouxPoint.smul_of_zpow_eq_one {n : ℕ} {k : ℤ}
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)} (hcone : IsOpenScalingCone Ω)
    (hhom : IsComplexHomogeneousOn k U Ω) (hU : AnalyticOnNhd ℂ U Ω)
    {c : Fin n → ℂ} (hdarb : IsDarbouxPoint U Ω c) {ζ : ℂ} (hζ : ζ ≠ 0)
    (hpow : ζ ^ (k - 2) = 1) :
    IsDarbouxPoint U Ω (ζ • c) := by
  have hmem : ζ • c ∈ Ω := hcone.smul_mem hζ hdarb.mem
  refine isDarbouxPoint_iff.mpr ⟨hmem, smul_ne_zero hζ hdarb.ne_zero, hU (ζ • c) hmem, ?_⟩
  have hpow1 : ζ ^ (k - 1) = ζ := by
    have hexp : k - 1 = (k - 2) + 1 := by omega
    rw [hexp, zpow_add_one₀ hζ, hpow, one_mul]
  ext i
  rw [complexGrad_apply, fderiv_smul_apply_of_isComplexHomogeneousOn hcone hhom hU hζ hdarb.mem,
    hpow1, ← complexGrad_apply, hdarb.complexGrad_eq, Pi.smul_apply, smul_eq_mul]

/-- **Scaling Invariance of Yoshida Coefficients**: if $U$ is complex-analytic and homogeneous of
integer degree $k \in \mathbb{Z}$ on an open scaling cone $\Omega \subseteq \mathbb{C}^n$,
$c \in \Omega$, and $\zeta \in \mathbb{C} \setminus \{0\}$ satisfies $\zeta^{k - 2} = 1$, then
$U$ has the exact same Yoshida coefficients at $\zeta c$ and at $c$. -/
theorem isYoshidaCoefficient_smul_iff_of_zpow_eq_one {n : ℕ} {k : ℤ}
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)} (hcone : IsOpenScalingCone Ω)
    (hhom : IsComplexHomogeneousOn k U Ω) (hU : AnalyticOnNhd ℂ U Ω)
    {c : Fin n → ℂ} (hc : c ∈ Ω) {ζ : ℂ} (hζ : ζ ≠ 0) (hpow : ζ ^ (k - 2) = 1) {lam : ℂ} :
    IsYoshidaCoefficient U (ζ • c) lam ↔ IsYoshidaCoefficient U c lam := by
  rw [isYoshidaCoefficient_iff, isYoshidaCoefficient_iff,
    complexHessian_smul_of_isComplexHomogeneousOn hcone hhom hU hc hζ, hpow, one_smul]

end HomothetyScaling

end Dynamics
