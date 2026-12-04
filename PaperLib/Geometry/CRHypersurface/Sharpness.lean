module

public import PaperLib.Geometry.CRHypersurface.SegreCurvature

import PaperLib.Topology.Dimension.EuclideanDimension

/-!
# Hypothesis-Sharpness Counterexamples for Local CR Curvature Criteria

Unconditional counterexamples (under standard Lean axioms) establishing that none of the three
hypotheses in the
Cartan--Tresse--Chern--Moser--Merker local sphericity criterion in $\mathbb{C}^2$ or the
Cartan--Hachtroudi--Tanaka--Chern--Moser--Merker local pseudosphericity criterion in
$\mathbb{C}^{n+1}$ can be omitted:
1. **Necessity of openness of the graphing domain** (`sharpness_isOpen_c2`,
   `sharpness_isOpen_cn1`): over the non-open singleton $U = \{0\}$ (or $U_0 = \{0\}$), the model
   Heisenberg graphing function is analytic, intrinsically real, Segre--Levi nondegenerate, and
   Segre spherical / Segre--Hachtroudi flat at $0$, yet its graph $\{0\}$ is not locally
   biholomorphic at $0$ to $\mathbb{S}_{\mathrm{H}}^3$ or $\mathbb{H}_{n, l}$.
2. **Necessity of Segre--Levi nondegeneracy** (`flatGraphingFunC2`, `flatGraphingFunCn1`,
   `sharpness_isLeviNondegenerate_c2`, `sharpness_isLeviNondegenerate_cn1`): the flat hyperplane
   graphing function $\Theta_{\mathrm{flat}}(z, \underline{z}, \underline{w}) = \underline{w}$
   (and $\Theta_{n, \mathrm{flat}}(z, \underline{t}) = \underline{t}_{n+1}$ for $n \ge 1$) is
   entire and intrinsically real over the open domain `Set.univ` with vanishing $\Theta_{zz}$ and
   Segre--Hachtroudi curvature tensor everywhere, yet has vanishing Segre--Levi determinant (hence
   fails `IsSegreSphericalAt` / `IsSegreHachtroudiFlatAt`) and Levi-flat graph
   $\{\mathrm{Im}\, w = 0\}$, hence is neither CR Levi nondegenerate nor (pseudo-)spherical at $0$.
3. **Necessity of the intrinsic reality condition** (`nonRealGraphingFunC2`,
   `nonRealGraphingFunCn1`, `sharpness_isRealGraphingFun_c2`, `sharpness_isRealGraphingFun_cn1`):
   the non-real graphing function $\Theta_{\mathrm{nr}}(z, \underline{z}, \underline{w}) =
   i \underline{w} + 2 i z \underline{z}$ (and $\Theta_{n, \mathrm{nr}}(z, \underline{t}) =
   i \underline{t}_{n+1} + 2 i \sum_j z_j \underline{t}_j$ for $n \ge 1$) is entire, Segre--Levi
   nondegenerate ($\Delta_{(1)} = 2$, $\Delta_n = i (-2i)^n$), and Segre spherical /
   Segre--Hachtroudi flat everywhere, yet fails intrinsic reality at $0$ and has global graph equal
   to the real line $\{(0, t(1 + i)) \mid t \in \mathbb{R}\}$ of Lebesgue covering dimension
   $1 < 2n + 1$, hence is neither spherical nor pseudospherical at $0$.

## Main declarations

- `TauCeti.sharpness_isOpen_c2`, `TauCeti.sharpness_isOpen_cn1`.
- `TauCeti.flatGraphingFunC2`, `TauCeti.flatGraphingFunCn1`,
  `TauCeti.not_isCRLeviNondegenerateAt_graphedHypersurfaceTBar_flatGraphingFunCn1`,
  `TauCeti.sharpness_isLeviNondegenerate_c2`, `TauCeti.sharpness_isLeviNondegenerate_cn1`.
- `TauCeti.nonRealGraphingFunC2`, `TauCeti.nonRealGraphingFunCn1`,
  `TauCeti.leviDetC2_nonRealGraphingFunC2`, `TauCeti.leviDetCn1_nonRealGraphingFunCn1`,
  `TauCeti.graphedHypersurface_nonRealGraphingFunC2_univ`,
  `TauCeti.graphedHypersurfaceTBar_nonRealGraphingFunCn1_univ`,
  `TauCeti.coveringDim_graphedHypersurface_nonRealGraphingFunC2_univ`,
  `TauCeti.coveringDim_graphedHypersurfaceTBar_nonRealGraphingFunCn1_univ`,
  `TauCeti.sharpness_isRealGraphingFun_c2`, `TauCeti.sharpness_isRealGraphingFun_cn1`.
-/

namespace TauCeti

open PaperLib PaperLib.Geometry.CRHypersurface

@[expose] public section

/-! ### Part (a): Necessity of Openness of `U` and `U₀` -/

section OpennessSharpness

open Set Metric

/-- Over the singleton $\{0\} \subseteq (\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$, the
graph of `heisenbergGraphingFunTBar n k` equals $\{0\}$. -/
@[simp]
theorem graphedHypersurfaceTBar_heisenbergGraphingFunTBar_singleton_zero (n k : ℕ) :
    graphedHypersurfaceTBar n (heisenbergGraphingFunTBar n k) {0} = {0} := by
  ext p
  simp only [mem_graphedHypersurfaceTBar_iff, mem_singleton_iff]
  refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, ?_⟩⟩
  subst hp
  rw [conjTBar_zero, heisenbergGraphingFunTBar_zero]; rfl

/-- Over the singleton $\{0\} \subseteq \mathbb{C}^2$, the graph of `heisenbergSphereGraphingFunC2`
equals $\{0\}$. -/
@[simp]
theorem graphedHypersurface_heisenbergSphereGraphingFunC2_singleton_zero :
    graphedHypersurface heisenbergSphereGraphingFunC2 {0} = {0} := by
  ext p
  simp only [mem_graphedHypersurface_iff, mem_singleton_iff]
  refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, ?_⟩⟩
  subst hp
  simp only [Prod.fst_zero, Prod.snd_zero, star_zero]
  exact heisenbergSphereGraphingFunC2_zero.symm

lemma zero_mem_graphedHypersurfaceTBar_heisenbergGraphingFunTBar_singleton_zero (n k : ℕ) :
    (0 : (Fin n → ℂ) × ℂ) ∈ graphedHypersurfaceTBar n (heisenbergGraphingFunTBar n k) {0} := by
  simp

lemma zero_mem_graphedHypersurface_heisenbergSphereGraphingFunC2_singleton_zero :
    (0 : ℂ × ℂ) ∈ graphedHypersurface heisenbergSphereGraphingFunC2 {0} := by
  simp

/-- The singleton $\{0\} \subseteq (\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$ is not
pseudospherical at $0$ for any $n, k \in \mathbb{N}$. -/
theorem not_isSomePseudoSphericalAt_graphedHypersurfaceTBar_singleton_zero (n k : ℕ) :
    ¬ IsSomePseudoSphericalAt n
      (graphedHypersurfaceTBar n (heisenbergGraphingFunTBar n k) {0}) 0 := by
  rw [graphedHypersurfaceTBar_heisenbergGraphingFunTBar_singleton_zero]
  rintro ⟨l, _, -, ⟨e⟩⟩
  let Φ := e.symm
  let φ := Φ.toOpenPartialHomeomorph
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp φ.open_source 0 Φ.mem_source
  let t : ℝ := ε / 2
  have ht_pos : 0 < t := half_pos hε
  let q : (Fin n → ℂ) × ℂ := (0, (t : ℂ))
  have hq_ne : q ≠ 0 := fun h ↦ ht_pos.ne' (Complex.ofReal_eq_zero.mp (congr_arg Prod.snd h))
  have hq_src : q ∈ φ.source := by
    refine hball (mem_ball.mpr ?_)
    rw [dist_zero_right, Prod.norm_mk, norm_zero, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
      max_eq_right ht_pos.le]
    exact half_lt_self hε
  have hq_heis : q ∈ heisenbergPseudosphere n l := by
    rw [mem_heisenbergPseudosphere_iff]
    simp [q, Complex.conj_ofReal]
  have hΦq : φ q = 0 := mem_singleton_iff.mp ((Φ.maps_hypersurface q hq_src).mp hq_heis)
  exact hq_ne (φ.injOn hq_src Φ.mem_source (hΦq.trans Φ.map_pt.symm))

/-- The singleton $\{0\} \subseteq \mathbb{C}^2$ is not spherical at $0$. -/
theorem not_isSphericalAt_graphedHypersurface_singleton_zero :
    ¬ IsSphericalAt (graphedHypersurface heisenbergSphereGraphingFunC2 {0}) 0 := by
  rw [graphedHypersurface_heisenbergSphereGraphingFunC2_singleton_zero]
  have h1 := not_isSomePseudoSphericalAt_graphedHypersurfaceTBar_singleton_zero 1 0
  rw [graphedHypersurfaceTBar_heisenbergGraphingFunTBar_singleton_zero,
    isSomePseudoSphericalAt_one_iff_isSphericalAt, image_singleton, map_zero] at h1
  exact h1

/-- **Sharpness of `IsOpen U` in $\mathbb{C}^2$**: over $U = \{0\}$,
`heisenbergSphereGraphingFunC2` satisfies every hypothesis at $0$ except openness of $U$, and is
Segre spherical at $0$, yet `graphedHypersurface heisenbergSphereGraphingFunC2 {0}` is not
spherical at $0$. -/
theorem sharpness_isOpen_c2 :
    (0 : ℂ × ℂ) ∈ graphedHypersurface heisenbergSphereGraphingFunC2 {0} ∧
      AnalyticAt ℂ heisenbergSphereGraphingFunC2 0 ∧
      IsRealGraphingFunC2At heisenbergSphereGraphingFunC2 0 ∧
      IsLeviNondegenerateC2At heisenbergSphereGraphingFunC2 0 ∧
      IsSegreSphericalAt heisenbergSphereGraphingFunC2 0 ∧
      ¬ IsSphericalAt (graphedHypersurface heisenbergSphereGraphingFunC2 {0}) 0 :=
  ⟨zero_mem_graphedHypersurface_heisenbergSphereGraphingFunC2_singleton_zero,
    analyticAt_heisenbergSphereGraphingFunC2 0,
    isRealGraphingFunC2At_heisenbergSphereGraphingFunC2 0,
    isLeviNondegenerateC2At_heisenbergSphereGraphingFunC2 0,
    isSegreSphericalAt_heisenbergSphereGraphingFunC2 0,
    not_isSphericalAt_graphedHypersurface_singleton_zero⟩

/-- **Sharpness of `IsOpen U₀` in $\mathbb{C}^{n+1}$**: over $U_0 = \{0\}$,
`heisenbergGraphingFunTBar n 0` satisfies every hypothesis at $0$ except openness of $U_0$, and is
Segre--Hachtroudi flat at $0$, yet `graphedHypersurfaceTBar n (heisenbergGraphingFunTBar n 0) {0}`
is not pseudospherical at $0$. -/
theorem sharpness_isOpen_cn1 (n : ℕ) :
    (0 : (Fin n → ℂ) × ℂ) ∈ graphedHypersurfaceTBar n (heisenbergGraphingFunTBar n 0) {0} ∧
      AnalyticAt ℂ (heisenbergGraphingFunTBar n 0) 0 ∧
      IsRealGraphingFunCn1At n (heisenbergGraphingFunTBar n 0) 0 ∧
      IsLeviNondegenerateCn1At n (heisenbergGraphingFunTBar n 0) 0 ∧
      IsSegreHachtroudiFlatAt n (heisenbergGraphingFunTBar n 0) 0 ∧
      ¬ IsSomePseudoSphericalAt n
        (graphedHypersurfaceTBar n (heisenbergGraphingFunTBar n 0) {0}) 0 :=
  ⟨zero_mem_graphedHypersurfaceTBar_heisenbergGraphingFunTBar_singleton_zero n 0,
    analyticAt_heisenbergGraphingFunTBar n 0 0,
    isRealGraphingFunCn1At_heisenbergGraphingFunTBar n 0 0,
    isLeviNondegenerateCn1At_heisenbergGraphingFunTBar n 0 0,
    isSegreHachtroudiFlatAt_heisenbergGraphingFunTBar n 0 0,
    not_isSomePseudoSphericalAt_graphedHypersurfaceTBar_singleton_zero n 0⟩

end OpennessSharpness

/-! ### Part (b): Necessity of Segre--Levi Nondegeneracy -/

section LeviNondegeneracySharpness

open Set Matrix

/-- Flat hyperplane complexified graphing function
$\Theta_{\mathrm{flat}}(z, \underline{z}, \underline{w}) = \underline{w}$ on $\mathbb{C}^3$. -/
def flatGraphingFunC2 (x : ℂ × ℂ × ℂ) : ℂ := x.2.2

lemma flatGraphingFunC2_def : flatGraphingFunC2 = fun x : ℂ × ℂ × ℂ ↦ x.2.2 := rfl

@[simp, grind =]
lemma flatGraphingFunC2_apply (x : ℂ × ℂ × ℂ) : flatGraphingFunC2 x = x.2.2 := rfl

/-- Flat hyperplane bundled complexified graphing function
$\Theta_{n, \mathrm{flat}}(z, \underline{t}) = \underline{t}_{n+1}$ on
$(\mathrm{Fin}\, n \to \mathbb{C}) \times (\mathrm{Fin}\, (n + 1) \to \mathbb{C})$. -/
def flatGraphingFunCn1 (n : ℕ) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) : ℂ :=
  x.2 (Fin.last n)

lemma flatGraphingFunCn1_def (n : ℕ) :
    flatGraphingFunCn1 n = fun x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ x.2 (Fin.last n) := rfl

@[simp, grind =]
lemma flatGraphingFunCn1_apply (n : ℕ) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    flatGraphingFunCn1 n x = x.2 (Fin.last n) := rfl

lemma flatGraphingFunCn1_one_eq_comp :
    flatGraphingFunCn1 1 = flatGraphingFunC2 ∘ equivFinOneGraphArg := by
  ext x; simp [equivFinOneGraphArg_apply]

lemma zero_mem_graphedHypersurface_flatGraphingFunC2 :
    (0 : ℂ × ℂ) ∈ graphedHypersurface flatGraphingFunC2 univ := by
  simp [mem_graphedHypersurface_iff]

lemma zero_mem_graphedHypersurfaceTBar_flatGraphingFunCn1 (n : ℕ) :
    (0 : (Fin n → ℂ) × ℂ) ∈ graphedHypersurfaceTBar n (flatGraphingFunCn1 n) univ := by
  simp [mem_graphedHypersurfaceTBar_iff]

@[fun_prop]
lemma analyticAt_flatGraphingFunC2 (x : ℂ × ℂ × ℂ) : AnalyticAt ℂ flatGraphingFunC2 x :=
  analyticAt_snd.comp analyticAt_snd

@[fun_prop]
lemma analyticAt_flatGraphingFunCn1 (n : ℕ) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    AnalyticAt ℂ (flatGraphingFunCn1 n) x :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) ↦ ℂ)
    (Fin.last n)).analyticAt x.2).comp analyticAt_snd

/-- `flatGraphingFunC2` satisfies `IsRealGraphingFunC2At` at every point of $\mathbb{C}^3$. -/
theorem isRealGraphingFunC2At_flatGraphingFunC2 (x : ℂ × ℂ × ℂ) :
    IsRealGraphingFunC2At flatGraphingFunC2 x :=
  isRealGraphingFunC2At_iff.mpr
    (Filter.Eventually.of_forall fun y ↦ by simp [conjGraphingFunC2_def])

/-- `flatGraphingFunCn1 n` satisfies `IsRealGraphingFunCn1At n` at every point. -/
theorem isRealGraphingFunCn1At_flatGraphingFunCn1 (n : ℕ)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    IsRealGraphingFunCn1At n (flatGraphingFunCn1 n) x :=
  isRealGraphingFunCn1At_iff.mpr
    (Filter.Eventually.of_forall fun y ↦ by simp [conjGraphingFunCn1_def])

@[simp]
lemma partialDerivC3_one_zero_zero_flatGraphingFunC2 (x : ℂ × ℂ × ℂ) :
    partialDerivC3 1 0 0 flatGraphingFunC2 x = 0 := by
  rw [partialDerivC3_one_zero_zero_eq, flatGraphingFunC2_def, dirDeriv_snd_snd_c3, dirZ_def]

@[simp]
lemma partialDerivC3_two_zero_zero_flatGraphingFunC2 (x : ℂ × ℂ × ℂ) :
    partialDerivC3 2 0 0 flatGraphingFunC2 x = 0 := by
  rw [congr_fun (partialDerivC3_succ_z 1 0 0 flatGraphingFunC2) x,
    funext partialDerivC3_one_zero_zero_flatGraphingFunC2, dirDeriv_const]

@[simp]
lemma partialDerivZCn1_flatGraphingFunCn1 (n : ℕ) (k : Fin n)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    partialDerivZCn1 k (flatGraphingFunCn1 n) x = 0 := by
  rw [partialDerivZCn1_def, flatGraphingFunCn1_def, dirDeriv_snd_apply_cn1, dirZCn1_snd]

/-- The Segre--Hachtroudi curvature tensor of `flatGraphingFunCn1 n` vanishes identically. -/
@[simp]
theorem segreHachtroudiCurvature_flatGraphingFunCn1 (n : ℕ)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) (k₁ k₂ l₁ l₂ : Fin n) :
    segreHachtroudiCurvature n (flatGraphingFunCn1 n) x k₁ k₂ l₁ l₂ = 0 :=
  segreHachtroudiCurvature_of_partialDerivZCn1_two_eq_zero
    (fun a b y ↦ by
      rw [funext (partialDerivZCn1_flatGraphingFunCn1 n b), partialDerivZCn1_def, dirDeriv_const])
    x k₁ k₂ l₁ l₂

/-- The scalar Segre--Levi determinant of `flatGraphingFunC2` vanishes identically. -/
@[simp]
theorem leviDetC2_flatGraphingFunC2 (x : ℂ × ℂ × ℂ) : leviDetC2 flatGraphingFunC2 x = 0 := by
  have h010 : partialDerivC3 0 1 0 flatGraphingFunC2 x = 0 := by
    rw [partialDerivC3_zero_one_zero_eq, flatGraphingFunC2_def, dirDeriv_snd_snd_c3, dirZBar_def]
  have h110 : partialDerivC3 1 1 0 flatGraphingFunC2 x = 0 := by
    rw [congr_fun (partialDerivC3_succ_z 0 1 0 flatGraphingFunC2) x,
      show partialDerivC3 0 1 0 flatGraphingFunC2 = fun _ ↦ 0 from funext fun y ↦ by
        rw [partialDerivC3_zero_one_zero_eq, flatGraphingFunC2_def, dirDeriv_snd_snd_c3,
          dirZBar_def],
      dirDeriv_const]
  rw [leviDetC2_eq, h010, h110]; ring

/-- `flatGraphingFunC2` is nowhere Segre--Levi nondegenerate. -/
theorem not_isLeviNondegenerateC2At_flatGraphingFunC2 (x : ℂ × ℂ × ℂ) :
    ¬ IsLeviNondegenerateC2At flatGraphingFunC2 x := by
  simp [isLeviNondegenerateC2At_iff]

/-- `flatGraphingFunC2` is nowhere Segre spherical (since it is nowhere Segre--Levi
nondegenerate). -/
theorem not_isSegreSphericalAt_flatGraphingFunC2 (x₀ : ℂ × ℂ × ℂ) :
    ¬ IsSegreSphericalAt flatGraphingFunC2 x₀ :=
  fun h ↦ not_isLeviNondegenerateC2At_flatGraphingFunC2 x₀ h.isLeviNondegenerateC2At

/-- For $n \ge 1$, the bundled Segre--Levi determinant of `flatGraphingFunCn1 n` vanishes
identically. -/
theorem leviDetCn1_flatGraphingFunCn1_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    leviDetCn1 n (flatGraphingFunCn1 n) x = 0 := by
  let k₀ : Fin n := ⟨0, hn⟩
  rw [leviDetCn1_def]
  refine Matrix.det_eq_zero_of_row_eq_zero k₀.succ fun μ ↦ ?_
  rw [leviMatrixCn1_succ, partialDerivZCn1_partialDerivTBarCn1_comm
    (analyticAt_flatGraphingFunCn1 n x) k₀ μ,
    funext (partialDerivZCn1_flatGraphingFunCn1 n k₀), partialDerivTBarCn1_def, dirDeriv_const]

/-- For $n \ge 1$, `flatGraphingFunCn1 n` is nowhere Segre--Levi nondegenerate. -/
theorem not_isLeviNondegenerateCn1At_flatGraphingFunCn1 {n : ℕ} (hn : 1 ≤ n)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    ¬ IsLeviNondegenerateCn1At n (flatGraphingFunCn1 n) x := by
  rw [isLeviNondegenerateCn1At_iff, leviDetCn1_flatGraphingFunCn1_eq_zero hn x]
  exact not_not.mpr rfl

/-- For $n \ge 1$, `flatGraphingFunCn1 n` is nowhere Segre--Hachtroudi flat (since it is nowhere
Segre--Levi nondegenerate). -/
theorem not_isSegreHachtroudiFlatAt_flatGraphingFunCn1 {n : ℕ} (hn : 1 ≤ n)
    (x₀ : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    ¬ IsSegreHachtroudiFlatAt n (flatGraphingFunCn1 n) x₀ :=
  fun h ↦ not_isLeviNondegenerateCn1At_flatGraphingFunCn1 hn x₀ h.isLeviNondegenerateCn1At

/-- For $n \ge 1$, the global graph `graphedHypersurfaceTBar n (flatGraphingFunCn1 n) univ` equals
the Levi-flat hyperplane $\{p \mid p.2.\mathrm{im} = 0\}$ and is not CR Levi nondegenerate at
$0$. -/
theorem not_isCRLeviNondegenerateAt_graphedHypersurfaceTBar_flatGraphingFunCn1 {n : ℕ}
    (hn : 1 ≤ n) :
    ¬ IsCRLeviNondegenerateAt (graphedHypersurfaceTBar n (flatGraphingFunCn1 n) univ) 0 := by
  let M := graphedHypersurfaceTBar n (flatGraphingFunCn1 n) univ
  let L : ((Fin n → ℂ) × ℂ) →L[ℝ] ℝ :=
    Complex.imCLM.comp (ContinuousLinearMap.snd ℝ (Fin n → ℂ) ℂ)
  have hL_ana : AnalyticOnNhd ℝ L univ := fun y _ ↦ L.analyticAt y
  have hM_eq : M ∩ univ = {y ∈ univ | L y = 0} := by
    ext y
    simp only [M, L, mem_inter_iff, mem_univ, and_true, true_and, mem_graphedHypersurfaceTBar_iff,
      flatGraphingFunCn1_apply, conjTBar_snd_last, mem_ofPred_eq, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', Complex.imCLM_apply]
    rw [Complex.ext_iff]
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, true_and]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hfd_eq : fderiv ℝ L 0 = L := L.fderiv
  have hfd_ne : fderiv ℝ L 0 ≠ 0 := by
    intro h0
    have heval := ContinuousLinearMap.ext_iff.mp (hfd_eq.symm.trans h0) (0, Complex.I)
    simp [L] at heval
  have hlevi0 : leviForm L 0 = 0 := by
    have hre : (L : (Fin n → ℂ) × ℂ → ℝ) = fun q ↦ ((-Complex.I) * q.2).re := by
      ext q; simp [L]
    have hhol : AnalyticAt ℂ (fun q : (Fin n → ℂ) × ℂ ↦ (-Complex.I) * q.2) 0 :=
      analyticAt_const.mul analyticAt_snd
    rw [hre]
    exact leviForm_re_eq_zero hhol.contDiffAt
  intro hcr
  have hall := (isCRLeviNondegenerateAt_iff_crHypersurfaceTangent_of_definingFun
    isOpen_univ (mem_univ 0) hL_ana hM_eq (by simp [L]) hfd_ne).mp hcr
  let k₀ : Fin n := ⟨0, hn⟩
  let v : (Fin n → ℂ) × ℂ := (Pi.single k₀ 1, 0)
  have hv_ne : v ≠ 0 := fun hv ↦ by
    have hk := congr_fun (congr_arg Prod.fst hv) k₀
    simp [v] at hk
  have hv_tan : v ∈ crHypersurfaceTangent n M 0 := by
    rw [crHypersurfaceTangent_eq_ker_extendRCLike isOpen_univ (mem_univ 0) hL_ana
      hM_eq (by simp [L]) hfd_ne, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      StrongDual.extendRCLike_apply, hfd_eq]
    simp [L, v]
  exact hv_ne (hall v hv_tan fun w _ ↦ by rw [hlevi0]; rfl)

/-- For $n \ge 1$, `graphedHypersurfaceTBar n (flatGraphingFunCn1 n) univ` is not pseudospherical
at $0$. -/
theorem not_isSomePseudoSphericalAt_graphedHypersurfaceTBar_flatGraphingFunCn1 {n : ℕ}
    (hn : 1 ≤ n) :
    ¬ IsSomePseudoSphericalAt n (graphedHypersurfaceTBar n (flatGraphingFunCn1 n) univ) 0 :=
  fun h ↦ not_isCRLeviNondegenerateAt_graphedHypersurfaceTBar_flatGraphingFunCn1 hn
    h.isCRLeviNondegenerateAt

/-- `graphedHypersurface flatGraphingFunC2 univ` is not spherical at $0$. -/
theorem not_isSphericalAt_graphedHypersurface_flatGraphingFunC2 :
    ¬ IsSphericalAt (graphedHypersurface flatGraphingFunC2 univ) 0 := by
  have h1 := not_isSomePseudoSphericalAt_graphedHypersurfaceTBar_flatGraphingFunCn1 (le_refl 1)
  rw [flatGraphingFunCn1_one_eq_comp, isSomePseudoSphericalAt_one_iff_isSphericalAt,
    show (univ : Set ((Fin 1 → ℂ) × ℂ)) = equivFinOneCn1 ⁻¹' univ from rfl,
    equivFinOneCn1_image_graphedHypersurfaceTBar, map_zero] at h1
  exact h1

/-- **Sharpness of Segre--Levi nondegeneracy in $\mathbb{C}^2$**: `flatGraphingFunC2` is entire and
intrinsically real over `Set.univ` with $0 \in \Gamma_{\Theta_{\mathrm{flat}}}(\mathbb{C}^2)$ and
identically vanishing $\Theta_{zz}$, yet fails Segre--Levi nondegeneracy (hence also
`IsSegreSphericalAt`) at $0$ and its graph is not spherical at $0$. -/
theorem sharpness_isLeviNondegenerate_c2 :
    (0 : ℂ × ℂ) ∈ graphedHypersurface flatGraphingFunC2 univ ∧
      AnalyticAt ℂ flatGraphingFunC2 0 ∧
      IsRealGraphingFunC2At flatGraphingFunC2 0 ∧
      (∀ x, partialDerivC3 2 0 0 flatGraphingFunC2 x = 0) ∧
      ¬ IsSegreSphericalAt flatGraphingFunC2 0 ∧
      ¬ IsLeviNondegenerateC2At flatGraphingFunC2 0 ∧
      ¬ IsSphericalAt (graphedHypersurface flatGraphingFunC2 univ) 0 :=
  ⟨zero_mem_graphedHypersurface_flatGraphingFunC2,
    analyticAt_flatGraphingFunC2 0,
    isRealGraphingFunC2At_flatGraphingFunC2 0,
    partialDerivC3_two_zero_zero_flatGraphingFunC2,
    not_isSegreSphericalAt_flatGraphingFunC2 0,
    not_isLeviNondegenerateC2At_flatGraphingFunC2 0,
    not_isSphericalAt_graphedHypersurface_flatGraphingFunC2⟩

/-- **Sharpness of Segre--Levi nondegeneracy in $\mathbb{C}^{n+1}$ ($n \ge 1$)**:
`flatGraphingFunCn1 n` is entire and intrinsically real over `Set.univ` with identically vanishing
Segre--Hachtroudi curvature tensor, yet fails Segre--Levi nondegeneracy (hence also
`IsSegreHachtroudiFlatAt`) and CR Levi nondegeneracy at $0$, so its graph is not pseudospherical at
$0$. -/
theorem sharpness_isLeviNondegenerate_cn1 {n : ℕ} (hn : 1 ≤ n) :
    (0 : (Fin n → ℂ) × ℂ) ∈ graphedHypersurfaceTBar n (flatGraphingFunCn1 n) univ ∧
      AnalyticAt ℂ (flatGraphingFunCn1 n) 0 ∧
      IsRealGraphingFunCn1At n (flatGraphingFunCn1 n) 0 ∧
      (∀ x k₁ k₂ l₁ l₂, segreHachtroudiCurvature n (flatGraphingFunCn1 n) x k₁ k₂ l₁ l₂ = 0) ∧
      ¬ IsSegreHachtroudiFlatAt n (flatGraphingFunCn1 n) 0 ∧
      ¬ IsLeviNondegenerateCn1At n (flatGraphingFunCn1 n) 0 ∧
      ¬ IsCRLeviNondegenerateAt (graphedHypersurfaceTBar n (flatGraphingFunCn1 n) univ) 0 ∧
      ¬ IsSomePseudoSphericalAt n (graphedHypersurfaceTBar n (flatGraphingFunCn1 n) univ) 0 :=
  ⟨zero_mem_graphedHypersurfaceTBar_flatGraphingFunCn1 n,
    analyticAt_flatGraphingFunCn1 n 0,
    isRealGraphingFunCn1At_flatGraphingFunCn1 n 0,
    segreHachtroudiCurvature_flatGraphingFunCn1 n,
    not_isSegreHachtroudiFlatAt_flatGraphingFunCn1 hn 0,
    not_isLeviNondegenerateCn1At_flatGraphingFunCn1 hn 0,
    not_isCRLeviNondegenerateAt_graphedHypersurfaceTBar_flatGraphingFunCn1 hn,
    not_isSomePseudoSphericalAt_graphedHypersurfaceTBar_flatGraphingFunCn1 hn⟩

end LeviNondegeneracySharpness

/-! ### Part (c): Necessity of the Intrinsic Reality Condition -/

section IntrinsicRealitySharpness

open Set Filter Finset Matrix Metric
open scoped Topology

/-- Non-real complexified graphing function
$\Theta_{\mathrm{nr}}(z, \underline{z}, \underline{w}) = i \underline{w} + 2 i z \underline{z}$ on
$\mathbb{C}^3$. -/
noncomputable def nonRealGraphingFunC2 (x : ℂ × ℂ × ℂ) : ℂ :=
  Complex.I * x.2.2 + 2 * Complex.I * x.1 * x.2.1

lemma nonRealGraphingFunC2_def :
    nonRealGraphingFunC2 =
      fun x : ℂ × ℂ × ℂ ↦ Complex.I * x.2.2 + 2 * Complex.I * x.1 * x.2.1 := rfl

@[simp, grind =]
lemma nonRealGraphingFunC2_apply (x : ℂ × ℂ × ℂ) :
    nonRealGraphingFunC2 x = Complex.I * x.2.2 + 2 * Complex.I * x.1 * x.2.1 := rfl

/-- Non-real bundled complexified graphing function
$\Theta_{n, \mathrm{nr}}(z, \underline{t}) = i \underline{t}_{n+1} +
2 i \sum_{j=0}^{n-1} z_j \underline{t}_j$ on
$(\mathrm{Fin}\, n \to \mathbb{C}) \times (\mathrm{Fin}\, (n + 1) \to \mathbb{C})$. -/
noncomputable def nonRealGraphingFunCn1 (n : ℕ) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) : ℂ :=
  Complex.I * x.2 (Fin.last n) + 2 * Complex.I * ∑ j : Fin n, x.1 j * x.2 (Fin.castSucc j)

lemma nonRealGraphingFunCn1_def (n : ℕ) :
    nonRealGraphingFunCn1 n = fun x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦
      Complex.I * x.2 (Fin.last n) + 2 * Complex.I * ∑ j : Fin n, x.1 j * x.2 (Fin.castSucc j) :=
  rfl

@[simp, grind =] lemma nonRealGraphingFunCn1_apply (n : ℕ) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    nonRealGraphingFunCn1 n x =
      Complex.I * x.2 (Fin.last n) + 2 * Complex.I * ∑ j : Fin n, x.1 j * x.2 (Fin.castSucc j) :=
  rfl

lemma nonRealGraphingFunCn1_one_eq_comp :
    nonRealGraphingFunCn1 1 = nonRealGraphingFunC2 ∘ equivFinOneGraphArg := by
  ext x
  simp only [nonRealGraphingFunCn1_apply, Fin.sum_univ_one, Function.comp_apply,
    equivFinOneGraphArg_apply, nonRealGraphingFunC2_apply]
  change Complex.I * x.2 1 + 2 * Complex.I * (x.1 0 * x.2 0) =
    Complex.I * x.2 1 + 2 * Complex.I * x.1 0 * x.2 0; ring

lemma zero_mem_graphedHypersurfaceTBar_nonRealGraphingFunCn1 (n : ℕ) :
    (0 : (Fin n → ℂ) × ℂ) ∈ graphedHypersurfaceTBar n (nonRealGraphingFunCn1 n) univ := by
  simp [mem_graphedHypersurfaceTBar_iff]

lemma zero_mem_graphedHypersurface_nonRealGraphingFunC2 :
    (0 : ℂ × ℂ) ∈ graphedHypersurface nonRealGraphingFunC2 univ := by
  simp [mem_graphedHypersurface_iff]

private lemma analyticAt_fst_nr {n : ℕ} (j : Fin n) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    AnalyticAt ℂ (fun q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ q.1 j) x :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).analyticAt x.1).comp
    analyticAt_fst

private lemma analyticAt_snd_nr {n : ℕ} (ν : Fin (n + 1)) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    AnalyticAt ℂ (fun q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ q.2 ν) x :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) ↦ ℂ) ν).analyticAt x.2).comp
    analyticAt_snd

@[fun_prop] lemma analyticAt_nonRealGraphingFunCn1 (n : ℕ) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    AnalyticAt ℂ (nonRealGraphingFunCn1 n) x := by
  rw [nonRealGraphingFunCn1_def]
  exact (analyticAt_const.mul (analyticAt_snd_nr (Fin.last n) x)).add
    (analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
      (analyticAt_fst_nr j x).mul (analyticAt_snd_nr (Fin.castSucc j) x)))

@[fun_prop] lemma analyticAt_nonRealGraphingFunC2 (x : ℂ × ℂ × ℂ) :
    AnalyticAt ℂ nonRealGraphingFunC2 x := by
  rw [nonRealGraphingFunC2_def]
  exact (analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd)).add
    ((analyticAt_const.mul analyticAt_fst).mul (analyticAt_fst.comp analyticAt_snd))

private lemma dirDeriv_nonRealGraphingFunCn1 {n : ℕ} (v x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    dirDeriv ℂ v (nonRealGraphingFunCn1 n) x = Complex.I * v.2 (Fin.last n) + 2 * Complex.I *
      ∑ j : Fin n, (v.1 j * x.2 (Fin.castSucc j) + x.1 j * v.2 (Fin.castSucc j)) := by
  have hterm : ∀ j : Fin n, DifferentiableAt ℂ
      (fun q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ q.1 j * q.2 (Fin.castSucc j)) x :=
    fun j ↦ (differentiableAt_fst_apply_cn1 j x).mul
      (differentiableAt_snd_apply_cn1 (Fin.castSucc j) x)
  have hsum : DifferentiableAt ℂ
      (fun q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ ∑ j : Fin n, q.1 j * q.2 (Fin.castSucc j)) x :=
    DifferentiableAt.fun_sum fun j _ ↦ hterm j
  have hlast := differentiableAt_snd_apply_cn1 (Fin.last n) x
  rw [nonRealGraphingFunCn1_def,
    dirDeriv_add v (hlast.const_mul Complex.I) (hsum.const_mul (2 * Complex.I)),
    dirDeriv_const_mul v Complex.I hlast, dirDeriv_snd_apply_cn1,
    dirDeriv_const_mul v (2 * Complex.I) hsum, dirDeriv_finset_sum v Finset.univ fun j _ ↦ hterm j]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dirDeriv_mul v (differentiableAt_fst_apply_cn1 j x)
    (differentiableAt_snd_apply_cn1 (Fin.castSucc j) x), dirDeriv_fst_apply_cn1,
    dirDeriv_snd_apply_cn1]

@[simp] lemma partialDerivZCn1_nonRealGraphingFunCn1 (n : ℕ) (m : Fin n)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    partialDerivZCn1 m (nonRealGraphingFunCn1 n) x = 2 * Complex.I * x.2 (Fin.castSucc m) := by
  rw [partialDerivZCn1_def, dirDeriv_nonRealGraphingFunCn1, dirZCn1_snd, mul_zero, zero_add]
  simp only [dirZCn1_fst, dirZCn1_snd, mul_zero, add_zero]
  rw [Finset.sum_eq_single m (fun j _ hjm ↦ by simp [Pi.single_eq_of_ne hjm])
    (fun hm ↦ False.elim (hm (Finset.mem_univ m)))]; simp

private lemma partialDerivTBarCn1_last_nonRealGraphingFunCn1 (n : ℕ)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    partialDerivTBarCn1 (Fin.last n) (nonRealGraphingFunCn1 n) x = Complex.I := by
  rw [partialDerivTBarCn1_def, dirDeriv_nonRealGraphingFunCn1]
  simp only [dirTBarCn1_fst, dirTBarCn1_snd, Pi.single_eq_same, mul_one, zero_mul,
    Pi.single_eq_of_ne (Fin.castSucc_ne_last _), mul_zero, Finset.sum_const_zero, add_zero]

private lemma partialDerivTBarCn1_castSucc_nonRealGraphingFunCn1 (n : ℕ) (m : Fin n)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    partialDerivTBarCn1 (Fin.castSucc m) (nonRealGraphingFunCn1 n) x = 2 * Complex.I * x.1 m := by
  rw [partialDerivTBarCn1_def, dirDeriv_nonRealGraphingFunCn1]
  simp only [dirTBarCn1_fst, dirTBarCn1_snd, Pi.single_eq_of_ne (Fin.castSucc_ne_last m).symm,
    mul_zero, zero_mul, zero_add]
  rw [Finset.sum_eq_single m
    (fun j _ hjm ↦ by simp [Pi.single_eq_of_ne (Fin.castSucc_inj.ne.mpr hjm)])
    (fun hm ↦ False.elim (hm (Finset.mem_univ m)))]
  simp

/-- The bundled Segre--Levi determinant of `nonRealGraphingFunCn1 n` equals $i (-2i)^n$ at every
point. -/
@[simp]
theorem leviDetCn1_nonRealGraphingFunCn1 (n : ℕ) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    leviDetCn1 n (nonRealGraphingFunCn1 n) x = Complex.I * (-2 * Complex.I) ^ n := by
  have hcol_last : ∀ k : Fin n,
      leviMatrixCn1 n (nonRealGraphingFunCn1 n) x k.succ (Fin.last n) = 0 := fun k ↦ by
    rw [leviMatrixCn1_succ,
      funext (partialDerivTBarCn1_last_nonRealGraphingFunCn1 n),
      partialDerivZCn1_def, dirDeriv_const]
  have hsub : ∀ i m : Fin n,
      leviMatrixCn1 n (nonRealGraphingFunCn1 n) x i.succ (Fin.castSucc m) =
        if i = m then 2 * Complex.I else 0 := fun i m ↦ by
    rw [leviMatrixCn1_succ,
      funext (partialDerivTBarCn1_castSucc_nonRealGraphingFunCn1 n m),
      partialDerivZCn1_def,
      dirDeriv_const_mul (dirZCn1 i) (2 * Complex.I) (differentiableAt_fst_apply_cn1 m x),
      dirDeriv_fst_apply_cn1, dirZCn1_fst]
    by_cases him : i = m
    · subst him; simp
    · simp [him]
  rw [leviDetCn1_def, Matrix.det_succ_column _ (Fin.last n),
    Finset.sum_eq_single 0
      (fun i _ hi0 ↦ by obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hi0; simp [hcol_last k])
      (fun h0 ↦ False.elim (h0 (Finset.mem_univ 0)))]
  have hminor : (leviMatrixCn1 n (nonRealGraphingFunCn1 n) x).submatrix
      (Fin.succAbove 0) (Fin.succAbove (Fin.last n)) =
      Matrix.diagonal fun _ : Fin n ↦ 2 * Complex.I := by
    ext i m
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last, hsub,
      Matrix.diagonal_apply]
  rw [hminor, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    leviMatrixCn1_zero, partialDerivTBarCn1_last_nonRealGraphingFunCn1]
  simp only [Fin.val_zero, Fin.val_last, zero_add]
  calc
    (-1 : ℂ) ^ n * Complex.I * (2 * Complex.I) ^ n
        = Complex.I * ((-1 : ℂ) ^ n * (2 * Complex.I) ^ n) := by ring
    _ = Complex.I * (-2 * Complex.I) ^ n := by
        rw [← mul_pow]; congr 2; ring

/-- The scalar Segre--Levi determinant of `nonRealGraphingFunC2` equals $2$ at every point. -/
@[simp]
theorem leviDetC2_nonRealGraphingFunC2 (x : ℂ × ℂ × ℂ) :
    leviDetC2 nonRealGraphingFunC2 x = 2 := by
  have h := leviDetCn1_one_comp_equivFinOneGraphArg nonRealGraphingFunC2
    (equivFinOneGraphArg.symm x)
  rw [equivFinOneGraphArg.apply_symm_apply, ← nonRealGraphingFunCn1_one_eq_comp,
    leviDetCn1_nonRealGraphingFunCn1] at h
  rw [← h, pow_one]
  calc
    Complex.I * (-2 * Complex.I) = -2 * Complex.I ^ 2 := by ring
    _ = 2 := by rw [Complex.I_sq]; ring

/-- `nonRealGraphingFunCn1 n` is Segre--Levi nondegenerate at every point. -/
theorem isLeviNondegenerateCn1At_nonRealGraphingFunCn1 (n : ℕ)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    IsLeviNondegenerateCn1At n (nonRealGraphingFunCn1 n) x := by
  rw [isLeviNondegenerateCn1At_iff, leviDetCn1_nonRealGraphingFunCn1]
  exact mul_ne_zero Complex.I_ne_zero
    (pow_ne_zero n (mul_ne_zero (by norm_num) Complex.I_ne_zero))

/-- `nonRealGraphingFunC2` is Segre--Levi nondegenerate at every point. -/
theorem isLeviNondegenerateC2At_nonRealGraphingFunC2 (x : ℂ × ℂ × ℂ) :
    IsLeviNondegenerateC2At nonRealGraphingFunC2 x := by
  rw [isLeviNondegenerateC2At_iff, leviDetC2_nonRealGraphingFunC2]
  exact two_ne_zero

/-- `nonRealGraphingFunCn1 n` is Segre--Hachtroudi flat at every point. -/
theorem isSegreHachtroudiFlatAt_nonRealGraphingFunCn1 (n : ℕ)
    (x₀ : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    IsSegreHachtroudiFlatAt n (nonRealGraphingFunCn1 n) x₀ :=
  isSegreHachtroudiFlatAt_of_partialDerivZCn1_two_eq_zero
    (analyticAt_nonRealGraphingFunCn1 n x₀)
    (isLeviNondegenerateCn1At_nonRealGraphingFunCn1 n x₀)
    (fun a b x ↦ by
      rw [funext (partialDerivZCn1_nonRealGraphingFunCn1 n b), partialDerivZCn1_def,
        dirDeriv_const_mul (dirZCn1 a) (2 * Complex.I)
          (differentiableAt_snd_apply_cn1 (Fin.castSucc b) x),
        dirDeriv_snd_apply_cn1, dirZCn1_snd, mul_zero])

@[simp]
lemma partialDerivC3_two_zero_zero_nonRealGraphingFunC2 (x : ℂ × ℂ × ℂ) :
    partialDerivC3 2 0 0 nonRealGraphingFunC2 x = 0 := by
  have h1 : partialDerivC3 1 0 0 nonRealGraphingFunC2 =
      fun y : ℂ × ℂ × ℂ ↦ (2 * Complex.I) * y.2.1 := by
    ext y
    have h22 : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ q.2.2) y :=
      differentiableAt_snd.comp y differentiableAt_snd
    have h21 : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ q.2.1) y :=
      differentiableAt_fst.comp y differentiableAt_snd
    have hmul : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ q.1 * q.2.1) y :=
      differentiableAt_fst.fun_mul h21
    rw [partialDerivC3_one_zero_zero_eq, nonRealGraphingFunC2_def,
      show (fun q : ℂ × ℂ × ℂ ↦ Complex.I * q.2.2 + 2 * Complex.I * q.1 * q.2.1) =
        fun q ↦ Complex.I * q.2.2 + (2 * Complex.I) * (q.1 * q.2.1) from
        funext fun _ ↦ by ring,
      dirDeriv_add dirZ (h22.const_mul Complex.I) (hmul.const_mul (2 * Complex.I)),
      dirDeriv_const_mul dirZ Complex.I h22, dirDeriv_snd_snd_c3,
      dirDeriv_const_mul dirZ (2 * Complex.I) hmul,
      dirDeriv_mul dirZ differentiableAt_fst h21, dirDeriv_fst_c3, dirDeriv_snd_fst_c3,
      dirZ_def]
    simp
  have hx21 : DifferentiableAt ℂ (fun y : ℂ × ℂ × ℂ ↦ y.2.1) x :=
    differentiableAt_fst.comp x differentiableAt_snd
  rw [congr_fun (partialDerivC3_succ_z 1 0 0 nonRealGraphingFunC2) x, h1,
    dirDeriv_const_mul dirZ (2 * Complex.I) hx21, dirDeriv_snd_fst_c3, dirZ_def]
  simp

/-- `nonRealGraphingFunC2` is Segre spherical at every point of $\mathbb{C}^3$. -/
theorem isSegreSphericalAt_nonRealGraphingFunC2 (x₀ : ℂ × ℂ × ℂ) :
    IsSegreSphericalAt nonRealGraphingFunC2 x₀ :=
  isSegreSphericalAt_of_partialDerivC3_two_eq_zero
    (analyticAt_nonRealGraphingFunC2 x₀)
    (isLeviNondegenerateC2At_nonRealGraphingFunC2 x₀)
    partialDerivC3_two_zero_zero_nonRealGraphingFunC2

/-- For $n \ge 1$, `nonRealGraphingFunCn1 n` fails `IsRealGraphingFunCn1At` at $0$. -/
theorem not_isRealGraphingFunCn1At_nonRealGraphingFunCn1 {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsRealGraphingFunCn1At n (nonRealGraphingFunCn1 n) 0 := by
  intro hreal
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (isRealGraphingFunCn1At_iff.mp hreal)
  let r : ℝ := ε / 2
  have hr_pos : 0 < r := half_pos hε
  let j₀ : Fin n := ⟨0, hn⟩
  let xr : (Fin n → ℂ) × (Fin (n + 1) → ℂ) :=
    (Pi.single j₀ (r : ℂ), Pi.single (Fin.castSucc j₀) (r : ℂ))
  have hxr_ball : xr ∈ Metric.ball 0 ε := by
    rw [mem_ball, dist_zero_right, Prod.norm_mk, Pi.norm_single, Pi.norm_single,
      Complex.norm_real, max_self, Real.norm_of_nonneg hr_pos.le]
    exact half_lt_self hε
  have heq := hball xr hxr_ball
  have hlast : xr.2 (Fin.last n) = 0 := by simp [xr]
  have hsum1 : (∑ j : Fin n, xr.1 j * xr.2 (Fin.castSucc j)) = (r : ℂ) ^ 2 := by
    rw [Finset.sum_eq_single j₀
      (fun j _ hj ↦ by simp [xr, Pi.single_eq_of_ne hj])
      (fun hj ↦ False.elim (hj (Finset.mem_univ j₀)))]
    simp [xr, sq]
  have hΘxr : nonRealGraphingFunCn1 n xr = 2 * Complex.I * (r : ℂ) ^ 2 := by
    rw [nonRealGraphingFunCn1_apply, hlast, mul_zero, zero_add, hsum1]
  have hsum2 : (∑ j : Fin n,
      star (xr.2 (Fin.castSucc j)) *
        star (Fin.snoc (α := fun _ : Fin (n + 1) ↦ ℂ) xr.1
          (nonRealGraphingFunCn1 n xr) (Fin.castSucc j))) = (r : ℂ) ^ 2 := by
    rw [Finset.sum_eq_single j₀
      (fun j _ hj ↦ by simp [xr, Fin.snoc_castSucc, Pi.single_eq_of_ne hj])
      (fun hj ↦ False.elim (hj (Finset.mem_univ j₀)))]
    simp [xr, Fin.snoc_castSucc, Complex.conj_ofReal, sq]
  change conjGraphingFunCn1 n (nonRealGraphingFunCn1 n)
      (fun j ↦ xr.2 (Fin.castSucc j),
        Fin.snoc (α := fun _ : Fin (n + 1) ↦ ℂ) xr.1 (nonRealGraphingFunCn1 n xr)) =
    xr.2 (Fin.last n) at heq
  rw [conjGraphingFunCn1_def, nonRealGraphingFunCn1_apply] at heq
  dsimp only at heq
  rw [Fin.snoc_last, hsum2, hΘxr, hlast] at heq
  rw [star_eq_zero] at heq
  have halg : Complex.I * star (2 * Complex.I * (r : ℂ) ^ 2) + 2 * Complex.I * (r : ℂ) ^ 2 =
      (2 + 2 * Complex.I) * ((r ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.star_def, map_mul, map_pow, map_ofNat, Complex.conj_I,
      Complex.conj_ofReal, Complex.ofReal_pow]
    calc
      Complex.I * (2 * -Complex.I * (r : ℂ) ^ 2) + 2 * Complex.I * (r : ℂ) ^ 2
          = (-2 * Complex.I ^ 2 + 2 * Complex.I) * (r : ℂ) ^ 2 := by ring
      _ = (2 + 2 * Complex.I) * (r : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  rw [halg] at heq
  have h2i : (2 + 2 * Complex.I : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congr_arg Complex.re h0; norm_num at hre
  exact mul_ne_zero h2i (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hr_pos).ne') heq

/-- `nonRealGraphingFunC2` fails `IsRealGraphingFunC2At` at $0$. -/
theorem not_isRealGraphingFunC2At_nonRealGraphingFunC2 :
    ¬ IsRealGraphingFunC2At nonRealGraphingFunC2 0 := by
  have hiff := @isRealGraphingFunCn1At_one_comp_equivFinOneGraphArg_iff nonRealGraphingFunC2 0
  rw [← nonRealGraphingFunCn1_one_eq_comp, map_zero] at hiff
  exact fun h ↦ not_isRealGraphingFunCn1At_nonRealGraphingFunCn1 (le_refl 1) (hiff.mpr h)

/-- The global graph of `nonRealGraphingFunCn1 n` over `Set.univ` equals the real line
$\{p \mid p.1 = 0 \wedge p.2.\mathrm{re} = p.2.\mathrm{im}\}$. -/
theorem graphedHypersurfaceTBar_nonRealGraphingFunCn1_univ (n : ℕ) :
    graphedHypersurfaceTBar n (nonRealGraphingFunCn1 n) univ =
      {p | p.1 = 0 ∧ p.2.re = p.2.im} := by
  ext p
  simp only [mem_graphedHypersurfaceTBar_iff, mem_univ, true_and, nonRealGraphingFunCn1_apply,
    conjTBar_fst, conjTBar_snd_last, conjTBar_snd_castSucc, mem_ofPred_eq]
  have hsum : (∑ j : Fin n, p.1 j * star (p.1 j)) =
      ((∑ j : Fin n, Complex.normSq (p.1 j) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.star_def, Complex.mul_conj]
  rw [hsum, Complex.ext_iff]
  simp only [Complex.star_def, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im]
  constructor
  · rintro ⟨hre, him⟩
    have h1 : p.2.re = p.2.im := by linarith
    have h0 : ∑ j : Fin n, Complex.normSq (p.1 j) = 0 := by linarith
    refine ⟨funext fun j ↦ Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg (p.1 i)).mp h0 j
        (Finset.mem_univ j)), h1⟩
  · rintro ⟨hp1, hre⟩
    have h0 : ∑ j : Fin n, Complex.normSq (p.1 j) = 0 := by simp [hp1]
    rw [h0]
    exact ⟨by linarith, by linarith⟩

/-- The global graph of `nonRealGraphingFunC2` over `Set.univ` equals the real line
$\{p \mid p.1 = 0 \wedge p.2.\mathrm{re} = p.2.\mathrm{im}\}$. -/
theorem graphedHypersurface_nonRealGraphingFunC2_univ :
    graphedHypersurface nonRealGraphingFunC2 univ = {p | p.1 = 0 ∧ p.2.re = p.2.im} := by
  ext p
  have hmem := equivFinOneCn1_mem_graphedHypersurface_iff
    (U := univ) (Θ := nonRealGraphingFunC2) (p := equivFinOneCn1.symm p)
  rw [equivFinOneCn1.apply_symm_apply, preimage_univ, ← nonRealGraphingFunCn1_one_eq_comp,
    graphedHypersurfaceTBar_nonRealGraphingFunCn1_univ] at hmem
  rw [hmem]
  simp only [mem_ofPred_eq, equivFinOneCn1_symm_apply]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨congr_fun h1 0, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨funext fun i ↦ ?_, h2⟩⟩
  rw [Fin.eq_zero i]; exact h1

private noncomputable def nonRealGraphCn1HomeomorphReal (n : ℕ) :
    ↥(graphedHypersurfaceTBar n (nonRealGraphingFunCn1 n) univ) ≃ₜ ℝ where
  toFun q := q.1.2.re
  invFun t := ⟨(0, (t : ℂ) + (t : ℂ) * Complex.I), by
    rw [graphedHypersurfaceTBar_nonRealGraphingFunCn1_univ]; simp⟩
  left_inv q := by
    let p : (Fin n → ℂ) × ℂ := q.1
    have hp : p ∈ graphedHypersurfaceTBar n (nonRealGraphingFunCn1 n) univ := q.2
    rw [graphedHypersurfaceTBar_nonRealGraphingFunCn1_univ] at hp
    refine Subtype.ext (Prod.ext hp.1.symm (Complex.ext (by simp) (by simp [p, hp.2])))
  right_inv t := by simp
  continuous_toFun := (Complex.reCLM.continuous.comp continuous_snd).comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk (Complex.continuous_ofReal.add
    (Complex.continuous_ofReal.mul continuous_const))).subtype_mk _

private noncomputable def nonRealGraphC2HomeomorphReal :
    ↥(graphedHypersurface nonRealGraphingFunC2 univ) ≃ₜ ℝ where
  toFun q := q.1.2.re
  invFun t := ⟨(0, (t : ℂ) + (t : ℂ) * Complex.I), by
    rw [graphedHypersurface_nonRealGraphingFunC2_univ]; simp⟩
  left_inv q := by
    let p : ℂ × ℂ := q.1
    have hp : p ∈ graphedHypersurface nonRealGraphingFunC2 univ := q.2
    rw [graphedHypersurface_nonRealGraphingFunC2_univ] at hp
    refine Subtype.ext (Prod.ext hp.1.symm (Complex.ext (by simp) (by simp [p, hp.2])))
  right_inv t := by simp
  continuous_toFun := (Complex.reCLM.continuous.comp continuous_snd).comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (continuous_const.prodMk
    (Complex.continuous_ofReal.add (Complex.continuous_ofReal.mul continuous_const))) fun t ↦ by
      rw [graphedHypersurface_nonRealGraphingFunC2_univ]; simp

/-- The Lebesgue covering dimension of `graphedHypersurfaceTBar n (nonRealGraphingFunCn1 n) univ`
equals $1$. -/
theorem coveringDim_graphedHypersurfaceTBar_nonRealGraphingFunCn1_univ (n : ℕ) :
    coveringDim ↥(graphedHypersurfaceTBar n (nonRealGraphingFunCn1 n) univ) = 1 := by
  rw [(nonRealGraphCn1HomeomorphReal n).coveringDim_congr,
    (Homeomorph.funUnique (Fin 1) ℝ).symm.coveringDim_congr, coveringDim_pi_real 1]
  rfl

/-- The Lebesgue covering dimension of `graphedHypersurface nonRealGraphingFunC2 univ` equals
$1$. -/
theorem coveringDim_graphedHypersurface_nonRealGraphingFunC2_univ :
    coveringDim ↥(graphedHypersurface nonRealGraphingFunC2 univ) = 1 := by
  rw [nonRealGraphC2HomeomorphReal.coveringDim_congr,
    (Homeomorph.funUnique (Fin 1) ℝ).symm.coveringDim_congr, coveringDim_pi_real 1]
  rfl

private noncomputable def heisenbergRealParam (n l : ℕ) (v : Fin (2 * n + 1) → ℝ) :
    (Fin n → ℂ) × ℂ :=
  let z : Fin n → ℂ := fun j ↦
    (v ⟨2 * j.1, by omega⟩ : ℂ) + (v ⟨2 * j.1 + 1, by omega⟩ : ℂ) * Complex.I
  (z, (v ⟨2 * n, by omega⟩ : ℂ) +
    Complex.I * ∑ j : Fin n, heisenbergSign l j * z j * star (z j))

private lemma heisenbergRealParam_sum_star (n l : ℕ) (v : Fin (2 * n + 1) → ℝ) :
    let z : Fin n → ℂ := fun j ↦
      (v ⟨2 * j.1, by omega⟩ : ℂ) + (v ⟨2 * j.1 + 1, by omega⟩ : ℂ) * Complex.I
    star (∑ j : Fin n, heisenbergSign l j * z j * star (z j)) =
      ∑ j : Fin n, heisenbergSign l j * z j * star (z j) := by
  intro z
  have hstar_sign : ∀ j : Fin n, star (heisenbergSign l j) = heisenbergSign l j := fun j ↦ by
    by_cases hj : (j : ℕ) < l
    · rw [heisenbergSign_of_lt hj]; simp
    · rw [heisenbergSign_of_le (not_lt.mp hj)]; simp
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_mul', star_mul', star_star, hstar_sign j]
  ring

private lemma continuous_heisenbergRealParam (n l : ℕ) :
    Continuous (heisenbergRealParam n l) := by
  have hz : ∀ j : Fin n, Continuous (fun v : Fin (2 * n + 1) → ℝ ↦
      (v ⟨2 * j.1, by omega⟩ : ℂ) + (v ⟨2 * j.1 + 1, by omega⟩ : ℂ) * Complex.I) := fun j ↦
    (Complex.continuous_ofReal.comp (continuous_apply _)).add
      ((Complex.continuous_ofReal.comp (continuous_apply _)).mul continuous_const)
  have hsum : ∀ s : Finset (Fin n), Continuous (fun v : Fin (2 * n + 1) → ℝ ↦
      ∑ j ∈ s, heisenbergSign l j *
        ((v ⟨2 * j.1, by omega⟩ : ℂ) + (v ⟨2 * j.1 + 1, by omega⟩ : ℂ) * Complex.I) *
        star ((v ⟨2 * j.1, by omega⟩ : ℂ) + (v ⟨2 * j.1 + 1, by omega⟩ : ℂ) * Complex.I)) :=
    fun s ↦ Finset.induction_on s (by simpa using continuous_const) fun j t hjt ih ↦ by
      simp only [Finset.sum_insert hjt]
      exact ((continuous_const.mul (hz j)).mul (continuous_star.comp (hz j))).add ih
  exact (continuous_pi hz).prodMk ((Complex.continuous_ofReal.comp (continuous_apply _)).add
    (continuous_const.mul (hsum Finset.univ)))

private lemma heisenbergRealParam_zero (n l : ℕ) : heisenbergRealParam n l 0 = 0 := by
  ext j <;> simp [heisenbergRealParam]

private lemma heisenbergRealParam_mem (n l : ℕ) (v : Fin (2 * n + 1) → ℝ) :
    heisenbergRealParam n l v ∈ heisenbergPseudosphere n l := by
  let z : Fin n → ℂ := fun j ↦
    (v ⟨2 * j.1, by omega⟩ : ℂ) + (v ⟨2 * j.1 + 1, by omega⟩ : ℂ) * Complex.I
  have hstar_sum := heisenbergRealParam_sum_star n l v
  rw [mem_heisenbergPseudosphere_iff]
  change (v ⟨2 * n, by omega⟩ : ℂ) +
      Complex.I * ∑ j : Fin n, heisenbergSign l j * z j * star (z j) =
    star ((v ⟨2 * n, by omega⟩ : ℂ) +
      Complex.I * ∑ j : Fin n, heisenbergSign l j * z j * star (z j)) +
    2 * Complex.I * ∑ j : Fin n, heisenbergSign l j * z j * star (z j)
  rw [star_add, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_mul',
    hstar_sum, Complex.star_def, Complex.conj_I]
  ring

private lemma injective_heisenbergRealParam (n l : ℕ) :
    Function.Injective (heisenbergRealParam n l) := by
  have hzero_im : ∀ w : ℂ, star w = w → w.im = 0 := fun w hw ↦ by
    have hi := congr_arg Complex.im hw
    rw [Complex.star_def, Complex.conj_im] at hi
    linarith
  intro v₁ v₂ h
  have hz : ∀ j : Fin n, (heisenbergRealParam n l v₁).1 j = (heisenbergRealParam n l v₂).1 j :=
    fun j ↦ congr_fun (congr_arg Prod.fst h) j
  have hw := congr_arg Prod.snd h
  have hre_last : ∀ v : Fin (2 * n + 1) → ℝ,
      (heisenbergRealParam n l v).2.re = v ⟨2 * n, by omega⟩ := fun v ↦ by
    have him := hzero_im _ (heisenbergRealParam_sum_star n l v)
    dsimp only [heisenbergRealParam]
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, him, sub_zero, add_zero]
  funext k
  by_cases hk : k.1 = 2 * n
  · have hkeq : k = ⟨2 * n, by omega⟩ := Fin.ext hk
    rw [hkeq, ← hre_last v₁, ← hre_last v₂, hw]
  · have hlt : k.1 < 2 * n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.2) hk
    let j : Fin n := ⟨k.1 / 2, by omega⟩
    have hzj := hz j
    change (v₁ ⟨2 * j.1, by omega⟩ : ℂ) + (v₁ ⟨2 * j.1 + 1, by omega⟩ : ℂ) * Complex.I =
      (v₂ ⟨2 * j.1, by omega⟩ : ℂ) + (v₂ ⟨2 * j.1 + 1, by omega⟩ : ℂ) * Complex.I at hzj
    rcases Nat.mod_two_eq_zero_or_one k.1 with hmod | hmod
    · have hkeq : k = ⟨2 * j.1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      have hre := congr_arg Complex.re hzj
      simp at hre
      rwa [hkeq]
    · have hkeq : k = ⟨2 * j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      have him := congr_arg Complex.im hzj
      simp at him
      rwa [hkeq]

/-- For $n \ge 1$, `graphedHypersurfaceTBar n (nonRealGraphingFunCn1 n) univ` is not
pseudospherical at $0$ (by topological covering dimension $2n + 1 \not\le 1$). -/
theorem not_isSomePseudoSphericalAt_graphedHypersurfaceTBar_nonRealGraphingFunCn1 {n : ℕ}
    (hn : 1 ≤ n) :
    ¬ IsSomePseudoSphericalAt n (graphedHypersurfaceTBar n (nonRealGraphingFunCn1 n) univ) 0 := by
  let M := graphedHypersurfaceTBar n (nonRealGraphingFunCn1 n) univ
  rintro ⟨l, _, -, ⟨e⟩⟩
  let Ψ := e.symm
  let ψ := Ψ.toOpenPartialHomeomorph
  have hopen_pre : IsOpen (heisenbergRealParam n l ⁻¹' ψ.source) :=
    ψ.open_source.preimage (continuous_heisenbergRealParam n l)
  have hmem_pre : (0 : Fin (2 * n + 1) → ℝ) ∈ heisenbergRealParam n l ⁻¹' ψ.source := by
    rw [Set.mem_preimage, heisenbergRealParam_zero]; exact Ψ.mem_source
  obtain ⟨R, hR_pos, hball⟩ := Metric.isOpen_iff.mp hopen_pre 0 hmem_pre
  let δ : ℝ := R / 2
  have hδ_pos : 0 < δ := half_pos hR_pos
  let Cube := Icc (0 : Fin (2 * n + 1) → ℝ) 1
  have : CompactSpace Cube := isCompact_iff_compactSpace.mp isCompact_Icc
  have hscale_src : ∀ u : Cube, heisenbergRealParam n l (δ • u.1) ∈ ψ.source := fun u ↦ by
    refine hball (mem_ball.mpr ?_)
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have hu_norm : ‖u.1‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (u.2.1 i)]; exact u.2.2 i
    exact (mul_le_mul_of_nonneg_left hu_norm hδ_pos.le).trans_lt
      (by rw [mul_one]; exact half_lt_self hR_pos)
  let F : Cube → ↥M := fun u ↦
    ⟨ψ (heisenbergRealParam n l (δ • u.1)),
      (Ψ.maps_hypersurface _ (hscale_src u)).mp (heisenbergRealParam_mem n l (δ • u.1))⟩
  have hF_cont : Continuous F :=
    (ψ.continuousOn.comp_continuous
      ((continuous_heisenbergRealParam n l).comp (continuous_subtype_val.const_smul δ))
      hscale_src).subtype_mk _
  have hF_inj : Function.Injective F := fun u₁ u₂ h ↦ by
    have hΨ := ψ.injOn (hscale_src u₁) (hscale_src u₂) (congr_arg Subtype.val h)
    have hg := injective_heisenbergRealParam n l hΨ
    exact Subtype.ext (smul_right_injective _ hδ_pos.ne' hg)
  have hdim_le : coveringDim Cube ≤ coveringDim ↥M :=
    (hF_cont.isClosedEmbedding hF_inj).coveringDim_le
  rw [coveringDim_unitCube_pi (2 * n + 1),
    coveringDim_graphedHypersurfaceTBar_nonRealGraphingFunCn1_univ n] at hdim_le
  have hnat : 2 * n + 1 ≤ 1 := by exact_mod_cast hdim_le
  omega

/-- `graphedHypersurface nonRealGraphingFunC2 univ` is not spherical at $0$. -/
theorem not_isSphericalAt_graphedHypersurface_nonRealGraphingFunC2 :
    ¬ IsSphericalAt (graphedHypersurface nonRealGraphingFunC2 univ) 0 := by
  have h1 := not_isSomePseudoSphericalAt_graphedHypersurfaceTBar_nonRealGraphingFunCn1 (le_refl 1)
  rw [nonRealGraphingFunCn1_one_eq_comp, isSomePseudoSphericalAt_one_iff_isSphericalAt,
    show (univ : Set ((Fin 1 → ℂ) × ℂ)) = equivFinOneCn1 ⁻¹' univ from rfl,
    equivFinOneCn1_image_graphedHypersurfaceTBar, map_zero] at h1
  exact h1

/-- **Sharpness of `IsRealGraphingFunC2At` in $\mathbb{C}^2$**: `nonRealGraphingFunC2` is entire,
Segre--Levi nondegenerate ($\Delta_{(1)} = 2$), and Segre spherical over `Set.univ`, yet fails
`IsRealGraphingFunC2At` at $0$, has 1-dimensional real-line graph, and is not spherical at $0$. -/
theorem sharpness_isRealGraphingFun_c2 :
    (0 : ℂ × ℂ) ∈ graphedHypersurface nonRealGraphingFunC2 univ ∧
      AnalyticAt ℂ nonRealGraphingFunC2 0 ∧
      leviDetC2 nonRealGraphingFunC2 0 = 2 ∧
      IsLeviNondegenerateC2At nonRealGraphingFunC2 0 ∧
      IsSegreSphericalAt nonRealGraphingFunC2 0 ∧
      ¬ IsRealGraphingFunC2At nonRealGraphingFunC2 0 ∧
      graphedHypersurface nonRealGraphingFunC2 univ = {p | p.1 = 0 ∧ p.2.re = p.2.im} ∧
      coveringDim ↥(graphedHypersurface nonRealGraphingFunC2 univ) = 1 ∧
      ¬ IsSphericalAt (graphedHypersurface nonRealGraphingFunC2 univ) 0 :=
  ⟨zero_mem_graphedHypersurface_nonRealGraphingFunC2, analyticAt_nonRealGraphingFunC2 0,
    leviDetC2_nonRealGraphingFunC2 0, isLeviNondegenerateC2At_nonRealGraphingFunC2 0,
    isSegreSphericalAt_nonRealGraphingFunC2 0, not_isRealGraphingFunC2At_nonRealGraphingFunC2,
    graphedHypersurface_nonRealGraphingFunC2_univ,
    coveringDim_graphedHypersurface_nonRealGraphingFunC2_univ,
    not_isSphericalAt_graphedHypersurface_nonRealGraphingFunC2⟩

/-- **Sharpness of `IsRealGraphingFunCn1At` in $\mathbb{C}^{n+1}$ ($n \ge 1$)**:
`nonRealGraphingFunCn1 n` is entire, Segre--Levi nondegenerate ($\Delta_n = i (-2i)^n$), and
Segre--Hachtroudi flat over `Set.univ`, yet fails `IsRealGraphingFunCn1At` at $0$, has
1-dimensional real-line graph, and is not pseudospherical at $0$. -/
theorem sharpness_isRealGraphingFun_cn1 {n : ℕ} (hn : 1 ≤ n) :
    (0 : (Fin n → ℂ) × ℂ) ∈ graphedHypersurfaceTBar n (nonRealGraphingFunCn1 n) univ ∧
      AnalyticAt ℂ (nonRealGraphingFunCn1 n) 0 ∧
      leviDetCn1 n (nonRealGraphingFunCn1 n) 0 = Complex.I * (-2 * Complex.I) ^ n ∧
      IsLeviNondegenerateCn1At n (nonRealGraphingFunCn1 n) 0 ∧
      IsSegreHachtroudiFlatAt n (nonRealGraphingFunCn1 n) 0 ∧
      ¬ IsRealGraphingFunCn1At n (nonRealGraphingFunCn1 n) 0 ∧
      graphedHypersurfaceTBar n (nonRealGraphingFunCn1 n) univ =
        {p | p.1 = 0 ∧ p.2.re = p.2.im} ∧
      coveringDim ↥(graphedHypersurfaceTBar n (nonRealGraphingFunCn1 n) univ) = 1 ∧
      ¬ IsSomePseudoSphericalAt n (graphedHypersurfaceTBar n (nonRealGraphingFunCn1 n) univ) 0 :=
  ⟨zero_mem_graphedHypersurfaceTBar_nonRealGraphingFunCn1 n,
    analyticAt_nonRealGraphingFunCn1 n 0, leviDetCn1_nonRealGraphingFunCn1 n 0,
    isLeviNondegenerateCn1At_nonRealGraphingFunCn1 n 0,
    isSegreHachtroudiFlatAt_nonRealGraphingFunCn1 n 0,
    not_isRealGraphingFunCn1At_nonRealGraphingFunCn1 hn,
    graphedHypersurfaceTBar_nonRealGraphingFunCn1_univ n,
    coveringDim_graphedHypersurfaceTBar_nonRealGraphingFunCn1_univ n,
    not_isSomePseudoSphericalAt_graphedHypersurfaceTBar_nonRealGraphingFunCn1 hn⟩

end IntrinsicRealitySharpness

end

end TauCeti
