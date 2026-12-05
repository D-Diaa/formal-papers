module

public import PaperLib.Geometry.CRHypersurface.DirectionalDerivative
public import PaperLib.Geometry.CRHypersurface.Heisenberg
public import TauCeti.Analysis.Analytic.Complexification.Basic
public import TauCeti.Analysis.Analytic.Inverse

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Complexified Graphing Charts and the Intrinsic Reality Identity

Layer 3 complexification infrastructure for graphed CR hypersurfaces in $\mathbb{C}^2$ and
$(\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$:
1. Scalar graphing equations (`TauCeti.graphedHypersurface`, `TauCeti.conjPtC2`) and the scalar
   intrinsic reality identity (`TauCeti.conjGraphingFunC2`, `TauCeti.IsRealGraphingFunC2At`).
2. Bundled $(z, \underline{t})$ graphing equations (`TauCeti.conjTBar`,
   `TauCeti.graphedHypersurfaceTBar`) and the bundled intrinsic reality identity
   (`TauCeti.conjGraphingFunCn1`, `TauCeti.IsRealGraphingFunCn1At`).
3. Existence of complexified holomorphic graphing charts at every point of a smooth real-analytic
   CR hypersurface (`TauCeti.IsRealAnalyticCRHypersurface.exists_complexifiedGraphingChart`).

## Main declarations

- `TauCeti.graphedHypersurface`, `TauCeti.conjPtC2`, `TauCeti.conjGraphingFunC2`,
  `TauCeti.IsRealGraphingFunC2At`, `TauCeti.isRealGraphingFunC2At_heisenbergSphereGraphingFunC2`.
- `TauCeti.conjTBar`, `TauCeti.graphedHypersurfaceTBar`, `TauCeti.conjGraphingFunCn1`,
  `TauCeti.IsRealGraphingFunCn1At`, `TauCeti.isRealGraphingFunCn1At_heisenbergGraphingFunTBar`.
- `TauCeti.IsRealAnalyticCRHypersurface.exists_complexifiedGraphingChart`.
-/

namespace TauCeti

@[expose] public section

/-! ### Part 1: Scalar Graphing Equations and Reality on `ℂ²` / `ℂ³` -/

section ScalarGraphingC2

open Set Filter
open scoped Topology

/-- Graphed hypersurface $\{p = (z, w) \in U \mid w = \Theta(z, \overline{z}, \overline{w})\}$. -/
def graphedHypersurface {E : Type*} [Star E] (Θ : E × E × ℂ → ℂ) (U : Set (E × ℂ)) :
    Set (E × ℂ) :=
  {p ∈ U | p.2 = Θ (p.1, star p.1, star p.2)}

lemma graphedHypersurface_def {E : Type*} [Star E] (Θ : E × E × ℂ → ℂ) (U : Set (E × ℂ)) :
    graphedHypersurface Θ U = {p ∈ U | p.2 = Θ (p.1, star p.1, star p.2)} := rfl

@[simp]
lemma mem_graphedHypersurface_iff {E : Type*} [Star E] {Θ : E × E × ℂ → ℂ}
    {U : Set (E × ℂ)} {p : E × ℂ} :
    p ∈ graphedHypersurface Θ U ↔ p ∈ U ∧ p.2 = Θ (p.1, star p.1, star p.2) := Iff.rfl

lemma graphedHypersurface_subset {E : Type*} [Star E] (Θ : E × E × ℂ → ℂ) (U : Set (E × ℂ)) :
    graphedHypersurface Θ U ⊆ U := fun _ hp ↦ hp.1

/-- The model Heisenberg sphere `heisenbergSphereC2` is the global graph of
`heisenbergSphereGraphingFunC2`. -/
theorem heisenbergSphereC2_eq_graphedHypersurface :
    heisenbergSphereC2 = graphedHypersurface heisenbergSphereGraphingFunC2 univ := by
  ext p
  rw [mem_heisenbergSphereC2_iff_heisenbergSphereGraphingFunC2, mem_graphedHypersurface_iff]
  simp

/-- The model Heisenberg $(k, n-k)$-pseudosphere is the global graph of
`heisenbergGraphingFun n k`. -/
theorem heisenbergPseudosphere_eq_graphedHypersurface (n k : ℕ) :
    heisenbergPseudosphere n k = graphedHypersurface (heisenbergGraphingFun n k) univ := by
  ext p
  rw [mem_heisenbergPseudosphere_iff_heisenbergGraphingFun, mem_graphedHypersurface_iff]
  simp

/-- Scalar conjugation embedding $(z, w) \mapsto (z, \overline{z}, \overline{w})$ from
$\mathbb{C}^2$ into $\mathbb{C}^3$. -/
def conjPtC2 (p : ℂ × ℂ) : ℂ × ℂ × ℂ := (p.1, star p.1, star p.2)

lemma conjPtC2_def (p : ℂ × ℂ) : conjPtC2 p = (p.1, star p.1, star p.2) := rfl

@[simp] lemma conjPtC2_fst (p : ℂ × ℂ) : (conjPtC2 p).1 = p.1 := rfl

@[simp] lemma conjPtC2_snd_fst (p : ℂ × ℂ) : (conjPtC2 p).2.1 = star p.1 := rfl

@[simp] lemma conjPtC2_snd_snd (p : ℂ × ℂ) : (conjPtC2 p).2.2 = star p.2 := rfl

@[simp] lemma conjPtC2_zero : conjPtC2 0 = 0 := by simp [conjPtC2]

@[simp]
lemma conjPtC2_add (p q : ℂ × ℂ) : conjPtC2 (p + q) = conjPtC2 p + conjPtC2 q := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp

@[simp]
lemma conjPtC2_sub (p q : ℂ × ℂ) : conjPtC2 (p - q) = conjPtC2 p - conjPtC2 q := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp

@[simp]
lemma norm_conjPtC2 (p : ℂ × ℂ) : ‖conjPtC2 p‖ = ‖p‖ := by
  rw [conjPtC2_def, Prod.norm_def, Prod.norm_def, Prod.norm_def, norm_star, norm_star,
    ← max_assoc, max_self]

@[fun_prop]
lemma analyticAt_real_conjPtC2 (p : ℂ × ℂ) : AnalyticAt ℝ conjPtC2 p := by
  have h2 : AnalyticAt ℝ (fun q : ℂ × ℂ ↦ star q.1) p :=
    (Complex.conjCLE.toContinuousLinearMap.analyticAt p.1).comp_of_eq analyticAt_fst rfl
  have h3 : AnalyticAt ℝ (fun q : ℂ × ℂ ↦ star q.2) p :=
    (Complex.conjCLE.toContinuousLinearMap.analyticAt p.2).comp_of_eq analyticAt_snd rfl
  exact analyticAt_fst.prod (h2.prod h3)

@[fun_prop]
lemma continuous_conjPtC2 : Continuous conjPtC2 :=
  continuous_iff_continuousAt.mpr fun p ↦ (analyticAt_real_conjPtC2 p).continuousAt

/-- Recentering equivalence for a graphing equation on $E \times \mathbb{C}$. -/
theorem graphed_eq_recenterGraphingFun_iff {E : Type*} [AddCommGroup E] [StarAddMonoid E]
    (Θ : E × E × ℂ → ℂ) {p : E × ℂ} (hp : p.2 = Θ (p.1, star p.1, star p.2)) (q : E × ℂ) :
    q.2 = Θ (q.1, star q.1, star q.2) ↔
      (q - p).2 = recenterGraphingFun Θ (p.1, star p.1, star p.2)
          ((q - p).1, star (q - p).1, star (q - p).2) := by
  have harg : ((q - p).1, star (q - p).1, star (q - p).2) + (p.1, star p.1, star p.2) =
      (q.1, star q.1, star q.2) := by
    refine Prod.ext (sub_add_cancel q.1 p.1) (Prod.ext ?_ ?_)
    · change star (q.1 - p.1) + star p.1 = star q.1; rw [star_sub, sub_add_cancel]
    · change star (q.2 - p.2) + star p.2 = star q.2; rw [star_sub, sub_add_cancel]
  rw [recenterGraphingFun_def, harg, ← hp, Prod.snd_sub, sub_left_inj]

/-- Conjugated scalar graphing function
$\overline{\Theta}(x_1, x_2, x_3) = \overline{\Theta(\overline{x}_1, \overline{x}_2,
\overline{x}_3)}$ on $\mathbb{C}^3$. -/
def conjGraphingFunC2 (Θ : ℂ × ℂ × ℂ → ℂ) (x : ℂ × ℂ × ℂ) : ℂ :=
  star (Θ (star x.1, star x.2.1, star x.2.2))

lemma conjGraphingFunC2_def (Θ : ℂ × ℂ × ℂ → ℂ) (x : ℂ × ℂ × ℂ) :
    conjGraphingFunC2 Θ x = star (Θ (star x.1, star x.2.1, star x.2.2)) := rfl

/-- Scalar intrinsic reality condition at $p \in \mathbb{C}^3$:
$\overline{\Theta}(\underline{z}, z, \Theta(z, \underline{z}, \underline{w})) = \underline{w}$ on a
neighborhood of $p$. -/
def IsRealGraphingFunC2At (Θ : ℂ × ℂ × ℂ → ℂ) (p : ℂ × ℂ × ℂ) : Prop :=
  (fun x : ℂ × ℂ × ℂ ↦ conjGraphingFunC2 Θ (x.2.1, x.1, Θ x)) =ᶠ[𝓝 p] fun x ↦ x.2.2

lemma isRealGraphingFunC2At_iff {Θ : ℂ × ℂ × ℂ → ℂ} {p : ℂ × ℂ × ℂ} :
    IsRealGraphingFunC2At Θ p ↔
      (fun x : ℂ × ℂ × ℂ ↦ conjGraphingFunC2 Θ (x.2.1, x.1, Θ x)) =ᶠ[𝓝 p] fun x ↦ x.2.2 :=
  Iff.rfl

/-- Any rigid Hermitian graphing function $\Theta(z, \underline{z}, \underline{w}) = \underline{w} +
2i P(z, \underline{z})$ satisfies `IsRealGraphingFunC2At` everywhere. -/
theorem isRealGraphingFunC2At_of_hermitian {P : ℂ → ℂ → ℂ}
    (hP : ∀ z uz, star (P (star uz) (star z)) = P z uz) (p : ℂ × ℂ × ℂ) :
    IsRealGraphingFunC2At (fun x ↦ x.2.2 + 2 * Complex.I * P x.1 x.2.1) p := by
  refine Filter.Eventually.of_forall fun x ↦ ?_
  dsimp only
  rw [conjGraphingFunC2_def]
  dsimp only
  rw [star_add, star_star, star_mul', star_mul', hP]
  simp only [Complex.star_def, map_ofNat, Complex.conj_I]
  ring

/-- The model Heisenberg sphere graphing function satisfies `IsRealGraphingFunC2At` everywhere. -/
theorem isRealGraphingFunC2At_heisenbergSphereGraphingFunC2 (p : ℂ × ℂ × ℂ) :
    IsRealGraphingFunC2At heisenbergSphereGraphingFunC2 p := by
  have heq : heisenbergSphereGraphingFunC2 =
      fun x : ℂ × ℂ × ℂ ↦ x.2.2 + 2 * Complex.I * (x.1 * x.2.1) := by
    ext x
    rw [heisenbergSphereGraphingFunC2_def, mul_assoc]
  rw [heq]
  exact isRealGraphingFunC2At_of_hermitian (fun z uz ↦ by simp [mul_comm]) p

/-- Recentering at $p \in \mathbb{C}^2$ on the graph $p.2 = \Theta(\mathrm{conjPtC2}(p))$ preserves
`IsRealGraphingFunC2At`. -/
theorem isRealGraphingFunC2At_recenterGraphingFun {Θ : ℂ × ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hp : p.2 = Θ (conjPtC2 p)) (hreal : IsRealGraphingFunC2At Θ (conjPtC2 p)) :
    IsRealGraphingFunC2At (recenterGraphingFun Θ (conjPtC2 p)) 0 := by
  rw [isRealGraphingFunC2At_iff] at hreal ⊢
  have hcont : ContinuousAt (fun x : ℂ × ℂ × ℂ ↦ x + conjPtC2 p) 0 :=
    continuousAt_id.add continuousAt_const
  have hshift : Tendsto (fun x : ℂ × ℂ × ℂ ↦ x + conjPtC2 p) (𝓝 0) (𝓝 (conjPtC2 p)) := by
    simpa only [zero_add] using hcont.tendsto
  filter_upwards [hreal.comp_tendsto hshift] with x hx
  have harg :
      (star x.2.1, star x.1, star (recenterGraphingFun Θ (conjPtC2 p) x)) + conjPtC2 p =
        (star (x + conjPtC2 p).2.1, star (x + conjPtC2 p).1, star (Θ (x + conjPtC2 p))) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [add_comm]
    · simp
    · simp [recenterGraphingFun_def, ← hp]
  rw [conjGraphingFunC2_def, recenterGraphingFun_def, harg, star_sub, ← hp]
  have hx' : star (Θ (star (x + conjPtC2 p).2.1, star (x + conjPtC2 p).1,
      star (Θ (x + conjPtC2 p)))) = (x + conjPtC2 p).2.2 := hx
  rw [hx']
  simp

end ScalarGraphingC2

/-! ### Part 2: Bundled `(z, t̲)` Graphing Equations and Reality on `ℂ^{n+1}` -/

section BundledGraphingCn1

open Set Filter ContinuousLinearMap
open scoped Topology

section ConjTBar

variable (n : ℕ)

/-- Bundled conjugation embedding $\kappa_n(z, w) = (z, (\overline{z}_0, \dots, \overline{z}_{n-1},
\overline{w}))$ via `Fin.snoc`. -/
def conjTBar (p : (Fin n → ℂ) × ℂ) : (Fin n → ℂ) × (Fin (n + 1) → ℂ) :=
  (p.1, Fin.snoc (star p.1) (star p.2))

lemma conjTBar_def (p : (Fin n → ℂ) × ℂ) :
    conjTBar n p = (p.1, Fin.snoc (star p.1) (star p.2)) := rfl

@[simp] lemma conjTBar_fst (p : (Fin n → ℂ) × ℂ) : (conjTBar n p).1 = p.1 := rfl

@[simp]
lemma conjTBar_snd_castSucc (p : (Fin n → ℂ) × ℂ) (j : Fin n) :
    (conjTBar n p).2 (Fin.castSucc j) = star (p.1 j) := by simp [conjTBar]

@[simp]
lemma conjTBar_snd_last (p : (Fin n → ℂ) × ℂ) :
    (conjTBar n p).2 (Fin.last n) = star p.2 := by simp [conjTBar]

@[simp]
lemma conjTBar_zero : conjTBar n 0 = 0 := by
  ext μ
  · rfl
  · exact Fin.lastCases (by simp) (fun j ↦ by simp) μ

lemma conjTBar_add (p q : (Fin n → ℂ) × ℂ) : conjTBar n (p + q) = conjTBar n p + conjTBar n q := by
  ext μ
  · rfl
  · exact Fin.lastCases (by simp) (fun j ↦ by simp) μ

lemma conjTBar_sub (q p : (Fin n → ℂ) × ℂ) : conjTBar n (q - p) = conjTBar n q - conjTBar n p := by
  ext μ
  · rfl
  · exact Fin.lastCases (by simp) (fun j ↦ by simp) μ

@[simp]
lemma norm_conjTBar (p : (Fin n → ℂ) × ℂ) : ‖conjTBar n p‖ = ‖p‖ := by
  apply le_antisymm
  · refine max_le (le_max_left _ _) ((pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr fun μ ↦ ?_)
    refine Fin.lastCases ?_ (fun j ↦ ?_) μ
    · change ‖(conjTBar n p).2 (Fin.last n)‖ ≤ ‖p‖
      rw [conjTBar_snd_last, norm_star]
      exact le_max_right _ _
    · change ‖(conjTBar n p).2 (Fin.castSucc j)‖ ≤ ‖p‖
      rw [conjTBar_snd_castSucc, norm_star]
      exact (norm_le_pi_norm p.1 j).trans (le_max_left _ _)
  · refine max_le (le_max_left _ _) ?_
    have h := norm_le_pi_norm (conjTBar n p).2 (Fin.last n)
    rw [conjTBar_snd_last, norm_star] at h
    exact h.trans (le_max_right _ _)

private lemma conjTBar_smul_real (c : ℝ) (p : (Fin n → ℂ) × ℂ) :
    conjTBar n (c • p) = c • conjTBar n p := by
  ext μ
  · rfl
  · refine Fin.lastCases ?_ (fun j ↦ ?_) μ
    · simp only [conjTBar_snd_last, Prod.smul_snd, Pi.smul_apply, Complex.real_smul,
        star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
    · simp only [conjTBar_snd_castSucc, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal]

private noncomputable def conjTBarCLM :
    ((Fin n → ℂ) × ℂ) →L[ℝ] ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) :=
  LinearMap.mkContinuous
    { toFun := conjTBar n, map_add' := conjTBar_add n, map_smul' := conjTBar_smul_real n }
    1 fun p ↦ by rw [one_mul]; exact (norm_conjTBar n p).le

@[fun_prop]
lemma continuous_conjTBar : Continuous (conjTBar n) := (conjTBarCLM n).continuous

@[fun_prop]
lemma analyticAt_real_conjTBar (p : (Fin n → ℂ) × ℂ) :
    AnalyticAt ℝ (conjTBar n) p := (conjTBarCLM n).analyticAt p

end ConjTBar

section GraphedAndRealityCn1

variable (n : ℕ) (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)

/-- Bundled graphed hypersurface
$\Gamma_{n, \Theta}(U) = \{p \in U \mid p.2 = \Theta(\kappa_n(p))\}$ in
$(\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$. -/
def graphedHypersurfaceTBar (U : Set ((Fin n → ℂ) × ℂ)) : Set ((Fin n → ℂ) × ℂ) :=
  {p ∈ U | p.2 = Θ (conjTBar n p)}

lemma graphedHypersurfaceTBar_def (U : Set ((Fin n → ℂ) × ℂ)) :
    graphedHypersurfaceTBar n Θ U = {p ∈ U | p.2 = Θ (conjTBar n p)} := rfl

lemma graphedHypersurfaceTBar_subset (U : Set ((Fin n → ℂ) × ℂ)) :
    graphedHypersurfaceTBar n Θ U ⊆ U := fun _ hp ↦ hp.1

/-- Recentering equivalence in bundled $(z, \overline{t})$ coordinates. -/
theorem graphedTBar_eq_recenterGraphingFun_iff {p : (Fin n → ℂ) × ℂ}
    (hp : p.2 = Θ (conjTBar n p)) (q : (Fin n → ℂ) × ℂ) :
    q.2 = Θ (conjTBar n q) ↔
      (q - p).2 = recenterGraphingFun Θ (conjTBar n p) (conjTBar n (q - p)) := by
  rw [recenterGraphingFun_def, conjTBar_sub, sub_add_cancel, ← hp, Prod.snd_sub, sub_left_inj]

/-- Conjugate complexified graphing function
$\overline{\Theta}(a, b) := \overline{\Theta(\overline{a}, \overline{b})}$. -/
def conjGraphingFunCn1 (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) : ℂ :=
  star (Θ (fun j ↦ star (x.1 j), fun μ ↦ star (x.2 μ)))

lemma conjGraphingFunCn1_def (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    conjGraphingFunCn1 n Θ x = star (Θ (fun j ↦ star (x.1 j), fun μ ↦ star (x.2 μ))) := rfl

/-- Intrinsic reality condition for $\Theta$ at $p \in (\mathrm{Fin}\, n \to \mathbb{C}) \times
(\mathrm{Fin}\, (n + 1) \to \mathbb{C})$:
$\overline{\Theta}(\underline{z}, (z, \Theta(z, \underline{t}))) = \underline{w}$ near $p$. -/
def IsRealGraphingFunCn1At (p : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) : Prop :=
  (fun x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦
    conjGraphingFunCn1 n Θ (fun j ↦ x.2 (Fin.castSucc j), Fin.snoc x.1 (Θ x))) =ᶠ[𝓝 p]
    fun x ↦ x.2 (Fin.last n)

end GraphedAndRealityCn1

@[simp]
lemma mem_graphedHypersurfaceTBar_iff {n : ℕ} {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    {U : Set ((Fin n → ℂ) × ℂ)} {p : (Fin n → ℂ) × ℂ} :
    p ∈ graphedHypersurfaceTBar n Θ U ↔ p ∈ U ∧ p.2 = Θ (conjTBar n p) := Iff.rfl

/-- The model Heisenberg $(k, n-k)$-pseudosphere is the global graph of
`heisenbergGraphingFunTBar n k`. -/
theorem heisenbergPseudosphere_eq_graphedHypersurfaceTBar (n k : ℕ) :
    heisenbergPseudosphere n k =
      graphedHypersurfaceTBar n (heisenbergGraphingFunTBar n k) univ := by
  ext p
  rw [mem_heisenbergPseudosphere_iff, mem_graphedHypersurfaceTBar_iff,
    heisenbergGraphingFunTBar_def]
  simp

@[simp]
lemma isRealGraphingFunCn1At_iff {n : ℕ} {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    {p : (Fin n → ℂ) × (Fin (n + 1) → ℂ)} :
    IsRealGraphingFunCn1At n Θ p ↔
      (fun x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦
        conjGraphingFunCn1 n Θ (fun j ↦ x.2 (Fin.castSucc j), Fin.snoc x.1 (Θ x))) =ᶠ[𝓝 p]
        fun x ↦ x.2 (Fin.last n) := Iff.rfl

/-- Any Hermitian graphing function $\Theta(z, \underline{t}) = \underline{w} + 2i P(z,
\underline{z})$ satisfies `IsRealGraphingFunCn1At` everywhere. -/
theorem isRealGraphingFunCn1At_of_hermitian {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ} {P : (Fin n → ℂ) → (Fin n → ℂ) → ℂ}
    (hΘ : ∀ x, Θ x = x.2 (Fin.last n) + 2 * Complex.I * P x.1 (fun j ↦ x.2 (Fin.castSucc j)))
    (hP : ∀ z uz, star (P (fun j ↦ star (uz j)) (fun j ↦ star (z j))) = P z uz)
    (p : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    IsRealGraphingFunCn1At n Θ p := by
  refine Eventually.of_forall fun x ↦ ?_
  dsimp only
  rw [conjGraphingFunCn1_def, hΘ]
  have hcast : (fun j : Fin n ↦ star (Fin.snoc (α := fun _ ↦ ℂ) x.1 (Θ x) (Fin.castSucc j))) =
      fun j ↦ star (x.1 j) := funext fun j ↦ by simp
  dsimp only
  rw [hcast, Fin.snoc_last, star_add, star_star, star_mul', star_mul', hP, hΘ x]
  simp only [Complex.star_def, map_ofNat, Complex.conj_I]
  ring

/-- `heisenbergGraphingFunTBar n k` satisfies `IsRealGraphingFunCn1At` at every point. -/
theorem isRealGraphingFunCn1At_heisenbergGraphingFunTBar (n k : ℕ)
    (p : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    IsRealGraphingFunCn1At n (heisenbergGraphingFunTBar n k) p := by
  refine isRealGraphingFunCn1At_of_hermitian (P := fun z uz ↦
    ∑ j : Fin n, heisenbergSign k j * z j * uz j) (heisenbergGraphingFunTBar_def n k) ?_ p
  intro z uz
  rw [star_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [star_mul', star_mul', star_star, star_star, star_heisenbergSign]; ring

/-- Recentering at $p$ on the graph $p.2 = \Theta(\mathrm{conjTBar}\, n\, p)$ preserves
`IsRealGraphingFunCn1At`. -/
theorem isRealGraphingFunCn1At_recenterGraphingFun {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ} {p : (Fin n → ℂ) × ℂ}
    {x₀ : (Fin n → ℂ) × (Fin (n + 1) → ℂ)}
    (hp : p.2 = Θ (conjTBar n p))
    (hΘ : IsRealGraphingFunCn1At n Θ (x₀ + conjTBar n p)) :
    IsRealGraphingFunCn1At n (recenterGraphingFun Θ (conjTBar n p)) x₀ := by
  rw [isRealGraphingFunCn1At_iff] at hΘ ⊢
  have hshift : ContinuousAt (fun x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ x + conjTBar n p) x₀ :=
    continuousAt_id.add continuousAt_const
  filter_upwards [hshift hΘ] with x hx
  have harg : ((fun j ↦ star (x.2 (Fin.castSucc j)),
        fun μ ↦ star (Fin.snoc (α := fun _ ↦ ℂ) x.1 (recenterGraphingFun Θ (conjTBar n p) x) μ)) +
        conjTBar n p : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) =
      (fun j ↦ star ((x + conjTBar n p).2 (Fin.castSucc j)),
        fun μ ↦ star (Fin.snoc (α := fun _ ↦ ℂ) (x + conjTBar n p).1
          (Θ (x + conjTBar n p)) μ)) := by
    ext μ
    · simp only [Prod.fst_add, Pi.add_apply, conjTBar_fst, Prod.snd_add, conjTBar_snd_castSucc,
        star_add, star_star]
    · refine Fin.lastCases ?_ (fun j ↦ ?_) μ
      · simp only [Prod.snd_add, Pi.add_apply, Fin.snoc_last, conjTBar_snd_last,
          recenterGraphingFun_def, ← hp, star_sub, sub_add_cancel]
      · simp only [Prod.snd_add, Pi.add_apply, Fin.snoc_castSucc, conjTBar_snd_castSucc,
          Prod.fst_add, conjTBar_fst, star_add]
  rw [conjGraphingFunCn1_def, recenterGraphingFun_def, harg, star_sub]
  change conjGraphingFunCn1 n Θ (fun j ↦ (x + conjTBar n p).2 (Fin.castSucc j),
      Fin.snoc (x + conjTBar n p).1 (Θ (x + conjTBar n p))) - star (Θ (conjTBar n p)) =
    x.2 (Fin.last n)
  rw [hx, Prod.snd_add, Pi.add_apply, conjTBar_snd_last, ← hp, add_sub_cancel_right]

/-- Specialization of `isRealGraphingFunCn1At_recenterGraphingFun` at $x_0 = 0$. -/
theorem isRealGraphingFunCn1At_recenterGraphingFun_zero {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ} {p : (Fin n → ℂ) × ℂ}
    (hp : p.2 = Θ (conjTBar n p))
    (hΘ : IsRealGraphingFunCn1At n Θ (conjTBar n p)) :
    IsRealGraphingFunCn1At n (recenterGraphingFun Θ (conjTBar n p)) 0 :=
  isRealGraphingFunCn1At_recenterGraphingFun hp (by rwa [zero_add])

end BundledGraphingCn1

/-! ### Part 3: Existence of Complexified Holomorphic Graphing Charts -/

section ExistsComplexifiedGraphingChart

open Set Filter Metric ContinuousLinearMap
open scoped Topology

private noncomputable def shearEquivOfSndNeZero {n : ℕ}
    {Ψ : ((Fin n → ℂ) × ℂ) →L[ℂ] ℂ} (hΨ : Ψ (0, 1) ≠ 0) :
    ((Fin n → ℂ) × ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ (p.1, Ψ p)
      map_add' := fun p q ↦ Prod.ext rfl (map_add Ψ p q)
      map_smul' := fun c p ↦ Prod.ext rfl (map_smul Ψ c p)
      invFun := fun q ↦ (q.1, (q.2 - Ψ (q.1, 0)) / Ψ (0, 1))
      left_inv := fun p ↦ by
        refine Prod.ext rfl ?_
        dsimp only
        have hdecomp : p = (p.1, 0) + p.2 • ((0 : Fin n → ℂ), (1 : ℂ)) := by
          ext <;> simp
        have hval : Ψ p = Ψ (p.1, 0) + p.2 * Ψ (0, 1) := by
          conv_lhs => rw [hdecomp]
          rw [map_add, map_smul, smul_eq_mul]
        rw [hval, add_sub_cancel_left, mul_div_cancel_right₀ _ hΨ]
      right_inv := fun q ↦ by
        refine Prod.ext rfl ?_
        dsimp only
        set t : ℂ := (q.2 - Ψ (q.1, 0)) / Ψ (0, 1)
        have hdecomp : (q.1, t) = (q.1, 0) + t • ((0 : Fin n → ℂ), (1 : ℂ)) := by
          ext <;> simp
        rw [hdecomp, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hΨ, add_sub_cancel] }

private noncomputable def swapCoordEquivCn1 {n : ℕ} (j₀ : Fin n) :
    ((Fin n → ℂ) × ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ (Function.update p.1 j₀ p.2, p.1 j₀)
      map_add' := fun p q ↦ by
        refine Prod.ext (funext fun j ↦ ?_) rfl
        by_cases hj : j = j₀
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      map_smul' := fun c p ↦ by
        refine Prod.ext (funext fun j ↦ ?_) rfl
        by_cases hj : j = j₀
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      invFun := fun p ↦ (Function.update p.1 j₀ p.2, p.1 j₀)
      left_inv := fun p ↦ by
        refine Prod.ext (funext fun j ↦ ?_) (by simp)
        by_cases hj : j = j₀
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      right_inv := fun p ↦ by
        refine Prod.ext (funext fun j ↦ ?_) (by simp)
        by_cases hj : j = j₀
        · subst hj; simp
        · simp [Function.update_of_ne hj] }

private lemma exists_cle_im_snd_eq {n : ℕ} {l₀ : ((Fin n → ℂ) × ℂ) →L[ℝ] ℝ} (hl₀ : l₀ ≠ 0) :
    ∃ A : ((Fin n → ℂ) × ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ), ∀ v, (A v).2.im = l₀ v := by
  let Ψ : ((Fin n → ℂ) × ℂ) →L[ℂ] ℂ := Complex.I • StrongDual.extendRCLike (𝕜 := ℂ) l₀
  have hΨ_im : ∀ v, (Ψ v).im = l₀ v := fun v ↦ by
    change (Complex.I * ((l₀ v : ℂ) - Complex.I * (l₀ (Complex.I • v) : ℂ))).im = l₀ v
    simp
  by_cases h01 : Ψ (0, 1) ≠ 0
  · exact ⟨shearEquivOfSndNeZero h01, fun v ↦ hΨ_im v⟩
  · push Not at h01
    have hex_j : ∃ j₀ : Fin n, Ψ (Pi.single j₀ 1, 0) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hl₀
      apply ContinuousLinearMap.ext
      intro v
      rw [← hΨ_im v, zero_apply]
      have hv1 : v.1 = ∑ j : Fin n, v.1 j • Pi.single (M := fun _ ↦ ℂ) j 1 :=
        funext fun k ↦ by simp [Finset.sum_apply, Pi.single_apply]
      have hv : v = (∑ j : Fin n, v.1 j • (Pi.single j (1 : ℂ), (0 : ℂ))) +
          v.2 • ((0 : Fin n → ℂ), (1 : ℂ)) := by
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_add, Prod.fst_sum]
          simpa using hv1
        · rw [Prod.snd_add, Prod.snd_sum]
          simp
      have hΨv : Ψ v = 0 := by
        rw [hv, map_add, map_sum, map_smul, h01, smul_zero, add_zero]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, hall j, smul_zero]
      simp [hΨv]
    rcases hex_j with ⟨j₀, hj₀⟩
    let S := swapCoordEquivCn1 j₀
    let Ψ' : ((Fin n → ℂ) × ℂ) →L[ℂ] ℂ := Ψ.comp S.toContinuousLinearMap
    have hΨ'01 : Ψ' (0, 1) ≠ 0 := by
      have hS01 : S (0, 1) = (Pi.single j₀ 1, 0) := by
        refine Prod.ext (funext fun j ↦ ?_) rfl
        by_cases hj : j = j₀
        · subst hj; simp [S, swapCoordEquivCn1]
        · simp [S, swapCoordEquivCn1, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
      simpa [Ψ', hS01] using hj₀
    refine ⟨S.trans (shearEquivOfSndNeZero hΨ'01), fun v ↦ ?_⟩
    have hSS : S (S v) = v := S.symm_apply_apply v
    change (Ψ' (S v)).im = l₀ v
    change (Ψ (S (S v))).im = l₀ v
    rw [hSS, hΨ_im]

private noncomputable def realSplitEquivCn (n : ℕ) :
    (Fin n ⊕ Fin n → ℝ) ≃L[ℝ] (Fin n → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x j ↦ (x (Sum.inl j) : ℂ) + (x (Sum.inr j) : ℂ) * Complex.I
      map_add' := fun x y ↦ funext fun j ↦ by simp; ring
      map_smul' := fun c x ↦ funext fun j ↦ by simp [Complex.real_smul]; ring
      invFun := fun z ↦ Sum.elim (fun j ↦ (z j).re) (fun j ↦ (z j).im)
      left_inv := fun x ↦ funext fun i ↦ by cases i <;> simp
      right_inv := fun z ↦ funext fun j ↦ by simp [Complex.re_add_im] }

private noncomputable def complexGraphArgFun (n : ℕ)
    (p : ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) × ℂ) : (Fin n ⊕ Fin n → ℂ) × ℂ :=
  (Sum.elim (fun j ↦ (p.1.1 j + p.1.2 (Fin.castSucc j)) / 2)
      (fun j ↦ (p.1.1 j - p.1.2 (Fin.castSucc j)) / (2 * Complex.I)),
    (p.2 + p.1.2 (Fin.last n)) / 2)

private lemma complexGraphArgFun_add (n : ℕ)
    (p q : ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) × ℂ) :
    complexGraphArgFun n (p + q) = complexGraphArgFun n p + complexGraphArgFun n q := by
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · cases i with
    | inl j =>
      change ((p.1.1 j + q.1.1 j) + (p.1.2 (Fin.castSucc j) + q.1.2 (Fin.castSucc j))) / 2 =
        (p.1.1 j + p.1.2 (Fin.castSucc j)) / 2 + (q.1.1 j + q.1.2 (Fin.castSucc j)) / 2
      ring
    | inr j =>
      change ((p.1.1 j + q.1.1 j) - (p.1.2 (Fin.castSucc j) + q.1.2 (Fin.castSucc j))) /
          (2 * Complex.I) =
        (p.1.1 j - p.1.2 (Fin.castSucc j)) / (2 * Complex.I) +
          (q.1.1 j - q.1.2 (Fin.castSucc j)) / (2 * Complex.I)
      ring
  · change ((p.2 + q.2) + (p.1.2 (Fin.last n) + q.1.2 (Fin.last n))) / 2 =
      (p.2 + p.1.2 (Fin.last n)) / 2 + (q.2 + q.1.2 (Fin.last n)) / 2
    ring

private lemma complexGraphArgFun_smul (n : ℕ) (c : ℂ)
    (p : ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) × ℂ) :
    complexGraphArgFun n (c • p) = c • complexGraphArgFun n p := by
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · cases i with
    | inl j =>
      change (c * p.1.1 j + c * p.1.2 (Fin.castSucc j)) / 2 =
        c * ((p.1.1 j + p.1.2 (Fin.castSucc j)) / 2)
      ring
    | inr j =>
      change (c * p.1.1 j - c * p.1.2 (Fin.castSucc j)) / (2 * Complex.I) =
        c * ((p.1.1 j - p.1.2 (Fin.castSucc j)) / (2 * Complex.I))
      ring
  · change (c * p.2 + c * p.1.2 (Fin.last n)) / 2 = c * ((p.2 + p.1.2 (Fin.last n)) / 2)
    ring

private noncomputable def complexGraphArgCLM (n : ℕ) :
    (((Fin n → ℂ) × (Fin (n + 1) → ℂ)) × ℂ) →L[ℂ] ((Fin n ⊕ Fin n → ℂ) × ℂ) :=
  LinearMap.mkContinuous
    { toFun := complexGraphArgFun n
      map_add' := complexGraphArgFun_add n
      map_smul' := complexGraphArgFun_smul n }
    1 fun p ↦ by
      rw [one_mul]
      have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      have h1 : ∀ j : Fin n, ‖p.1.1 j‖ ≤ ‖p‖ := fun j ↦
        (norm_le_pi_norm p.1.1 j).trans ((le_max_left _ _).trans (le_max_left _ _))
      have h2 : ∀ μ : Fin (n + 1), ‖p.1.2 μ‖ ≤ ‖p‖ := fun μ ↦
        (norm_le_pi_norm p.1.2 μ).trans ((le_max_right _ _).trans (le_max_left _ _))
      have h3 : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
      refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr fun i ↦ ?_) ?_
      · cases i with
        | inl j =>
          change ‖(p.1.1 j + p.1.2 (Fin.castSucc j)) / 2‖ ≤ ‖p‖
          rw [norm_div, hnorm2]
          linarith [norm_add_le (p.1.1 j) (p.1.2 (Fin.castSucc j)), h1 j, h2 (Fin.castSucc j)]
        | inr j =>
          change ‖(p.1.1 j - p.1.2 (Fin.castSucc j)) / (2 * Complex.I)‖ ≤ ‖p‖
          rw [norm_div, norm_mul, hnorm2, Complex.norm_I, mul_one]
          linarith [norm_sub_le (p.1.1 j) (p.1.2 (Fin.castSucc j)), h1 j, h2 (Fin.castSucc j)]
      · change ‖(p.2 + p.1.2 (Fin.last n)) / 2‖ ≤ ‖p‖
        rw [norm_div, hnorm2]
        linarith [norm_add_le p.2 (p.1.2 (Fin.last n)), h3, h2 (Fin.last n)]

@[simp]
private lemma complexGraphArgCLM_apply (n : ℕ) (p : ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) × ℂ) :
    complexGraphArgCLM n p = complexGraphArgFun n p := rfl

private def swapConjGraphArg (n : ℕ)
    (p : ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) × ℂ) :
    ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) × ℂ :=
  ((fun j ↦ star (p.1.2 (Fin.castSucc j)), Fin.snoc (fun j ↦ star (p.1.1 j)) (star p.2)),
    star (p.1.2 (Fin.last n)))

private lemma continuous_swapConjGraphArg (n : ℕ) : Continuous (swapConjGraphArg n) := by
  refine Continuous.prodMk (Continuous.prodMk ?_ ?_) ?_
  · exact continuous_pi fun j ↦ continuous_star.comp
      ((continuous_apply (Fin.castSucc j)).comp (continuous_snd.comp continuous_fst))
  · refine continuous_pi fun μ ↦ Fin.lastCases ?_ (fun j ↦ ?_) μ
    · have hfn : (fun p : ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) × ℂ ↦
          Fin.snoc (α := fun _ ↦ ℂ) (fun k ↦ star (p.1.1 k)) (star p.2) (Fin.last n)) =
          fun p ↦ star p.2 := funext fun p ↦ Fin.snoc_last _ _
      rw [hfn]
      exact continuous_star.comp continuous_snd
    · have hfn : (fun p : ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) × ℂ ↦
          Fin.snoc (α := fun _ ↦ ℂ) (fun k ↦ star (p.1.1 k)) (star p.2) (Fin.castSucc j)) =
          fun p ↦ star (p.1.1 j) := funext fun p ↦ Fin.snoc_castSucc _ _ j
      rw [hfn]
      exact continuous_star.comp ((continuous_apply j).comp (continuous_fst.comp continuous_fst))
  · exact continuous_star.comp
      ((continuous_apply (Fin.last n)).comp (continuous_snd.comp continuous_fst))

private lemma complexGraphArgCLM_swapConj (n : ℕ)
    (p : ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) × ℂ) :
    complexGraphArgCLM n (swapConjGraphArg n p) = star (complexGraphArgCLM n p) := by
  have hI : star (2 * Complex.I : ℂ) = -(2 * Complex.I) := by simp
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · cases i with
    | inl j =>
      change (star (p.1.2 (Fin.castSucc j)) +
          Fin.snoc (α := fun _ ↦ ℂ) (fun k ↦ star (p.1.1 k)) (star p.2) (Fin.castSucc j)) / 2 =
        star ((p.1.1 j + p.1.2 (Fin.castSucc j)) / 2)
      rw [Fin.snoc_castSucc, star_div₀, star_add, star_ofNat]
      ring
    | inr j =>
      change (star (p.1.2 (Fin.castSucc j)) -
          Fin.snoc (α := fun _ ↦ ℂ) (fun k ↦ star (p.1.1 k)) (star p.2) (Fin.castSucc j)) /
          (2 * Complex.I) =
        star ((p.1.1 j - p.1.2 (Fin.castSucc j)) / (2 * Complex.I))
      rw [Fin.snoc_castSucc, star_div₀, star_sub, hI, div_neg]
      ring
  · change (star (p.1.2 (Fin.last n)) +
        Fin.snoc (α := fun _ ↦ ℂ) (fun k ↦ star (p.1.1 k)) (star p.2) (Fin.last n)) / 2 =
      star ((p.2 + p.1.2 (Fin.last n)) / 2)
    rw [Fin.snoc_last, star_div₀, star_add, star_ofNat]
    ring

private lemma complexGraphArgCLM_conjTBar (n : ℕ) (q : (Fin n → ℂ) × ℂ) :
    complexGraphArgCLM n (conjTBar n q, q.2) =
      ((fun i ↦ ((realSplitEquivCn n).symm q.1 i : ℂ)), (q.2.re : ℂ)) := by
  have hsymm : (realSplitEquivCn n).symm q.1 =
      Sum.elim (fun j ↦ (q.1 j).re) (fun j ↦ (q.1 j).im) := by
    apply (realSplitEquivCn n).injective
    rw [(realSplitEquivCn n).apply_symm_apply]
    ext j
    simp [realSplitEquivCn, Complex.re_add_im]
  rw [hsymm]
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · cases i with
    | inl j =>
      change (q.1 j + (conjTBar n q).2 (Fin.castSucc j)) / 2 = ((q.1 j).re : ℂ)
      rw [conjTBar_snd_castSucc, div_eq_iff (two_ne_zero' ℂ)]
      exact Complex.ext (by simp; ring) (by simp)
    | inr j =>
      change (q.1 j - (conjTBar n q).2 (Fin.castSucc j)) / (2 * Complex.I) = ((q.1 j).im : ℂ)
      have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      rw [conjTBar_snd_castSucc, div_eq_iff h2I]
      exact Complex.ext (by simp) (by simp; ring)
  · change (q.2 + (conjTBar n q).2 (Fin.last n)) / 2 = (q.2.re : ℂ)
    rw [conjTBar_snd_last, div_eq_iff (two_ne_zero' ℂ)]
    exact Complex.ext (by simp; ring) (by simp)

private lemma exists_realGraph_and_complexification {n : ℕ} {ρ₁ : ((Fin n → ℂ) × ℂ) → ℝ}
    (hρ₁_0 : ρ₁ 0 = 0) (hρ₁_an : AnalyticAt ℝ ρ₁ 0)
    (hρ₁_fderiv : ∀ v, fderiv ℝ ρ₁ 0 v = v.2.im) :
    ∃ (φ : (Fin n → ℂ) × ℝ → ℝ) (Φ : (Fin n ⊕ Fin n → ℂ) × ℂ → ℂ),
      AnalyticAt ℝ φ (0, 0) ∧ φ (0, 0) = 0 ∧
      AnalyticAt ℂ Φ (0, 0) ∧ Φ (0, 0) = 0 ∧ fderiv ℂ Φ (0, 0) (0, 1) = 0 ∧
      (∀ z, Φ (star z) = star (Φ z)) ∧
      (∀ᶠ q : (Fin n → ℂ) × ℂ in 𝓝 0, ρ₁ q = 0 ↔ q.2.im = φ (q.1, q.2.re)) ∧
      (∀ᶠ q : (Fin n → ℂ) × ℂ in 𝓝 0,
        Φ (complexGraphArgCLM n (conjTBar n q, q.2)) = (φ (q.1, q.2.re) : ℂ)) := by
  let embedR : (((Fin n → ℂ) × ℝ) × ℝ) →L[ℝ] ((Fin n → ℂ) × ℂ) :=
    (ContinuousLinearMap.fst ℝ (Fin n → ℂ) ℝ).comp
      (ContinuousLinearMap.fst ℝ ((Fin n → ℂ) × ℝ) ℝ) |>.prod
      (Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ (Fin n → ℂ) ℝ).comp
          (ContinuousLinearMap.fst ℝ ((Fin n → ℂ) × ℝ) ℝ)) +
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I).comp
          (ContinuousLinearMap.snd ℝ ((Fin n → ℂ) × ℝ) ℝ)))
  have hembedR : ∀ p : ((Fin n → ℂ) × ℝ) × ℝ,
      embedR p = (p.1.1, (p.1.2 : ℂ) + (p.2 : ℂ) * Complex.I) := fun p ↦
    Prod.ext rfl (by simp [embedR, Complex.real_smul, mul_comm])
  let R : ((Fin n → ℂ) × ℝ) × ℝ → ℝ := fun p ↦ ρ₁ (embedR p)
  have hR_an : AnalyticAt ℝ R ((0, 0), 0) :=
    hρ₁_an.comp_of_eq (embedR.analyticAt _) (by simp [hembedR])
  have h0_emb : embedR ((0, 0), 0) = 0 := map_zero embedR
  have hR_0 : R ((0, 0), 0) = 0 := by change ρ₁ (embedR ((0, 0), 0)) = 0; rw [h0_emb, hρ₁_0]
  have hR_fderiv : fderiv ℝ R ((0, 0), 0) = (fderiv ℝ ρ₁ 0).comp embedR := by
    have h1 : HasFDerivAt ρ₁ (fderiv ℝ ρ₁ 0) (embedR ((0, 0), 0)) :=
      h0_emb.symm ▸ hρ₁_an.differentiableAt.hasFDerivAt
    exact (h1.comp ((0, 0), 0) embedR.hasFDerivAt).fderiv
  have hR_deriv : deriv (fun v : ℝ ↦ R ((0, 0), v)) 0 ≠ 0 := by
    let γR : ℝ →L[ℝ] ((Fin n → ℂ) × ℝ) × ℝ :=
      (0 : ℝ →L[ℝ] (Fin n → ℂ) × ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
    have hγ0 : γR 0 = ((0, 0), 0) := Prod.ext (Prod.ext rfl rfl) rfl
    have h1 : HasFDerivAt R (fderiv ℝ R ((0, 0), 0)) (γR 0) :=
      hγ0.symm ▸ hR_an.differentiableAt.hasFDerivAt
    have hd : HasFDerivAt (fun v : ℝ ↦ R ((0, 0), v)) ((fderiv ℝ R ((0, 0), 0)).comp γR) 0 :=
      h1.comp 0 γR.hasFDerivAt
    rw [hd.hasDerivAt.deriv, hR_fderiv]
    change fderiv ℝ ρ₁ 0 (embedR ((0, 0), 1)) ≠ 0
    rw [hρ₁_fderiv]; simp [hembedR]
  obtain ⟨φ, hφ_an, hφ0, hR_gr, hR_iff⟩ :=
    hR_an.exists_analyticAt_eventually_eq_zero_iff hR_0 hR_deriv
  let ιR : ℝ →L[ℝ] (Fin n → ℂ) × ℝ := (0 : ℝ →L[ℝ] (Fin n → ℂ)).prod (ContinuousLinearMap.id ℝ ℝ)
  let ψ : ℝ → ℝ := fun u ↦ φ (ιR u)
  have hψ_an : AnalyticAt ℝ ψ 0 := hφ_an.comp_of_eq (ιR.analyticAt 0) (by simp [ιR])
  have hψ0 : ψ 0 = 0 := by simp [ψ, ιR, hφ0]
  have hψ_fderiv0 : fderiv ℝ ψ 0 1 = 0 := by
    have hgr_u : (fun u : ℝ ↦ R (ιR u, ψ u)) =ᶠ[𝓝 0] (0 : ℝ → ℝ) :=
      (show Tendsto ιR (𝓝 0) (𝓝 (0, 0)) by simpa [ιR] using ιR.continuous.tendsto 0).eventually
        hR_gr
    have hfd_zero : fderiv ℝ (fun u : ℝ ↦ R (ιR u, ψ u)) 0 = 0 := by rw [hgr_u.fderiv_eq]; simp
    have hd_pair : HasFDerivAt (fun u : ℝ ↦ (ιR u, ψ u)) (ιR.prod (fderiv ℝ ψ 0)) 0 :=
      ιR.hasFDerivAt.prodMk hψ_an.differentiableAt.hasFDerivAt
    have hp0 : (ιR 0, ψ 0) = ((0, 0), 0) := Prod.ext (Prod.ext rfl rfl) hψ0
    have hR0 : HasFDerivAt R (fderiv ℝ R ((0, 0), 0)) (ιR 0, ψ 0) :=
      hp0.symm ▸ hR_an.differentiableAt.hasFDerivAt
    have hd_comp : HasFDerivAt (fun u : ℝ ↦ R (ιR u, ψ u))
        ((fderiv ℝ R ((0, 0), 0)).comp (ιR.prod (fderiv ℝ ψ 0))) 0 :=
      (hR0.comp 0 hd_pair).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have heval := ContinuousLinearMap.ext_iff.mp (hd_comp.fderiv.symm.trans hfd_zero) 1
    rw [hR_fderiv] at heval
    change fderiv ℝ ρ₁ 0 (embedR ((0, 1), fderiv ℝ ψ 0 1)) = 0 at heval
    rw [hρ₁_fderiv, hembedR] at heval; simpa using heval
  let φ_real : (Fin n ⊕ Fin n → ℝ) × ℝ → ℝ := fun p ↦ φ (realSplitEquivCn n p.1, p.2)
  have hφ_real_an : AnalyticAt ℝ φ_real (0, 0) :=
    hφ_an.comp_of_eq ((((realSplitEquivCn n).toContinuousLinearMap.analyticAt 0).comp_of_eq
      analyticAt_fst rfl).prod analyticAt_snd) (by simp)
  obtain ⟨Φ, hΦ_an_raw, hΦ_real, hΦ_star⟩ := hφ_real_an.exists_complexification_prod
  have h0_pt : ((fun _ : Fin n ⊕ Fin n ↦ ((0 : ℝ) : ℂ)), ((0 : ℝ) : ℂ)) = (0, 0) := by ext <;> simp
  have hΦ_an : AnalyticAt ℂ Φ (0, 0) := h0_pt ▸ hΦ_an_raw
  have hΦ_0 : Φ (0, 0) = 0 := by
    have h := hΦ_real.self_of_nhds
    change Φ ((fun _ : Fin n ⊕ Fin n ↦ ((0 : ℝ) : ℂ)), ((0 : ℝ) : ℂ)) = (φ_real (0, 0) : ℂ) at h
    rw [h0_pt] at h; simpa [φ_real, hφ0] using h
  have hΦ_fderiv_01 : fderiv ℂ Φ (0, 0) (0, 1) = 0 := by
    let ιC : ℝ →L[ℝ] (Fin n ⊕ Fin n → ℂ) × ℂ :=
      (0 : ℝ →L[ℝ] (Fin n ⊕ Fin n → ℂ)).prod Complex.ofRealCLM
    let ιR0 : ℝ →L[ℝ] (Fin n ⊕ Fin n → ℝ) × ℝ :=
      (0 : ℝ →L[ℝ] (Fin n ⊕ Fin n → ℝ)).prod (ContinuousLinearMap.id ℝ ℝ)
    have hev_u : (fun u : ℝ ↦ Φ (ιC u)) =ᶠ[𝓝 0] fun u : ℝ ↦ Complex.ofRealCLM (ψ u) := by
      have ht : Tendsto ιR0 (𝓝 0) (𝓝 (0, 0)) := by simpa [ιR0] using ιR0.continuous.tendsto 0
      filter_upwards [ht.eventually hΦ_real] with u hu
      have harg : ((fun i : Fin n ⊕ Fin n ↦ (((ιR0 u).1 i : ℝ) : ℂ)), (((ιR0 u).2 : ℝ) : ℂ)) =
          ιC u := by ext <;> simp [ιR0, ιC]
      have hrhs : (φ_real (ιR0 u) : ℂ) = Complex.ofRealCLM (ψ u) := by simp [φ_real, ιR0, ψ, ιR]
      exact harg ▸ hrhs ▸ hu
    have hd_lhs : HasFDerivAt (fun u : ℝ ↦ Φ (ιC u))
        (((fderiv ℂ Φ (0, 0)).restrictScalars ℝ).comp ιC) 0 := by
      have hι0 : ιC 0 = (0, 0) := Prod.ext rfl (map_zero _)
      have h1 : HasFDerivAt Φ ((fderiv ℂ Φ (0, 0)).restrictScalars ℝ) (ιC 0) :=
        hι0.symm ▸ hΦ_an.differentiableAt.hasFDerivAt.restrictScalars ℝ
      exact h1.comp 0 ιC.hasFDerivAt
    have hd_rhs : HasFDerivAt (fun u : ℝ ↦ Complex.ofRealCLM (ψ u))
        (Complex.ofRealCLM.comp (fderiv ℝ ψ 0)) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp 0 hψ_an.differentiableAt.hasFDerivAt
    have heval := ContinuousLinearMap.ext_iff.mp
      (hd_lhs.fderiv.symm.trans (hev_u.fderiv_eq.trans hd_rhs.fderiv)) 1
    simpa [ιC, hψ_fderiv0] using heval
  have hR_q : ∀ᶠ q : (Fin n → ℂ) × ℂ in 𝓝 0, ρ₁ q = 0 ↔ q.2.im = φ (q.1, q.2.re) := by
    have hc : Continuous (fun q : (Fin n → ℂ) × ℂ ↦ ((q.1, q.2.re), q.2.im)) :=
      (continuous_fst.prodMk (Complex.continuous_re.comp continuous_snd)).prodMk
        (Complex.continuous_im.comp continuous_snd)
    have ht : Tendsto (fun q : (Fin n → ℂ) × ℂ ↦ ((q.1, q.2.re), q.2.im)) (𝓝 0) (𝓝 ((0, 0), 0)) :=
      by simpa using hc.tendsto 0
    filter_upwards [ht.eventually hR_iff] with q hq
    have hemb : embedR ((q.1, q.2.re), q.2.im) = q := by
      rw [hembedR]; exact Prod.ext rfl (Complex.re_add_im q.2)
    simpa [R, hemb, eq_comm] using hq
  have hΦ_q : ∀ᶠ q : (Fin n → ℂ) × ℂ in 𝓝 0,
      Φ (complexGraphArgCLM n (conjTBar n q, q.2)) = (φ (q.1, q.2.re) : ℂ) := by
    have hc : Continuous (fun q : (Fin n → ℂ) × ℂ ↦ ((realSplitEquivCn n).symm q.1, q.2.re)) :=
      ((realSplitEquivCn n).symm.continuous.comp continuous_fst).prodMk
        (Complex.continuous_re.comp continuous_snd)
    have ht : Tendsto (fun q : (Fin n → ℂ) × ℂ ↦ ((realSplitEquivCn n).symm q.1, q.2.re)) (𝓝 0)
        (𝓝 (0, 0)) := by simpa using hc.tendsto 0
    filter_upwards [ht.eventually hΦ_real] with q hq
    rw [complexGraphArgCLM_conjTBar, hq]; simp [φ_real]
  exact ⟨φ, Φ, hφ_an, hφ0, hΦ_an, hΦ_0, hΦ_fderiv_01, hΦ_star, hR_q, hΦ_q⟩

private lemma exists_holomorphicGraphingRoot {n : ℕ} {Φ : (Fin n ⊕ Fin n → ℂ) × ℂ → ℂ}
    (hΦ_an : AnalyticAt ℂ Φ (0, 0)) (hΦ_0 : Φ (0, 0) = 0)
    (hΦ_fderiv_01 : fderiv ℂ Φ (0, 0) (0, 1) = 0) (hΦ_star : ∀ z, Φ (star z) = star (Φ z)) :
    ∃ Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ,
      AnalyticAt ℂ Θ 0 ∧ Θ 0 = 0 ∧
      ((fun x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦
        conjGraphingFunCn1 n Θ (fun j ↦ x.2 (Fin.castSucc j), Fin.snoc x.1 (Θ x))) =ᶠ[𝓝 0]
        fun x ↦ x.2 (Fin.last n)) ∧
      (∀ᶠ q : (Fin n → ℂ) × ℂ in 𝓝 0,
        (q.2.im : ℂ) - Φ (complexGraphArgCLM n (conjTBar n q, q.2)) = 0 ↔
          q.2 = Θ (conjTBar n q)) := by
  let linW : (((Fin n → ℂ) × (Fin (n + 1) → ℂ)) × ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((2 * Complex.I)⁻¹)).comp
      ((ContinuousLinearMap.snd ℂ ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) ℂ) -
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) ↦ ℂ) (Fin.last n)).comp
          ((ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin (n + 1) → ℂ)).comp
            (ContinuousLinearMap.fst ℂ ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) ℂ))))
  have hlinW : ∀ p, linW p = (p.2 - p.1.2 (Fin.last n)) / (2 * Complex.I) := fun p ↦ by
    change (p.2 - p.1.2 (Fin.last n)) * (2 * Complex.I)⁻¹ =
      (p.2 - p.1.2 (Fin.last n)) / (2 * Complex.I)
    rw [div_eq_mul_inv]
  let G : ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) × ℂ → ℂ := fun p ↦ linW p - Φ (complexGraphArgCLM n p)
  have hG_an : AnalyticAt ℂ G (0, 0) :=
    (linW.analyticAt (0, 0)).sub
      (hΦ_an.comp_of_eq ((complexGraphArgCLM n).analyticAt (0, 0)) (map_zero _))
  have hc0 : complexGraphArgCLM n (0, 0) = (0, 0) := map_zero _
  have hG_0 : G (0, 0) = 0 := by
    have hl0 : linW (0, 0) = 0 := map_zero linW
    change linW (0, 0) - Φ (complexGraphArgCLM n (0, 0)) = 0
    rw [hl0, hc0, hΦ_0, sub_self]
  have hG_deriv : deriv (fun w : ℂ ↦ G (0, w)) 0 ≠ 0 := by
    let jC : ℂ →L[ℂ] ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) × ℂ :=
      (0 : ℂ →L[ℂ] (Fin n → ℂ) × (Fin (n + 1) → ℂ)).prod (ContinuousLinearMap.id ℂ ℂ)
    have hΦ_comp : HasFDerivAt (fun p ↦ Φ (complexGraphArgCLM n p))
        ((fderiv ℂ Φ (0, 0)).comp (complexGraphArgCLM n)) (0, 0) := by
      have h1 : HasFDerivAt Φ (fderiv ℂ Φ (0, 0)) (complexGraphArgCLM n (0, 0)) := by
        rw [hc0]; exact hΦ_an.differentiableAt.hasFDerivAt
      exact h1.comp (0, 0) (complexGraphArgCLM n).hasFDerivAt
    have hG_fd : HasFDerivAt G (linW - (fderiv ℂ Φ (0, 0)).comp (complexGraphArgCLM n)) (0, 0) :=
      linW.hasFDerivAt.sub hΦ_comp
    have hd_w : HasFDerivAt (fun w : ℂ ↦ G (0, w))
        ((linW - (fderiv ℂ Φ (0, 0)).comp (complexGraphArgCLM n)).comp jC) 0 := by
      have h2 : HasFDerivAt G (linW - (fderiv ℂ Φ (0, 0)).comp (complexGraphArgCLM n)) (jC 0) := by
        rw [show jC 0 = (0, 0) from Prod.ext rfl rfl]; exact hG_fd
      exact h2.comp 0 jC.hasFDerivAt
    rw [hd_w.hasDerivAt.deriv]
    have harg01 : complexGraphArgCLM n (jC 1) =
        ((2 : ℂ)⁻¹) • ((0 : Fin n ⊕ Fin n → ℂ), (1 : ℂ)) :=
      Prod.ext (funext fun i ↦ by cases i <;> simp [jC, complexGraphArgFun])
        (by simp [jC, complexGraphArgFun, div_eq_inv_mul])
    change linW (jC 1) - fderiv ℂ Φ (0, 0) (complexGraphArgCLM n (jC 1)) ≠ 0
    rw [harg01, map_smul, hΦ_fderiv_01, smul_zero, sub_zero, hlinW]; simp [jC, div_eq_mul_inv]
  obtain ⟨Θ, hΘ_an, hΘ0, hG_gr, hG_iff⟩ :=
    hG_an.exists_analyticAt_eventually_eq_zero_iff hG_0 hG_deriv
  have hG_swap : ∀ p, G (swapConjGraphArg n p) = star (G p) := fun p ↦ by
    have hI : star (2 * Complex.I : ℂ) = -(2 * Complex.I) := by simp
    simp only [G, hlinW, complexGraphArgCLM_swapConj, hΦ_star, star_sub, star_div₀, hI, div_neg]
    simp only [swapConjGraphArg, Fin.snoc_last]; ring
  have hcont_swapΘ : ContinuousAt (fun x ↦ swapConjGraphArg n (x, Θ x)) 0 :=
    (continuous_swapConjGraphArg n).continuousAt.comp (continuousAt_id.prodMk hΘ_an.continuousAt)
  have hswap0 : swapConjGraphArg n (0, Θ 0) = (0, 0) :=
    Prod.ext (Prod.ext (funext fun _ ↦ by simp [swapConjGraphArg]) (funext fun μ ↦
      Fin.lastCases (by simp [swapConjGraphArg, hΘ0]) (fun _ ↦ by simp [swapConjGraphArg]) μ))
      (by simp [swapConjGraphArg])
  have ht_swapΘ : Tendsto (fun x ↦ swapConjGraphArg n (x, Θ x)) (𝓝 0) (𝓝 (0, 0)) :=
    hswap0 ▸ hcont_swapΘ.tendsto
  have hreal_ev : (fun x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦
      conjGraphingFunCn1 n Θ (fun j ↦ x.2 (Fin.castSucc j), Fin.snoc x.1 (Θ x))) =ᶠ[𝓝 0]
      fun x ↦ x.2 (Fin.last n) := by
    filter_upwards [hG_gr, ht_swapΘ.eventually hG_iff] with x hx hsw
    have hGs : G (swapConjGraphArg n (x, Θ x)) = 0 := by rw [hG_swap, hx, star_zero]
    have hst := congr_arg star (hsw.mp hGs)
    have hsnoc_star : (Fin.snoc (fun j ↦ star (x.1 j)) (star (Θ x)) : Fin (n + 1) → ℂ) =
        fun μ ↦ star (Fin.snoc (α := fun _ ↦ ℂ) x.1 (Θ x) μ) := by
      ext μ; exact Fin.lastCases (by simp) (fun _ ↦ by simp) μ
    dsimp only [swapConjGraphArg] at hst; rw [star_star, hsnoc_star] at hst
    exact hst
  have hG_q : ∀ᶠ q : (Fin n → ℂ) × ℂ in 𝓝 0,
      (q.2.im : ℂ) - Φ (complexGraphArgCLM n (conjTBar n q, q.2)) = 0 ↔
        q.2 = Θ (conjTBar n q) := by
    have ht : Tendsto (fun q : (Fin n → ℂ) × ℂ ↦ (conjTBar n q, q.2)) (𝓝 0) (𝓝 (0, 0)) := by
      simpa using ((continuous_conjTBar n).prodMk continuous_snd).tendsto 0
    filter_upwards [ht.eventually hG_iff] with q hq
    have him_eq : linW (conjTBar n q, q.2) = (q.2.im : ℂ) := by
      rw [hlinW, conjTBar_snd_last, div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
      exact Complex.ext (by simp) (by simp; ring)
    simpa [G, him_eq, eq_comm] using hq
  exact ⟨Θ, hΘ_an, hΘ0, hreal_ev, hG_q⟩

/-- **Existence of complexified real graphing charts.** At any point $x_0 \in M$ of a smooth
real-analytic CR hypersurface $M \subseteq (\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$,
after translating $x_0$ to $0$ and applying a continuous $\mathbb{C}$-linear automorphism $A$, the
hypersurface is represented on an open polydisc `Metric.ball 0 r₀` simultaneously as the
real-analytic graph $\mathrm{Im}\, q_2 = \varphi(q_1, \mathrm{Re}\, q_2)$ and as the complexified
holomorphic graph $\Gamma_{n, \Theta}(\mathrm{ball}(0, r_0))$ of a holomorphic function $\Theta$ on
$\mathrm{ball}(0, r_0) \subseteq (\mathrm{Fin}\, n \to \mathbb{C}) \times
(\mathrm{Fin}\, (n + 1) \to \mathbb{C})$ satisfying $\Theta(0) = 0$ and the intrinsic reality
identity everywhere on $\mathrm{ball}(0, r_0)$. -/
theorem IsRealAnalyticCRHypersurface.exists_complexifiedGraphingChart {n : ℕ}
    {M : Set ((Fin n → ℂ) × ℂ)} (hM : IsRealAnalyticCRHypersurface n M)
    {x₀ : (Fin n → ℂ) × ℂ} (hx₀ : x₀ ∈ M) :
    ∃ (A : ((Fin n → ℂ) × ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ)) (r₀ : ℝ) (_ : 0 < r₀)
      (φ : (Fin n → ℂ) × ℝ → ℝ) (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ),
      AnalyticAt ℝ φ (0, 0) ∧ φ (0, 0) = 0 ∧
      AnalyticOnNhd ℂ Θ (ball 0 r₀) ∧ Θ 0 = 0 ∧
      ({q | x₀ + A.symm q ∈ M} ∩ ball 0 r₀ =
        {q ∈ ball 0 r₀ | q.2.im = φ (q.1, q.2.re)}) ∧
      ({q | x₀ + A.symm q ∈ M} ∩ ball 0 r₀ =
        graphedHypersurfaceTBar n Θ (ball 0 r₀)) ∧
      (∀ x ∈ ball (0 : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) r₀, IsRealGraphingFunCn1At n Θ x) := by
  obtain ⟨V, ρ, hV_open, hx₀V, hρ_an, hMV, hfd_ne⟩ :=
    (isRealAnalyticCRHypersurface_iff_exists_definingFun.mp hM).2 x₀ hx₀
  have hρx₀ : ρ x₀ = 0 := ((Set.ext_iff.mp hMV x₀).mp ⟨hx₀, hx₀V⟩).2
  obtain ⟨A, hA_im⟩ := exists_cle_im_snd_eq hfd_ne
  let A_R : ((Fin n → ℂ) × ℂ) →L[ℝ] ((Fin n → ℂ) × ℂ) :=
    (A.symm.restrictScalars ℝ).toContinuousLinearMap
  let ρ₁ : ((Fin n → ℂ) × ℂ) → ℝ := fun q ↦ ρ (x₀ + A_R q)
  have hρ₁_0 : ρ₁ 0 = 0 := by simp [ρ₁, A_R, hρx₀]
  have hρ₁_an : AnalyticAt ℝ ρ₁ 0 :=
    (hρ_an x₀ (by simpa using hx₀V)).comp_of_eq
      (analyticAt_const.add (A_R.analyticAt 0)) (by simp [A_R])
  have hρ₁_fderiv : ∀ v, fderiv ℝ ρ₁ 0 v = v.2.im := fun v ↦ by
    have h1 : HasFDerivAt ρ (fderiv ℝ ρ x₀) (x₀ + A_R 0) := by
      simpa [A_R] using (hρ_an x₀ hx₀V).differentiableAt.hasFDerivAt
    have hd : HasFDerivAt ρ₁ ((fderiv ℝ ρ x₀).comp A_R) 0 :=
      h1.comp 0 (A_R.hasFDerivAt.const_add x₀)
    rw [hd.fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ ρ x₀ (A.symm v) = v.2.im
    rw [← hA_im (A.symm v), A.apply_symm_apply]
  obtain ⟨φ, Φ, hφ_an, hφ0, hΦ_an, hΦ_0, hΦ_fd, hΦ_star, hR_q, hΦ_q⟩ :=
    exists_realGraph_and_complexification hρ₁_0 hρ₁_an hρ₁_fderiv
  obtain ⟨Θ, hΘ_an, hΘ0, hreal_ev, hG_q⟩ :=
    exists_holomorphicGraphingRoot hΦ_an hΦ_0 hΦ_fd hΦ_star
  obtain ⟨r₁, hr₁, hΘ_ball⟩ := hΘ_an.exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, hreal_ball⟩ := Metric.eventually_nhds_iff_ball.mp hreal_ev
  have hV₁_nhds : ∀ᶠ q : (Fin n → ℂ) × ℂ in 𝓝 0, x₀ + A.symm q ∈ V := by
    refine (continuous_const.add A_R.continuous).continuousAt.preimage_mem_nhds ?_
    simpa [A_R] using hV_open.mem_nhds hx₀V
  obtain ⟨r₃, hr₃, hq_ball⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.Eventually.and hV₁_nhds (Filter.Eventually.and hR_q (Filter.Eventually.and hΦ_q hG_q)))
  let r₀ : ℝ := min r₁ (min r₂ r₃)
  have hr₀ : 0 < r₀ := lt_min hr₁ (lt_min hr₂ hr₃)
  have hr₀_1 : r₀ ≤ r₁ := min_le_left _ _
  have hr₀_2 : r₀ ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀_3 : r₀ ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hM'_eq1 : {q | x₀ + A.symm q ∈ M} ∩ ball 0 r₀ =
      {q ∈ ball 0 r₀ | q.2.im = φ (q.1, q.2.re)} := by
    ext q; simp only [mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨hqM, hqb⟩ ↦ ?_, fun ⟨hqb, hqφ⟩ ↦ ?_⟩
    · obtain ⟨hqV, hqR, _, _⟩ := hq_ball q (ball_subset_ball hr₀_3 hqb)
      exact ⟨hqb, hqR.mp (((Set.ext_iff.mp hMV (x₀ + A.symm q)).mp ⟨hqM, hqV⟩).2)⟩
    · obtain ⟨hqV, hqR, _, _⟩ := hq_ball q (ball_subset_ball hr₀_3 hqb)
      exact ⟨((Set.ext_iff.mp hMV (x₀ + A.symm q)).mpr ⟨hqV, hqR.mpr hqφ⟩).1, hqb⟩
  have hM'_eq2 : {q | x₀ + A.symm q ∈ M} ∩ ball 0 r₀ =
      graphedHypersurfaceTBar n Θ (ball 0 r₀) := by
    rw [hM'_eq1]; ext q
    simp only [mem_ofPred_eq, mem_graphedHypersurfaceTBar_iff, and_congr_right_iff]; intro hqb
    obtain ⟨_, _, hqΦ, hqG⟩ := hq_ball q (ball_subset_ball hr₀_3 hqb)
    rw [← hqG, hqΦ, sub_eq_zero, Complex.ofReal_inj]
  refine ⟨A, r₀, hr₀, φ, Θ, hφ_an, hφ0, hΘ_ball.mono (ball_subset_ball hr₀_1), hΘ0,
    hM'_eq1, hM'_eq2, fun x hx ↦ ?_⟩
  rw [isRealGraphingFunCn1At_iff]
  filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball hr₀_2 hx)] with y hy using hreal_ball y hy

end ExistsComplexifiedGraphingChart

end

end TauCeti
