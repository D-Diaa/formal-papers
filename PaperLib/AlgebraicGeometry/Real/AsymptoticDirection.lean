module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.Projectivization

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Asymptotic Directions of Real Planar Sets and Plane Algebraic Curves

Projective asymptotic directions of planar sets $A \subseteq \mathbb{R}^2$ modeled on Mathlib's
canonical real projective line `ℙ ℝ (ℝ × ℝ)` (`Projectivization ℝ (ℝ × ℝ)`), with closed double
cones, compactness criteria, and the total-degree bound for real plane algebraic curves.

## Main declarations

* Charts, equivalences, rays, cones: `slopeDir`, `xAxisDir`, `yAxisDir`, `invSlopeDir`,
  `projLineEquivOption`, `swapDir`, `dirVec`, `dirRay`, `horizDoubleCone`, `vertDoubleCone`.
* Asymptotic directions & compactness: `asymptoticDirections`,
  `slopeDir_ne_zero_mem_asymptoticDirections_tfae`,
  `exists_mem_asymptoticDirections_horizDoubleCone`,
  `exists_mem_asymptoticDirections_vertDoubleCone`, `asymptoticDirections_eq_empty_iff_isBounded`,
  `isBounded_inter_of_disjoint_asymptoticDirections`,
  `exists_radius_sq_le_of_disjoint_asymptoticDirections`.
* Plane curves & degree bound: `planeEval`, `planeZeroLocus`, `eval_topHomog_slope_eq_zero`,
  `eval_topHomog_yAxis_eq_zero`, `finite_asymptoticDirections_of_subset_planeZeroLocus`,
  `ncard_asymptoticDirections_le_totalDegree`, `encard_asymptoticDirections_le_totalDegree`.
* Witnesses: `asymptoticDirections_ray_two`, `asymptoticDirections_unitCircle`,
  `asymptoticDirections_unitHyperbola`, `ncard_asymptoticDirections_unitHyperbola`,
  `totalDegree_unitHyperbola_poly`.
-/

@[expose] public section

open Filter Set Topology
open scoped LinearAlgebra.Projectivization

/-! ### Part 1: Real projective line charts, swap involution, rays, and double cones -/

namespace AlgebraicGeometry
noncomputable section
section ProjectiveLine

/-- The planar projective direction corresponding to the line `y = α * x`. -/
def slopeDir (α : ℝ) : ℙ ℝ (ℝ × ℝ) := Projectivization.mk ℝ (1, α) (by simp)

/-- The horizontal `x`-axis direction (`y = 0`). -/
def xAxisDir : ℙ ℝ (ℝ × ℝ) := slopeDir 0

/-- The vertical `y`-axis direction (`x = 0`). -/
def yAxisDir : ℙ ℝ (ℝ × ℝ) := Projectivization.mk ℝ (0, 1) (by simp)

/-- The planar projective direction corresponding to the line `x = β * y`. -/
def invSlopeDir (β : ℝ) : ℙ ℝ (ℝ × ℝ) := Projectivization.mk ℝ (β, 1) (by simp)

theorem slopeDir_def (α : ℝ) : slopeDir α = Projectivization.mk ℝ (1, α) (by simp) := rfl

theorem xAxisDir_def : xAxisDir = slopeDir 0 := rfl

theorem yAxisDir_def : yAxisDir = Projectivization.mk ℝ (0, 1) (by simp) := rfl

theorem invSlopeDir_def (β : ℝ) : invSlopeDir β = Projectivization.mk ℝ (β, 1) (by simp) := rfl

@[simp, grind =] theorem invSlopeDir_zero : invSlopeDir 0 = yAxisDir := rfl

theorem mk_eq_slopeDir {v : ℝ × ℝ} (hv : v ≠ 0) (hv1 : v.1 ≠ 0) :
    Projectivization.mk ℝ v hv = slopeDir (v.2 / v.1) :=
  (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨v.1, by ext <;> simp [mul_div_cancel₀ _ hv1]⟩

theorem mk_eq_yAxisDir {v : ℝ × ℝ} (hv : v ≠ 0) (hv1 : v.1 = 0) :
    Projectivization.mk ℝ v hv = yAxisDir :=
  (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨v.2, by ext <;> simp [hv1]⟩

theorem mk_eq_invSlopeDir {v : ℝ × ℝ} (hv : v ≠ 0) (hv2 : v.2 ≠ 0) :
    Projectivization.mk ℝ v hv = invSlopeDir (v.1 / v.2) :=
  (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨v.2, by ext <;> simp [mul_div_cancel₀ _ hv2]⟩

/-- Explicit bijection `ℙ ℝ (ℝ × ℝ) ≃ Option ℝ` (`slopeDir α ↦ some α`, `yAxisDir ↦ none`). -/
def projLineEquivOption : ℙ ℝ (ℝ × ℝ) ≃ Option ℝ where
  toFun := Projectivization.lift (fun v ↦ if v.1.1 = 0 then none else some (v.1.2 / v.1.1))
    (fun ⟨a, ha⟩ ⟨b, _⟩ t ht ↦ by
      have ht0 : t ≠ 0 := fun h0 ↦ ha (by simpa [h0] using ht)
      obtain ⟨h1, h2⟩ : a.1 = t * b.1 ∧ a.2 = t * b.2 := by simpa [Prod.ext_iff] using ht
      by_cases hb1 : b.1 = 0 <;> simp [hb1, h1, h2, ht0, mul_div_mul_left _ _ ht0])
  invFun | some α => slopeDir α | none => yAxisDir
  left_inv d := by
    induction d using Projectivization.ind with | h v hv =>
    change (match Projectivization.lift _ _ (Projectivization.mk ℝ v hv) with
      | some α => slopeDir α | none => yAxisDir) = Projectivization.mk ℝ v hv
    rw [Projectivization.lift_mk]
    by_cases h1 : v.1 = 0 <;> simp [h1, mk_eq_yAxisDir, mk_eq_slopeDir]
  right_inv o := by cases o <;> simp [yAxisDir_def, slopeDir_def]

@[simp, grind =] theorem projLineEquivOption_slopeDir (α : ℝ) :
    projLineEquivOption (slopeDir α) = some α := by simp [projLineEquivOption, slopeDir_def]

@[simp, grind =] theorem projLineEquivOption_yAxisDir :
    projLineEquivOption yAxisDir = none := by simp [projLineEquivOption, yAxisDir_def]

@[simp, grind =] theorem projLineEquivOption_xAxisDir :
    projLineEquivOption xAxisDir = some 0 := projLineEquivOption_slopeDir 0

@[simp, grind =] theorem projLineEquivOption_symm_some (α : ℝ) :
    projLineEquivOption.symm (some α) = slopeDir α := rfl

@[simp, grind =] theorem projLineEquivOption_symm_none :
    projLineEquivOption.symm none = yAxisDir := rfl

/-- The coordinate-swap involution `ℙ ℝ (ℝ × ℝ) ≃ ℙ ℝ (ℝ × ℝ)` induced by `(x, y) ↦ (y, x)`. -/
def swapDir : ℙ ℝ (ℝ × ℝ) ≃ ℙ ℝ (ℝ × ℝ) where
  toFun := Projectivization.map
    (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap (LinearEquiv.prodComm ℝ ℝ ℝ).injective
  invFun := Projectivization.map
    (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap (LinearEquiv.prodComm ℝ ℝ ℝ).injective
  left_inv d := Projectivization.ind (fun _ _ ↦ by simp [Projectivization.map_mk]) d
  right_inv d := Projectivization.ind (fun _ _ ↦ by simp [Projectivization.map_mk]) d

theorem swapDir_mk (v : ℝ × ℝ) (hv : v ≠ 0) : swapDir (Projectivization.mk ℝ v hv) =
    Projectivization.mk ℝ v.swap (fun h ↦ hv (Prod.swap_injective (by simpa using h))) := rfl

@[simp, grind =] theorem swapDir_slopeDir (α : ℝ) : swapDir (slopeDir α) = invSlopeDir α := rfl

@[simp, grind =] theorem swapDir_invSlopeDir (β : ℝ) : swapDir (invSlopeDir β) = slopeDir β := rfl

@[simp, grind =] theorem swapDir_yAxisDir : swapDir yAxisDir = slopeDir 0 := rfl

@[simp, grind =] theorem swapDir_xAxisDir : swapDir xAxisDir = yAxisDir := rfl

@[simp, grind =] theorem swapDir_swapDir (d : ℙ ℝ (ℝ × ℝ)) : swapDir (swapDir d) = d :=
  swapDir.left_inv d

@[simp, grind =] theorem swapDir_symm : swapDir.symm = swapDir := rfl

theorem invSlopeDir_eq_slopeDir_inv {β : ℝ} (hβ : β ≠ 0) : invSlopeDir β = slopeDir β⁻¹ :=
  (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨β, by ext <;> simp [hβ]⟩

theorem slopeDir_eq_invSlopeDir_inv {α : ℝ} (hα : α ≠ 0) : slopeDir α = invSlopeDir α⁻¹ := by
  rw [invSlopeDir_eq_slopeDir_inv (inv_ne_zero hα), inv_inv]

theorem swapDir_slopeDir_eq_of_ne_zero {α : ℝ} (hα : α ≠ 0) :
    swapDir (slopeDir α) = slopeDir α⁻¹ := by rw [swapDir_slopeDir, invSlopeDir_eq_slopeDir_inv hα]

/-- `slopeDir` is injective on `ℝ`. -/
theorem slopeDir_injective : Function.Injective slopeDir := fun _ _ h ↦
  Option.some.inj (by simpa using congrArg projLineEquivOption h)

/-- `invSlopeDir` is injective on `ℝ`. -/
theorem invSlopeDir_injective : Function.Injective invSlopeDir := fun _ _ h ↦
  slopeDir_injective (by simpa using congrArg swapDir h)

@[simp, grind =] theorem slopeDir_eq_iff {α β : ℝ} : slopeDir α = slopeDir β ↔ α = β :=
  slopeDir_injective.eq_iff

@[simp, grind =] theorem invSlopeDir_eq_iff {α β : ℝ} : invSlopeDir α = invSlopeDir β ↔ α = β :=
  invSlopeDir_injective.eq_iff

@[simp] theorem slopeDir_ne_yAxisDir (α : ℝ) : slopeDir α ≠ yAxisDir := fun h ↦ by
  simpa using congrArg projLineEquivOption h

@[simp] theorem yAxisDir_ne_slopeDir (α : ℝ) : yAxisDir ≠ slopeDir α :=
  (slopeDir_ne_yAxisDir α).symm

@[simp, grind =] theorem invSlopeDir_eq_yAxisDir_iff {β : ℝ} :
    invSlopeDir β = yAxisDir ↔ β = 0 := by rw [← invSlopeDir_zero, invSlopeDir_eq_iff]

@[simp] theorem invSlopeDir_ne_xAxisDir (β : ℝ) : invSlopeDir β ≠ xAxisDir := fun h ↦
  slopeDir_ne_yAxisDir β (by simpa using congrArg swapDir h)

@[simp] theorem xAxisDir_ne_invSlopeDir (β : ℝ) : xAxisDir ≠ invSlopeDir β :=
  (invSlopeDir_ne_xAxisDir β).symm

/-- Every point of `ℙ ℝ (ℝ × ℝ)` is either `slopeDir α` for a unique `α : ℝ` or `yAxisDir`. -/
theorem eq_slopeDir_or_yAxisDir (d : ℙ ℝ (ℝ × ℝ)) : (∃ α : ℝ, d = slopeDir α) ∨ d = yAxisDir :=
  Projectivization.ind (fun v hv ↦ if h1 : v.1 = 0 then Or.inr (mk_eq_yAxisDir hv h1) else
    Or.inl ⟨v.2 / v.1, mk_eq_slopeDir hv h1⟩) d

/-- Every point of `ℙ ℝ (ℝ × ℝ)` is either `invSlopeDir β` for a unique `β : ℝ` or `xAxisDir`. -/
theorem eq_invSlopeDir_or_xAxisDir (d : ℙ ℝ (ℝ × ℝ)) :
    (∃ β : ℝ, d = invSlopeDir β) ∨ d = xAxisDir := by
  rcases eq_slopeDir_or_yAxisDir (swapDir d) with ⟨β, hβ⟩ | hy
  · exact Or.inl ⟨β, by simpa [swapDir_slopeDir] using congrArg swapDir hβ⟩
  · exact Or.inr (by simpa [xAxisDir_def] using congrArg swapDir hy)

@[fun_prop] theorem continuous_slopeDir : Continuous slopeDir :=
  Projectivization.continuous_mk (continuous_const.prodMk continuous_id) (by simp)

@[fun_prop] theorem continuous_invSlopeDir : Continuous invSlopeDir :=
  Projectivization.continuous_mk (continuous_id.prodMk continuous_const) (by simp)

@[fun_prop] theorem continuous_swapDir : Continuous swapDir :=
  Projectivization.continuous_map (LinearEquiv.prodComm ℝ ℝ ℝ).injective continuous_swap

/-- Canonical direction vector: `(1, α)` for `slopeDir α`, `(0, 1)` for `yAxisDir`. -/
def dirVec (d : ℙ ℝ (ℝ × ℝ)) : ℝ × ℝ :=
  match projLineEquivOption d with | some α => (1, α) | none => (0, 1)

theorem dirVec_def (d : ℙ ℝ (ℝ × ℝ)) :
    dirVec d = match projLineEquivOption d with | some α => (1, α) | none => (0, 1) := rfl

@[simp, grind =] theorem dirVec_slopeDir (α : ℝ) : dirVec (slopeDir α) = (1, α) := by simp [dirVec]

@[simp, grind =] theorem dirVec_yAxisDir : dirVec yAxisDir = (0, 1) := by simp [dirVec]

@[simp, grind =] theorem dirVec_xAxisDir : dirVec xAxisDir = (1, 0) := dirVec_slopeDir 0

theorem dirVec_ne_zero (d : ℙ ℝ (ℝ × ℝ)) : dirVec d ≠ 0 := by
  rcases eq_slopeDir_or_yAxisDir d with ⟨α, rfl⟩ | rfl <;> simp

@[simp] theorem mk_dirVec (d : ℙ ℝ (ℝ × ℝ)) :
    Projectivization.mk ℝ (dirVec d) (dirVec_ne_zero d) = d := by
  rcases eq_slopeDir_or_yAxisDir d with ⟨α, rfl⟩ | rfl
  · simp_rw [dirVec_slopeDir]; rfl
  · simp_rw [dirVec_yAxisDir]; rfl

/-- The closed ray `{t • dirVec d | t ≥ 0}` in `ℝ × ℝ` generated by a direction `d`. -/
def dirRay (d : ℙ ℝ (ℝ × ℝ)) : Set (ℝ × ℝ) := {z | ∃ t : ℝ, 0 ≤ t ∧ z = t • dirVec d}

theorem dirRay_def (d : ℙ ℝ (ℝ × ℝ)) :
    dirRay d = {z | ∃ t : ℝ, 0 ≤ t ∧ z = t • dirVec d} := rfl

@[simp, grind =] theorem mem_dirRay_iff {d : ℙ ℝ (ℝ × ℝ)} {z : ℝ × ℝ} :
    z ∈ dirRay d ↔ ∃ t : ℝ, 0 ≤ t ∧ z = t • dirVec d := Iff.rfl

theorem smul_dirVec_mem_dirRay {d : ℙ ℝ (ℝ × ℝ)} {t : ℝ} (ht : 0 ≤ t) :
    t • dirVec d ∈ dirRay d := ⟨t, ht, rfl⟩

theorem zero_mem_dirRay (d : ℙ ℝ (ℝ × ℝ)) : (0 : ℝ × ℝ) ∈ dirRay d :=
  ⟨0, le_rfl, (zero_smul ℝ (dirVec d)).symm⟩

/-- Closed horizontal double cone `{(x, y) ∈ ℝ² | |y| ≤ c * |x|}`. -/
def horizDoubleCone (c : ℝ) : Set (ℝ × ℝ) := {z | |z.2| ≤ c * |z.1|}

/-- Closed vertical double cone `{(x, y) ∈ ℝ² | |x| ≤ c * |y|}`. -/
def vertDoubleCone (c : ℝ) : Set (ℝ × ℝ) := {z | |z.1| ≤ c * |z.2|}

theorem horizDoubleCone_def (c : ℝ) : horizDoubleCone c = {z | |z.2| ≤ c * |z.1|} := rfl

theorem vertDoubleCone_def (c : ℝ) : vertDoubleCone c = {z | |z.1| ≤ c * |z.2|} := rfl

@[simp, grind =] theorem mem_horizDoubleCone_iff {c : ℝ} {z : ℝ × ℝ} :
    z ∈ horizDoubleCone c ↔ |z.2| ≤ c * |z.1| := Iff.rfl

@[simp, grind =] theorem mem_vertDoubleCone_iff {c : ℝ} {z : ℝ × ℝ} :
    z ∈ vertDoubleCone c ↔ |z.1| ≤ c * |z.2| := Iff.rfl

theorem horizDoubleCone_mono {c₁ c₂ : ℝ} (h : c₁ ≤ c₂) : horizDoubleCone c₁ ⊆ horizDoubleCone c₂ :=
  fun _ hz ↦ hz.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))

theorem vertDoubleCone_mono {c₁ c₂ : ℝ} (h : c₁ ≤ c₂) : vertDoubleCone c₁ ⊆ vertDoubleCone c₂ :=
  fun _ hz ↦ hz.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))

@[simp] theorem image_swap_horizDoubleCone (c : ℝ) :
    Prod.swap '' horizDoubleCone c = vertDoubleCone c := by
  ext ⟨x, y⟩; exact ⟨by rintro ⟨⟨a, b⟩, hab, h⟩; cases h; exact hab, fun h ↦ ⟨(y, x), h, rfl⟩⟩

@[simp] theorem image_swap_vertDoubleCone (c : ℝ) :
    Prod.swap '' vertDoubleCone c = horizDoubleCone c := by
  rw [← image_swap_horizDoubleCone, ← Set.image_comp]; simp

theorem horizDoubleCone_union_vertDoubleCone_one :
    horizDoubleCone 1 ∪ vertDoubleCone 1 = Set.univ := by
  ext ⟨x, y⟩; simpa using le_total |y| |x|
end ProjectiveLine

/-! ### Part 2: Asymptotic directions, calculus, and compactness -/

section AsymptoticDirections
variable {A B : Set (ℝ × ℝ)} {α β c : ℝ}

/-- Projective asymptotic direction set of `A : Set (ℝ × ℝ)`: `slopeDir α` lies in it iff some
`(p m, q m) ∈ A` has `|p m| → ∞` and `q m / p m → α`; `yAxisDir` lies in it iff some
`(p m, q m) ∈ A` has `|q m| → ∞` and `p m / q m → 0`. -/
def asymptoticDirections (A : Set (ℝ × ℝ)) : Set (ℙ ℝ (ℝ × ℝ)) :=
  {d | match projLineEquivOption d with
    | some α => ∃ p q : ℕ → ℝ, (∀ m, (p m, q m) ∈ A) ∧
        Tendsto (fun m ↦ |p m|) atTop atTop ∧ Tendsto (fun m ↦ q m / p m) atTop (𝓝 α)
    | none => ∃ p q : ℕ → ℝ, (∀ m, (p m, q m) ∈ A) ∧
        Tendsto (fun m ↦ |q m|) atTop atTop ∧ Tendsto (fun m ↦ p m / q m) atTop (𝓝 0)}

theorem asymptoticDirections_def (A : Set (ℝ × ℝ)) :
    asymptoticDirections A = {d | match projLineEquivOption d with
      | some α => ∃ p q : ℕ → ℝ, (∀ m, (p m, q m) ∈ A) ∧
          Tendsto (fun m ↦ |p m|) atTop atTop ∧ Tendsto (fun m ↦ q m / p m) atTop (𝓝 α)
      | none => ∃ p q : ℕ → ℝ, (∀ m, (p m, q m) ∈ A) ∧
          Tendsto (fun m ↦ |q m|) atTop atTop ∧ Tendsto (fun m ↦ p m / q m) atTop (𝓝 0)} := rfl

@[simp, grind =] theorem slopeDir_mem_asymptoticDirections_iff :
    slopeDir α ∈ asymptoticDirections A ↔ ∃ p q : ℕ → ℝ, (∀ m, (p m, q m) ∈ A) ∧
      Tendsto (fun m ↦ |p m|) atTop atTop ∧ Tendsto (fun m ↦ q m / p m) atTop (𝓝 α) := by
  simp [asymptoticDirections]

@[simp, grind =] theorem yAxisDir_mem_asymptoticDirections_iff :
    yAxisDir ∈ asymptoticDirections A ↔ ∃ p q : ℕ → ℝ, (∀ m, (p m, q m) ∈ A) ∧
      Tendsto (fun m ↦ |q m|) atTop atTop ∧ Tendsto (fun m ↦ p m / q m) atTop (𝓝 0) := by
  simp [asymptoticDirections]

private lemma tendsto_abs_and_inv_div_of_ne_zero {u v : ℕ → ℝ} {γ : ℝ} (hγ : γ ≠ 0)
    (hu : Tendsto (fun m ↦ |u m|) atTop atTop) (hdiv : Tendsto (fun m ↦ v m / u m) atTop (𝓝 γ)) :
    Tendsto (fun m ↦ |v m|) atTop atTop ∧ Tendsto (fun m ↦ u m / v m) atTop (𝓝 γ⁻¹) := by
  refine ⟨?_, by simpa [inv_div] using hdiv.inv₀ hγ⟩
  have hlo := hdiv.abs.eventually (Ici_mem_nhds (half_lt_self (abs_pos.mpr hγ)))
  refine tendsto_atTop_mono' atTop ?_ (hu.const_mul_atTop (half_pos (abs_pos.mpr hγ)))
  filter_upwards [hlo, hu.eventually (Ioi_mem_atTop 0)] with m hm hu0
  rwa [abs_div, le_div_iff₀ hu0] at hm

/-- Three-way equivalence for nonzero finite asymptotic slopes `α ≠ 0`. -/
theorem slopeDir_ne_zero_mem_asymptoticDirections_tfae (A : Set (ℝ × ℝ)) {α : ℝ} (hα : α ≠ 0) :
    List.TFAE
      [ slopeDir α ∈ asymptoticDirections A,
        ∃ p q : ℕ → ℝ, (∀ m, (p m, q m) ∈ A) ∧ Tendsto (fun m ↦ |p m|) atTop atTop ∧
          Tendsto (fun m ↦ |q m|) atTop atTop ∧ Tendsto (fun m ↦ q m / p m) atTop (𝓝 α),
        ∃ p q : ℕ → ℝ, (∀ m, (p m, q m) ∈ A) ∧
          Tendsto (fun m ↦ |q m|) atTop atTop ∧ Tendsto (fun m ↦ p m / q m) atTop (𝓝 α⁻¹) ] := by
  tfae_have 1 → 2 := by
    rw [slopeDir_mem_asymptoticDirections_iff]; rintro ⟨p, q, hm, hp, hd⟩
    exact ⟨p, q, hm, hp, (tendsto_abs_and_inv_div_of_ne_zero hα hp hd).1, hd⟩
  tfae_have 2 → 3 := fun ⟨p, q, hm, hp, hq, hd⟩ ↦
    ⟨p, q, hm, hq, (tendsto_abs_and_inv_div_of_ne_zero hα hp hd).2⟩
  tfae_have 3 → 1 := by
    rw [slopeDir_mem_asymptoticDirections_iff]; rintro ⟨p, q, hm, hq, hd⟩
    have ⟨hp, hd'⟩ := tendsto_abs_and_inv_div_of_ne_zero (inv_ne_zero hα) hq hd
    exact ⟨p, q, hm, hp, by simpa [inv_inv] using hd'⟩
  tfae_finish

@[simp, grind =] theorem invSlopeDir_mem_asymptoticDirections_iff :
    invSlopeDir β ∈ asymptoticDirections A ↔ ∃ p q : ℕ → ℝ, (∀ m, (p m, q m) ∈ A) ∧
      Tendsto (fun m ↦ |q m|) atTop atTop ∧ Tendsto (fun m ↦ p m / q m) atTop (𝓝 β) := by
  by_cases hβ : β = 0
  · subst hβ; simp
  · rw [invSlopeDir_eq_slopeDir_inv hβ]
    have ht := (slopeDir_ne_zero_mem_asymptoticDirections_tfae A (inv_ne_zero hβ)).out 1 3
    rwa [inv_inv] at ht

theorem asymptoticDirections_mono (h : A ⊆ B) :
    asymptoticDirections A ⊆ asymptoticDirections B := fun d hd ↦ by
  rcases eq_slopeDir_or_yAxisDir d with ⟨α, rfl⟩ | rfl
  · rcases slopeDir_mem_asymptoticDirections_iff.mp hd with ⟨p, q, hm, hp, hd⟩
    exact slopeDir_mem_asymptoticDirections_iff.mpr ⟨p, q, fun m ↦ h (hm m), hp, hd⟩
  · rcases yAxisDir_mem_asymptoticDirections_iff.mp hd with ⟨p, q, hm, hq, hd⟩
    exact yAxisDir_mem_asymptoticDirections_iff.mpr ⟨p, q, fun m ↦ h (hm m), hq, hd⟩

@[simp] theorem asymptoticDirections_empty : asymptoticDirections ∅ = ∅ := by
  ext d; rcases eq_slopeDir_or_yAxisDir d with ⟨α, rfl⟩ | rfl <;> simp

private lemma union_subseq {p q : ℕ → ℝ} (h : ∀ m, (p m, q m) ∈ A ∪ B) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, (p (φ m), q (φ m)) ∈ A) ∨
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, (p (φ m), q (φ m)) ∈ B) := by
  by_cases hA : ∃ᶠ m in atTop, (p m, q m) ∈ A
  · exact Or.inl (extraction_of_frequently_atTop hA)
  · exact Or.inr <| extraction_of_frequently_atTop <| Eventually.frequently <|
      (Filter.not_frequently.mp hA).mono fun m hm ↦ (h m).resolve_left hm

/-- Asymptotic directions distribute over binary union. -/
@[simp] theorem asymptoticDirections_union (A B : Set (ℝ × ℝ)) :
    asymptoticDirections (A ∪ B) = asymptoticDirections A ∪ asymptoticDirections B := by
  refine subset_antisymm ?_ (union_subset (asymptoticDirections_mono subset_union_left)
    (asymptoticDirections_mono subset_union_right))
  intro d hd; rcases eq_slopeDir_or_yAxisDir d with ⟨α, rfl⟩ | rfl
  · rcases slopeDir_mem_asymptoticDirections_iff.mp hd with ⟨p, q, hm, hp, hd⟩
    rcases union_subseq hm with ⟨φ, hφ, hS⟩ | ⟨φ, hφ, hS⟩ <;>
      [left; right] <;> exact slopeDir_mem_asymptoticDirections_iff.mpr
        ⟨p ∘ φ, q ∘ φ, hS, hp.comp hφ.tendsto_atTop, hd.comp hφ.tendsto_atTop⟩
  · rcases yAxisDir_mem_asymptoticDirections_iff.mp hd with ⟨p, q, hm, hq, hd⟩
    rcases union_subseq hm with ⟨φ, hφ, hS⟩ | ⟨φ, hφ, hS⟩ <;>
      [left; right] <;> exact yAxisDir_mem_asymptoticDirections_iff.mpr
        ⟨p ∘ φ, q ∘ φ, hS, hq.comp hφ.tendsto_atTop, hd.comp hφ.tendsto_atTop⟩

/-- Coordinate-swap equivariance of asymptotic directions. -/
@[simp] theorem asymptoticDirections_image_swap (A : Set (ℝ × ℝ)) :
    asymptoticDirections (Prod.swap '' A) = swapDir '' asymptoticDirections A := by
  have hmem : ∀ {x y : ℝ}, (x, y) ∈ Prod.swap '' A ↔ (y, x) ∈ A := fun {x y} ↦
    ⟨by rintro ⟨⟨a, b⟩, hab, h⟩; cases h; exact hab, fun h ↦ ⟨(y, x), h, rfl⟩⟩
  ext d
  rw [show d ∈ swapDir '' asymptoticDirections A ↔ swapDir d ∈ asymptoticDirections A from
    ⟨by rintro ⟨e, he, rfl⟩; simpa using he, fun hd ↦ ⟨swapDir d, hd, swapDir_swapDir d⟩⟩]
  rcases eq_slopeDir_or_yAxisDir d with ⟨α, rfl⟩ | rfl <;>
    simp only [swapDir_slopeDir, swapDir_yAxisDir, slopeDir_mem_asymptoticDirections_iff,
      yAxisDir_mem_asymptoticDirections_iff, invSlopeDir_mem_asymptoticDirections_iff] <;>
    exact ⟨fun ⟨p, q, hm, h1, h2⟩ ↦ ⟨q, p, fun m ↦ hmem.mp (hm m), h1, h2⟩,
      fun ⟨p, q, hm, h1, h2⟩ ↦ ⟨q, p, fun m ↦ hmem.mpr (hm m), h1, h2⟩⟩

/-- A bounded planar set has no asymptotic directions. -/
theorem asymptoticDirections_eq_empty_of_isBounded (hB : Bornology.IsBounded B) :
    asymptoticDirections B = ∅ := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hB
  have hn : ∀ {u : ℕ → ℝ}, (∀ m, |u m| ≤ C) → ¬ Tendsto (fun m ↦ |u m|) atTop atTop :=
    fun hle hu ↦ by obtain ⟨m, hm⟩ := (tendsto_atTop.mp hu (C + 1)).exists; linarith [hle m]
  ext d; simp only [mem_empty_iff_false, iff_false]
  rcases eq_slopeDir_or_yAxisDir d with ⟨α, rfl⟩ | rfl
  · rw [slopeDir_mem_asymptoticDirections_iff]; rintro ⟨p, q, hm, hp, -⟩
    exact hn (fun m ↦ by simpa [Real.norm_eq_abs] using (norm_fst_le _).trans (hC _ (hm m))) hp
  · rw [yAxisDir_mem_asymptoticDirections_iff]; rintro ⟨p, q, hm, hq, -⟩
    exact hn (fun m ↦ by simpa [Real.norm_eq_abs] using (norm_snd_le _).trans (hC _ (hm m))) hq

/-- Removing a bounded subset preserves asymptotic directions. -/
theorem asymptoticDirections_diff_of_isBounded (hB : Bornology.IsBounded B) :
    asymptoticDirections (A \ B) = asymptoticDirections A := by
  refine subset_antisymm (asymptoticDirections_mono Set.sdiff_subset) ?_
  have hmono := asymptoticDirections_mono (Set.subset_sdiff_union A B)
  rwa [asymptoticDirections_union, asymptoticDirections_eq_empty_of_isBounded hB,
    union_empty] at hmono

private lemma asymptoticDirections_dirRay_slopeDir (α : ℝ) :
    asymptoticDirections (dirRay (slopeDir α)) = {slopeDir α} := by
  have hsnd : ∀ {x y : ℝ}, (x, y) ∈ dirRay (slopeDir α) → y = x * α := by
    rintro x y ⟨t, -, ht⟩
    obtain ⟨rfl, rfl⟩ : x = t ∧ y = t * α := by simpa [Prod.ext_iff] using ht
    rfl
  ext e; refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · rcases eq_slopeDir_or_yAxisDir e with ⟨β, rfl⟩ | rfl
    · rcases slopeDir_mem_asymptoticDirections_iff.mp he with ⟨p, q, hm, hp, hdiv⟩
      have hc : ∀ᶠ m in atTop, q m / p m = α := (hp.eventually (Ioi_mem_atTop 0)).mono fun m h ↦ by
        rw [hsnd (hm m), mul_div_cancel_left₀ α (abs_pos.mp h)]
      simp [tendsto_nhds_unique hdiv (tendsto_const_nhds.congr' (hc.mono fun _ h ↦ h.symm))]
    · exfalso; rcases yAxisDir_mem_asymptoticDirections_iff.mp he with ⟨p, q, hm, hq, hdiv⟩
      obtain ⟨m₀, hm₀⟩ := (hq.eventually (Ioi_mem_atTop 0)).exists
      have hα0 : α ≠ 0 := fun h0 ↦ by simp [hsnd (hm m₀), h0] at hm₀
      have hc : ∀ᶠ m in atTop, p m / q m = α⁻¹ :=
        (hq.eventually (Ioi_mem_atTop 0)).mono fun m h ↦ by
          have hq_eq := hsnd (hm m)
          rw [hq_eq, div_mul_eq_div_div, div_self (fun h0 ↦ by simp [hq_eq, h0] at h), one_div]
      exact inv_ne_zero hα0 (tendsto_nhds_unique hdiv
        (tendsto_const_nhds.congr' (hc.mono fun _ h ↦ h.symm))).symm
  · rcases he with rfl; rw [slopeDir_mem_asymptoticDirections_iff]
    exact ⟨fun m ↦ (m : ℝ) + 1, fun m ↦ ((m : ℝ) + 1) * α,
      fun m ↦ ⟨(m : ℝ) + 1, by positivity, by ext <;> simp⟩,
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).congr fun _ ↦
        (abs_of_pos (by positivity)).symm,
      tendsto_const_nhds.congr fun _ ↦ (mul_div_cancel_left₀ α (by positivity)).symm⟩

/-- The closed ray `dirRay d` has unique asymptotic direction `d`. -/
@[simp] theorem asymptoticDirections_dirRay (d : ℙ ℝ (ℝ × ℝ)) :
    asymptoticDirections (dirRay d) = {d} := by
  rcases eq_slopeDir_or_yAxisDir d with ⟨α, rfl⟩ | rfl
  · exact asymptoticDirections_dirRay_slopeDir α
  · have hswap : dirRay yAxisDir = Prod.swap '' dirRay (slopeDir 0) := by
      ext ⟨x, y⟩; simp only [mem_dirRay_iff, dirVec_yAxisDir, dirVec_slopeDir, mem_image,
        Prod.exists, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.swap_prod_mk, Prod.mk.injEq]
      exact ⟨fun ⟨t, ht, hx, hy⟩ ↦ ⟨t, 0, ⟨t, ht, rfl, rfl⟩, hx.symm, hy.symm⟩,
        fun ⟨_, _, ⟨t, ht, rfl, rfl⟩, hx, hy⟩ ↦ ⟨t, ht, hx.symm, hy.symm⟩⟩
    rw [hswap, asymptoticDirections_image_swap, asymptoticDirections_dirRay_slopeDir]; simp

/-- Bolzano–Weierstrass in a closed horizontal double cone: if `A ∩ horizDoubleCone c` is
unbounded, it admits an asymptotic direction `slopeDir α` with `α ∈ [-c, c]`. -/
theorem exists_mem_asymptoticDirections_horizDoubleCone
    (hU : ¬ Bornology.IsBounded (A ∩ horizDoubleCone c)) :
    ∃ α ∈ Set.Icc (-c) c, slopeDir α ∈ asymptoticDirections (A ∩ horizDoubleCone c) := by
  let M : ℝ := max 1 c
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 c)
  have hex : ∀ m : ℕ, ∃ z ∈ A ∩ horizDoubleCone c, ((m : ℝ) + 1) * M < ‖z‖ := fun m ↦ by
    by_contra h; push Not at h; exact hU (isBounded_iff_forall_norm_le.mpr ⟨_, h⟩)
  choose z hz_mem hz_norm using hex
  have hx_gt : ∀ m : ℕ, (m : ℝ) + 1 < |(z m).1| := fun m ↦ lt_of_mul_lt_mul_left (by
    rw [mul_comm]; refine (hz_norm m).trans_le ?_
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 c) (abs_nonneg _))
      (((hz_mem m).2 : |(z m).2| ≤ c * |(z m).1|).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 c) (abs_nonneg _)))) hM.le
  obtain ⟨α, hα, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq
    (x := fun m ↦ (z m).2 / (z m).1) fun m ↦ abs_le.mp <| by
      rw [abs_div, div_le_iff₀ (lt_trans (by positivity) (hx_gt m))]; exact (hz_mem m).2
  exact ⟨α, hα, slopeDir_mem_asymptoticDirections_iff.mpr
    ⟨fun m ↦ (z (φ m)).1, fun m ↦ (z (φ m)).2, fun m ↦ hz_mem (φ m),
      (tendsto_atTop_mono (fun m ↦ (hx_gt m).le)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hφ.tendsto_atTop, hlim⟩⟩

/-- Bolzano–Weierstrass in a closed vertical double cone: if `A ∩ vertDoubleCone c` is unbounded,
it admits an asymptotic direction `invSlopeDir β` with `β ∈ [-c, c]`. -/
theorem exists_mem_asymptoticDirections_vertDoubleCone
    (hU : ¬ Bornology.IsBounded (A ∩ vertDoubleCone c)) :
    ∃ β ∈ Set.Icc (-c) c, invSlopeDir β ∈ asymptoticDirections (A ∩ vertDoubleCone c) := by
  have heq : Prod.swap '' (Prod.swap '' A ∩ horizDoubleCone c) = A ∩ vertDoubleCone c := by
    rw [Set.image_inter Prod.swap_injective, ← Set.image_comp]; simp
  have hU' : ¬ Bornology.IsBounded (Prod.swap '' A ∩ horizDoubleCone c) := fun hB ↦ hU <| by
    rw [← heq]; obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hB
    exact isBounded_iff_forall_norm_le.mpr ⟨C, by
      rintro _ ⟨w, hw, rfl⟩; simpa [Prod.norm_def, max_comm] using hC w hw⟩
  obtain ⟨β, hβ, hdir⟩ := exists_mem_asymptoticDirections_horizDoubleCone hU'
  exact ⟨β, hβ, by rw [← heq, asymptoticDirections_image_swap]; exact ⟨slopeDir β, hdir, rfl⟩⟩

/-- A planar set `A ⊆ ℝ × ℝ` is bounded if and only if it has no asymptotic directions. -/
theorem asymptoticDirections_eq_empty_iff_isBounded (A : Set (ℝ × ℝ)) :
    asymptoticDirections A = ∅ ↔ Bornology.IsBounded A := by
  refine ⟨fun h ↦ ?_, asymptoticDirections_eq_empty_of_isBounded⟩; by_contra hU
  have hunion : A = (A ∩ horizDoubleCone 1) ∪ (A ∩ vertDoubleCone 1) := by
    rw [← Set.inter_union_distrib_left, horizDoubleCone_union_vertDoubleCone_one, Set.inter_univ]
  by_cases hH : Bornology.IsBounded (A ∩ horizDoubleCone 1)
  · obtain ⟨β, -, hβ⟩ := exists_mem_asymptoticDirections_vertDoubleCone
      (fun hV ↦ hU (hunion ▸ hH.union hV))
    exact Set.notMem_empty _ (h ▸ asymptoticDirections_mono inter_subset_left hβ)
  · obtain ⟨α, -, hα⟩ := exists_mem_asymptoticDirections_horizDoubleCone hH
    exact Set.notMem_empty _ (h ▸ asymptoticDirections_mono inter_subset_left hα)

/-- If two planar sets have disjoint asymptotic direction sets, their intersection is bounded. -/
theorem isBounded_inter_of_disjoint_asymptoticDirections
    (h : Disjoint (asymptoticDirections A) (asymptoticDirections B)) :
    Bornology.IsBounded (A ∩ B) := by
  rw [← asymptoticDirections_eq_empty_iff_isBounded]; ext d
  exact ⟨fun hd ↦ Set.disjoint_left.mp h (asymptoticDirections_mono inter_subset_left hd)
    (asymptoticDirections_mono inter_subset_right hd), False.elim⟩

/-- If two planar sets have disjoint asymptotic direction sets, their intersection lies inside a
closed Euclidean disk `{x² + y² ≤ R²}` of positive radius `R`. -/
theorem exists_radius_sq_le_of_disjoint_asymptoticDirections
    (h : Disjoint (asymptoticDirections A) (asymptoticDirections B)) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ A ∩ B, z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_inter_of_disjoint_asymptoticDirections h)
  let M : ℝ := max C 0; refine ⟨2 * M + 1, by positivity, fun z hz ↦ ?_⟩
  have hzM : ‖z‖ ≤ M := (hC z hz).trans (le_max_left C 0)
  have h1 : |z.1| ≤ M := by simpa [Real.norm_eq_abs] using (norm_fst_le z).trans hzM
  have h2 : |z.2| ≤ M := by simpa [Real.norm_eq_abs] using (norm_snd_le z).trans hzM
  nlinarith [abs_le.mp h1, abs_le.mp h2, le_max_right C 0]
end AsymptoticDirections

/-! ### Part 3: Total-degree bound for real plane algebraic curves -/

section PlaneCurves
/-- Evaluation of a bivariate real polynomial `P : MvPolynomial (Fin 2) ℝ` at `z : ℝ × ℝ`. -/
def planeEval (P : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) : ℝ := MvPolynomial.eval ![z.1, z.2] P

/-- Zero locus `{(x, y) ∈ ℝ² | P(x, y) = 0}` of a bivariate real polynomial `P`. -/
def planeZeroLocus (P : MvPolynomial (Fin 2) ℝ) : Set (ℝ × ℝ) := {z | planeEval P z = 0}

section PlaneEvalAPI
variable (P Q : MvPolynomial (Fin 2) ℝ)
theorem planeEval_def (z : ℝ × ℝ) : planeEval P z = MvPolynomial.eval ![z.1, z.2] P := rfl

theorem planeZeroLocus_def : planeZeroLocus P = {z | planeEval P z = 0} := rfl

@[simp, grind =] theorem mem_planeZeroLocus_iff {P : MvPolynomial (Fin 2) ℝ} {z : ℝ × ℝ} :
    z ∈ planeZeroLocus P ↔ planeEval P z = 0 := Iff.rfl

@[simp] theorem planeEval_zero (z) : planeEval 0 z = 0 := map_zero _

@[simp] theorem planeEval_one (z) : planeEval 1 z = 1 := map_one _

@[simp] theorem planeEval_C (r) (z) : planeEval (MvPolynomial.C r) z = r := MvPolynomial.eval_C _

@[simp] theorem planeEval_X_zero (z) : planeEval (MvPolynomial.X 0) z = z.1 := by simp [planeEval]

@[simp] theorem planeEval_X_one (z) : planeEval (MvPolynomial.X 1) z = z.2 := by simp [planeEval]

@[simp] theorem planeEval_add (z) : planeEval (P + Q) z = planeEval P z + planeEval Q z :=
  map_add _ P Q

@[simp] theorem planeEval_sub (z) : planeEval (P - Q) z = planeEval P z - planeEval Q z :=
  map_sub _ P Q

@[simp] theorem planeEval_neg (z) : planeEval (-P) z = -planeEval P z := map_neg _ P

@[simp] theorem planeEval_mul (z) : planeEval (P * Q) z = planeEval P z * planeEval Q z :=
  map_mul _ P Q

@[simp] theorem planeEval_pow (n : ℕ) (z) : planeEval (P ^ n) z = planeEval P z ^ n := map_pow _ P n

@[simp] theorem planeEval_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℝ) (z) :
    planeEval (∑ i ∈ s, f i) z = ∑ i ∈ s, planeEval (f i) z := map_sum _ f s

theorem planeEval_smul_of_isHomogeneous {P : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hP : P.IsHomogeneous d) (t : ℝ) (z : ℝ × ℝ) :
    planeEval P (t • z) = t ^ d * planeEval P z := by
  have hvec : ![t * z.1, t * z.2] = t • ![z.1, z.2] := by ext i; fin_cases i <;> simp
  change MvPolynomial.eval ![t * z.1, t * z.2] P = t ^ d * MvPolynomial.eval ![z.1, z.2] P
  rw [hvec, hP.eval_smul]

@[fun_prop] theorem continuous_planeEval : Continuous (planeEval P) :=
  (MvPolynomial.continuous_eval P).comp <| continuous_pi fun i ↦ by
    fin_cases i; exacts [continuous_fst, continuous_snd]
end PlaneEvalAPI

private lemma eval_topHomog_eq_zero_of_tendsto_smul (P : MvPolynomial (Fin 2) ℝ)
    {u : ℕ → ℝ} {v : ℕ → ℝ × ℝ} {v₀ : ℝ × ℝ}
    (hu : Tendsto (fun m ↦ |u m|) atTop atTop) (hv : Tendsto v atTop (𝓝 v₀))
    (hzero : ∀ᶠ m in atTop, planeEval P (u m • v m) = 0) :
    planeEval (P.homogeneousComponent P.totalDegree) v₀ = 0 := by
  set d := P.totalDegree
  have hinv : Tendsto (fun m ↦ (u m)⁻¹) atTop (𝓝 0) := (tendsto_zero_iff_abs_tendsto_zero _).mpr
    ((tendsto_inv_atTop_zero.comp hu).congr fun m ↦ (abs_inv (u m)).symm)
  have hsum : Tendsto (fun m ↦ ∑ i ∈ Finset.range (d + 1),
      (u m)⁻¹ ^ (d - i) * planeEval (P.homogeneousComponent i) (v m)) atTop
      (𝓝 (planeEval (P.homogeneousComponent d) v₀)) := by
    rw [show planeEval (P.homogeneousComponent d) v₀ = ∑ i ∈ Finset.range (d + 1),
      if i = d then planeEval (P.homogeneousComponent d) v₀ else 0 by simp]
    refine tendsto_finsetSum _ fun i hi ↦ ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hev : Tendsto (fun m ↦ planeEval (P.homogeneousComponent i) (v m)) atTop
        (𝓝 (planeEval (P.homogeneousComponent i) v₀)) :=
      (continuous_planeEval _).continuousAt.tendsto.comp hv
    by_cases hid : i = d
    · subst hid; simpa using hev
    · simpa [hid, zero_pow (Nat.sub_pos_of_lt (lt_of_le_of_ne hi_le hid)).ne'] using
        (hinv.pow (d - i)).mul hev
  refine tendsto_nhds_unique hsum (tendsto_const_nhds.congr' ?_)
  filter_upwards [hzero, hu.eventually (Ioi_mem_atTop 0)] with m hzm hum
  have hmul : ((u m) ^ d)⁻¹ * planeEval P (u m • v m) = 0 := by rw [hzm, mul_zero]
  conv_lhs at hmul => rw [← MvPolynomial.sum_homogeneousComponent (φ := P), planeEval_sum]
  rw [Finset.mul_sum] at hmul
  refine (Eq.trans (Finset.sum_congr rfl fun i hi ↦ ?_) hmul).symm
  rw [planeEval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous i P),
    ← mul_assoc]; congr 1
  rw [inv_pow]; field_simp [abs_pos.mp hum]
  rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

private def dehomogSlice : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval ![1, Polynomial.X]

private lemma dehomogSlice_eval (H : MvPolynomial (Fin 2) ℝ) (α : ℝ) :
    (dehomogSlice H).eval α = planeEval H (1, α) :=
  RingHom.congr_fun (show (Polynomial.evalRingHom α).comp dehomogSlice.toRingHom =
    MvPolynomial.eval ![1, α] from MvPolynomial.ringHom_ext (fun _ ↦ by simp [dehomogSlice])
      (fun i ↦ by fin_cases i <;> simp [dehomogSlice])) H

private lemma fin2_deg_eq {H : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hH : H.IsHomogeneous d)
    {s : Fin 2 →₀ ℕ} (hs : s ∈ H.support) : s 0 + s 1 = d := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
    hH (MvPolynomial.mem_support_iff.mp hs)

private lemma sum_ite_coeff (H : MvPolynomial (Fin 2) ℝ) (s₀ : Fin 2 →₀ ℕ) :
    (∑ s ∈ H.support, if s = s₀ then H.coeff s else 0) = H.coeff s₀ := by
  rw [Finset.sum_ite_eq']; split_ifs with h
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp h).symm

private lemma coeff_dehomogSlice_of_isHomogeneous {H : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hH : H.IsHomogeneous d) (k : ℕ) : (dehomogSlice H).coeff k =
      if k ≤ d then H.coeff (Finsupp.single 0 (d - k) + Finsupp.single 1 k) else 0 := by
  conv_lhs => rw [H.as_sum, map_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_congr rfl (fun s _ ↦ by
    rw [show dehomogSlice (MvPolynomial.monomial s (H.coeff s)) =
      Polynomial.monomial (s 1) (H.coeff s) by
        rw [dehomogSlice, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
          Fin.prod_univ_two]; simp [Polynomial.C_mul_X_pow_eq_monomial],
      Polynomial.coeff_monomial, Finsupp.single_apply])]
  split_ifs with hkd
  · let s₀ : Fin 2 →₀ ℕ := Finsupp.single 0 (d - k) + Finsupp.single 1 k
    rw [← sum_ite_coeff H s₀]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hdeg := fin2_deg_eq hH hs
    simp [show s 1 = k ↔ s = s₀ from ⟨fun h1 ↦ by
      ext i; fin_cases i <;> simp [s₀, h1]; omega, fun h ↦ by simp [h, s₀]⟩]
  · exact Finset.sum_eq_zero fun s hs ↦ by
      have := fin2_deg_eq hH hs; simp [show s 1 ≠ k by omega]

private lemma dehomogSlice_ne_zero {H : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hH : H.IsHomogeneous d) (h0 : H ≠ 0) : dehomogSlice H ≠ 0 := by
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr h0
  have hdeg := fin2_deg_eq hH hs
  intro hq; have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff (s 1)) hq
  rw [coeff_dehomogSlice_of_isHomogeneous hH] at hc
  simp only [show s 1 ≤ d by omega, ↓reduceIte, Polynomial.coeff_zero] at hc
  exact MvPolynomial.mem_support_iff.mp hs <|
    (show Finsupp.single 0 (d - s 1) + Finsupp.single 1 (s 1) = s by
      ext i; fin_cases i <;> simp; omega) ▸ hc

private lemma natDegree_dehomogSlice_le {H : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hH : H.IsHomogeneous d) : (dehomogSlice H).natDegree ≤ d :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_dehomogSlice_of_isHomogeneous hH]; simp [not_le.mpr hk]

private lemma planeEval_zero_one_eq_coeff {H : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hH : H.IsHomogeneous d) : planeEval H (0, 1) = (dehomogSlice H).coeff d := by
  rw [coeff_dehomogSlice_of_isHomogeneous hH]
  simp only [le_refl, ↓reduceIte, Nat.sub_self, Finsupp.single_zero, zero_add]
  conv_lhs => rw [H.as_sum, planeEval_sum]
  rw [← sum_ite_coeff H (Finsupp.single 1 d)]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg := fin2_deg_eq hH hs
  rw [planeEval, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  by_cases h0 : s 0 = 0
  · rw [h0, pow_zero, mul_one]
    simp [show s = Finsupp.single 1 d by ext i; fin_cases i <;> simp [h0]; omega]
  · rw [zero_pow h0, mul_zero]; simp [show s ≠ Finsupp.single 1 d from fun h ↦ h0 (by simp [h])]

section DegreeBounds
variable {P : MvPolynomial (Fin 2) ℝ} {A B : Set (ℝ × ℝ)}
/-- Every finite asymptotic slope `α` of `A` lying in `planeZeroLocus P` outside a bounded set `B`
is a root of the top homogeneous component of `P` at `(1, α)`. -/
theorem eval_topHomog_slope_eq_zero (hB : Bornology.IsBounded B) (hsub : A \ B ⊆ planeZeroLocus P)
    {α : ℝ} (hα : slopeDir α ∈ asymptoticDirections A) :
    planeEval (P.homogeneousComponent P.totalDegree) (1, α) = 0 := by
  rw [← asymptoticDirections_diff_of_isBounded hB, slopeDir_mem_asymptoticDirections_iff] at hα
  rcases hα with ⟨p, q, hmem, hp, hdiv⟩
  refine eval_topHomog_eq_zero_of_tendsto_smul P hp (tendsto_const_nhds.prodMk_nhds hdiv) ?_
  filter_upwards [hp.eventually (Ioi_mem_atTop 0)] with m hm
  rw [show p m • ((1 : ℝ), q m / p m) = (p m, q m) by
    ext <;> simp [mul_div_cancel₀ _ (abs_pos.mp hm)]]; exact hsub (hmem m)

/-- If `yAxisDir` is an asymptotic direction of `A` lying in `planeZeroLocus P` outside a bounded
set `B`, then the top homogeneous component of `P` vanishes at `(0, 1)`. -/
theorem eval_topHomog_yAxis_eq_zero (hB : Bornology.IsBounded B) (hsub : A \ B ⊆ planeZeroLocus P)
    (hy : yAxisDir ∈ asymptoticDirections A) :
    planeEval (P.homogeneousComponent P.totalDegree) (0, 1) = 0 := by
  rw [← asymptoticDirections_diff_of_isBounded hB, yAxisDir_mem_asymptoticDirections_iff] at hy
  rcases hy with ⟨p, q, hmem, hq, hdiv⟩
  refine eval_topHomog_eq_zero_of_tendsto_smul P hq (hdiv.prodMk_nhds tendsto_const_nhds) ?_
  filter_upwards [hq.eventually (Ioi_mem_atTop 0)] with m hm
  rw [show q m • (p m / q m, (1 : ℝ)) = (p m, q m) by
    ext <;> simp [mul_div_cancel₀ _ (abs_pos.mp hm)]]; exact hsub (hmem m)

private lemma slopeSet_finite_and_ncard_le (hP : P ≠ 0) (hB : Bornology.IsBounded B)
    (hsub : A \ B ⊆ planeZeroLocus P) : {α | slopeDir α ∈ asymptoticDirections A}.Finite ∧
      {α | slopeDir α ∈ asymptoticDirections A}.ncard ≤
        (dehomogSlice (P.homogeneousComponent P.totalDegree)).natDegree := by
  let H := P.homogeneousComponent P.totalDegree
  have hq_ne : dehomogSlice H ≠ 0 := dehomogSlice_ne_zero
    (MvPolynomial.homogeneousComponent_isHomogeneous P.totalDegree P)
    (MvPolynomial.homogeneousComponent_totalDegree_ne_zero P hP)
  have hS_sub : {α | slopeDir α ∈ asymptoticDirections A} ⊆
      ((dehomogSlice H).roots.toFinset : Set ℝ) := fun α hα ↦ by
    simp [Polynomial.mem_roots hq_ne, dehomogSlice_eval, H,
      eval_topHomog_slope_eq_zero hB hsub hα]
  refine ⟨(Finset.finite_toSet _).subset hS_sub,
    (Set.ncard_le_ncard hS_sub (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]; exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)

/-- For a nonzero bivariate polynomial `P`, if `A \ B ⊆ planeZeroLocus P` with `B` bounded, then
`asymptoticDirections A` is finite. -/
theorem finite_asymptoticDirections_of_subset_planeZeroLocus (hP : P ≠ 0)
    (hB : Bornology.IsBounded B) (hsub : A \ B ⊆ planeZeroLocus P) :
    (asymptoticDirections A).Finite :=
  (((slopeSet_finite_and_ncard_le hP hB hsub).1.image slopeDir).insert yAxisDir).subset fun d hd ↦
    by rcases eq_slopeDir_or_yAxisDir d with ⟨α, rfl⟩ | rfl
       · exact Or.inr ⟨α, hd, rfl⟩
       · exact Or.inl rfl

/-- **Total-degree bound on asymptotic directions**: for any nonzero `P : MvPolynomial (Fin 2) ℝ`
and `A, B ⊆ ℝ × ℝ` with `B` bounded and `A \ B ⊆ planeZeroLocus P`, the number of asymptotic
directions of `A` is at most `P.totalDegree`. -/
theorem ncard_asymptoticDirections_le_totalDegree (hP : P ≠ 0) (hB : Bornology.IsBounded B)
    (hsub : A \ B ⊆ planeZeroLocus P) : (asymptoticDirections A).ncard ≤ P.totalDegree := by
  set S := {α | slopeDir α ∈ asymptoticDirections A}
  have hH_hom := MvPolynomial.homogeneousComponent_isHomogeneous P.totalDegree P
  have hq_ne := dehomogSlice_ne_zero hH_hom
    (MvPolynomial.homogeneousComponent_totalDegree_ne_zero P hP)
  obtain ⟨hS_fin, hS_card⟩ := slopeSet_finite_and_ncard_le hP hB hsub
  by_cases hy : yAxisDir ∈ asymptoticDirections A
  · have h_eq : asymptoticDirections A = insert yAxisDir (slopeDir '' S) := by
      ext e; rcases eq_slopeDir_or_yAxisDir e with ⟨α, rfl⟩ | rfl <;> simp [S, hy]
    have hnot : yAxisDir ∉ slopeDir '' S := fun ⟨α, _, h⟩ ↦ slopeDir_ne_yAxisDir α h
    have hdeg_lt : (dehomogSlice (P.homogeneousComponent P.totalDegree)).natDegree <
        P.totalDegree := lt_of_le_of_ne (natDegree_dehomogSlice_le hH_hom) fun heq ↦ hq_ne <|
      Polynomial.leadingCoeff_eq_zero.mp (by
        rw [Polynomial.leadingCoeff, heq, ← planeEval_zero_one_eq_coeff hH_hom]
        exact eval_topHomog_yAxis_eq_zero hB hsub hy)
    rw [h_eq, Set.ncard_insert_of_notMem hnot (hS_fin.image slopeDir),
      Set.ncard_image_of_injective _ slopeDir_injective]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hS_card hdeg_lt)
  · have h_eq : asymptoticDirections A = slopeDir '' S := by
      ext e; rcases eq_slopeDir_or_yAxisDir e with ⟨α, rfl⟩ | rfl <;> simp [S, hy]
    rw [h_eq, Set.ncard_image_of_injective _ slopeDir_injective]
    exact hS_card.trans (natDegree_dehomogSlice_le hH_hom)

/-- Extended cardinal version of `ncard_asymptoticDirections_le_totalDegree`. -/
theorem encard_asymptoticDirections_le_totalDegree (hP : P ≠ 0) (hB : Bornology.IsBounded B)
    (hsub : A \ B ⊆ planeZeroLocus P) : (asymptoticDirections A).encard ≤ P.totalDegree := by
  rw [← (finite_asymptoticDirections_of_subset_planeZeroLocus hP hB hsub).cast_ncard_eq]
  exact_mod_cast ncard_asymptoticDirections_le_totalDegree hP hB hsub

/-- Specialization of `eval_topHomog_slope_eq_zero` to `planeZeroLocus P`. -/
theorem eval_topHomog_slope_eq_zero_of_planeZeroLocus {α : ℝ}
    (hα : slopeDir α ∈ asymptoticDirections (planeZeroLocus P)) :
    planeEval (P.homogeneousComponent P.totalDegree) (1, α) = 0 :=
  eval_topHomog_slope_eq_zero Bornology.isBounded_empty (by simp) hα

/-- Specialization of `eval_topHomog_yAxis_eq_zero` to `planeZeroLocus P`. -/
theorem eval_topHomog_yAxis_eq_zero_of_planeZeroLocus
    (hy : yAxisDir ∈ asymptoticDirections (planeZeroLocus P)) :
    planeEval (P.homogeneousComponent P.totalDegree) (0, 1) = 0 :=
  eval_topHomog_yAxis_eq_zero Bornology.isBounded_empty (by simp) hy

/-- Specialization of `finite_asymptoticDirections_of_subset_planeZeroLocus`. -/
theorem finite_asymptoticDirections_planeZeroLocus (hP : P ≠ 0) :
    (asymptoticDirections (planeZeroLocus P)).Finite :=
  finite_asymptoticDirections_of_subset_planeZeroLocus hP Bornology.isBounded_empty (by simp)

/-- Specialization of `ncard_asymptoticDirections_le_totalDegree` to `planeZeroLocus P`. -/
theorem ncard_asymptoticDirections_planeZeroLocus_le (hP : P ≠ 0) :
    (asymptoticDirections (planeZeroLocus P)).ncard ≤ P.totalDegree :=
  ncard_asymptoticDirections_le_totalDegree hP Bornology.isBounded_empty (by simp)

/-- Specialization of `encard_asymptoticDirections_le_totalDegree` to `planeZeroLocus P`. -/
theorem encard_asymptoticDirections_planeZeroLocus_le (hP : P ≠ 0) :
    (asymptoticDirections (planeZeroLocus P)).encard ≤ P.totalDegree :=
  encard_asymptoticDirections_le_totalDegree hP Bornology.isBounded_empty (by simp)
end DegreeBounds
end PlaneCurves

/-! ### Part 4: Nontrivial positive and negative witnesses -/

section Witnesses
/-- Witness: the ray `{(x, y) | 0 ≤ x ∧ y = 2 * x}` has unique asymptotic direction `slopeDir 2`. -/
theorem asymptoticDirections_ray_two :
    asymptoticDirections {z : ℝ × ℝ | 0 ≤ z.1 ∧ z.2 = 2 * z.1} = {slopeDir 2} := by
  rw [show {z : ℝ × ℝ | 0 ≤ z.1 ∧ z.2 = 2 * z.1} = dirRay (slopeDir 2) by
    ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, mem_dirRay_iff, dirVec_slopeDir, Prod.smul_mk,
      smul_eq_mul, mul_one, Prod.mk.injEq]
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨x, hx, rfl, by linarith⟩, fun ⟨_, ht, h1, h2⟩ ↦ ⟨h1 ▸ ht, by linarith⟩⟩,
    asymptoticDirections_dirRay]

theorem yAxisDir_notMem_asymptoticDirections_ray_two :
    yAxisDir ∉ asymptoticDirections {z : ℝ × ℝ | 0 ≤ z.1 ∧ z.2 = 2 * z.1} := by
  rw [asymptoticDirections_ray_two]; simp

/-- Witness: the unit circle `{(x, y) | x² + y² = 1}` has empty asymptotic direction set. -/
theorem asymptoticDirections_unitCircle :
    asymptoticDirections {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 = 1} = ∅ := by
  refine asymptoticDirections_eq_empty_of_isBounded (isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩)
  intro z (hz : z.1 ^ 2 + z.2 ^ 2 = 1); rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_le.mpr ⟨by nlinarith [sq_nonneg z.2], by nlinarith [sq_nonneg z.2]⟩)
    (abs_le.mpr ⟨by nlinarith [sq_nonneg z.1], by nlinarith [sq_nonneg z.1]⟩)

/-- The polynomial `X₀² - X₁² - 1` defining the unit hyperbola has total degree `2`. -/
theorem totalDegree_unitHyperbola_poly :
    ((MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 - 1 :
      MvPolynomial (Fin 2) ℝ)).totalDegree = 2 := by
  let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 - 1
  apply le_antisymm
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
      simp [MvPolynomial.totalDegree_X_pow]
  · have hcoeff : P.coeff (Finsupp.single 0 2) = 1 := by
      simp [P, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_one,
        show Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 2 from
          fun h ↦ by simpa using DFunLike.congr_fun h 0,
        show (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 2 from
          fun h ↦ by simpa using DFunLike.congr_fun h 0]
    exact (show 2 = (Finsupp.single (0 : Fin 2) 2).sum fun _ e ↦ e by simp).trans_le
      (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; norm_num)))

private lemma hyperbola_branch_mem (s : ℝ) (hs : s ^ 2 = 1) :
    slopeDir s ∈ asymptoticDirections {z : ℝ × ℝ | z.1 ^ 2 - z.2 ^ 2 = 1} := by
  rw [slopeDir_mem_asymptoticDirections_iff]
  let t : ℕ → ℝ := fun m ↦ (m : ℝ) + 1
  have ht_top : Tendsto t atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  refine ⟨fun m ↦ (t m + (t m)⁻¹) / 2, fun m ↦ s * ((t m - (t m)⁻¹) / 2), fun m ↦ ?_, ?_, ?_⟩
  · change ((t m + (t m)⁻¹) / 2) ^ 2 - (s * ((t m - (t m)⁻¹) / 2)) ^ 2 = 1
    rw [mul_pow, hs, one_mul]; field_simp [show t m ≠ 0 by positivity]; ring
  · refine tendsto_atTop_mono (fun m ↦ ?_) (ht_top.atTop_div_const zero_lt_two)
    have hinv : 0 ≤ (t m)⁻¹ := by positivity
    rw [abs_of_pos (by positivity)]; dsimp only; linarith
  · have ht_sq : Tendsto (fun m : ℕ ↦ ((t m)⁻¹) ^ 2) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_inv_atTop_zero.comp ht_top).pow 2
    have hdiv : Tendsto (fun m : ℕ ↦ s * ((1 - ((t m)⁻¹) ^ 2) / (1 + ((t m)⁻¹) ^ 2)))
        atTop (𝓝 s) := by
      simpa using (tendsto_const_nhds (x := s)).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_sq).div
          ((tendsto_const_nhds (x := (1 : ℝ))).add ht_sq) (by norm_num))
    exact hdiv.congr fun m ↦ by
      field_simp [show t m ≠ 0 by positivity, show t m + (t m)⁻¹ ≠ 0 by positivity,
        show 1 + ((t m)⁻¹) ^ 2 ≠ 0 by positivity]

/-- Sharpness witness: the unit hyperbola `{(x, y) | x² - y² = 1}` has exact asymptotic direction
set `{slopeDir 1, slopeDir (-1)}`. -/
theorem asymptoticDirections_unitHyperbola :
    asymptoticDirections {z : ℝ × ℝ | z.1 ^ 2 - z.2 ^ 2 = 1} = {slopeDir 1, slopeDir (-1)} := by
  let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 - 1
  have hloc : {z : ℝ × ℝ | z.1 ^ 2 - z.2 ^ 2 = 1} = planeZeroLocus P := by
    ext z; simp [P, sub_eq_zero]
  have hhom : P.homogeneousComponent P.totalDegree =
      MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 := by
    rw [totalDegree_unitHyperbola_poly]; simp only [P, map_sub,
      MvPolynomial.homogeneousComponent_of_mem ((MvPolynomial.isHomogeneous_X ℝ _).pow 2),
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_one _ _)]; simp
  ext d; refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
  · rw [hloc] at hd; rcases eq_slopeDir_or_yAxisDir d with ⟨α, rfl⟩ | rfl
    · have h0 := eval_topHomog_slope_eq_zero_of_planeZeroLocus hd; rw [hhom] at h0
      simp only [planeEval_sub, planeEval_pow, planeEval_X_zero, planeEval_X_one, one_pow,
        sub_eq_zero] at h0; rcases sq_eq_one_iff.mp h0.symm with rfl | rfl <;> simp
    · have h0 := eval_topHomog_yAxis_eq_zero_of_planeZeroLocus hd; rw [hhom] at h0; simp at h0
  · rcases (by simpa using hd : d = slopeDir 1 ∨ d = slopeDir (-1)) with rfl | rfl <;>
      exact hyperbola_branch_mem _ (by norm_num)

/-- Sharpness witness: the unit hyperbola attains the total-degree bound with cardinality `2`. -/
theorem ncard_asymptoticDirections_unitHyperbola :
    (asymptoticDirections {z : ℝ × ℝ | z.1 ^ 2 - z.2 ^ 2 = 1}).ncard = 2 := by
  rw [asymptoticDirections_unitHyperbola, Set.ncard_pair]
  exact fun h ↦ by have := slopeDir_injective h; norm_num at this
end Witnesses

end
end AlgebraicGeometry
