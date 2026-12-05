module

public import PaperLib.NumericalAnalysis.FiniteElement.GaussLobatto1D.Reference
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Approximation
public import PaperLib.NumericalAnalysis.FiniteElement.MimeticHistopolant.Basic
import PaperLib.NumericalAnalysis.Quadrature.DuffyTransform
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Tensor-Product Gauss–Legendre Quadrature, Nodal Bases, and Box Partitions
Scaled/composite 1D Gauss–Legendre rules, Fubini/affine integration on `openBox`, `𝒬_{2k-1}`
tensor rules, nodal bases on `[0, 1]^d` with `L²` mass diagonalization, and `boxCellBox`.

##
-/
@[expose] public section
noncomputable section
open MeasureTheory TopologicalSpace FiniteElement Function
open Finset hiding sum_apply Ioo Icc Ioc
open Polynomial hiding eval
open scoped Polynomial
private lemma sum_fin_sub_add_one {α : Type*} [AddCommMonoid α] {k : ℕ} (hk : 1 ≤ k)
    (f : Fin ((k - 1) + 1) → α) : (∑ j : Fin k, f ⟨j.val, by omega⟩) = ∑ j, f j :=
  Fintype.sum_equiv (finCongr (Nat.sub_add_cancel hk).symm) _ f fun _ ↦ congrArg f (Fin.ext rfl)

private lemma uniformMeshNode_mem_Icc {a b : ℝ} (hab : a ≤ b) {N i : ℕ} (hN : 1 ≤ N) (hi : i ≤ N) :
    a ≤ uniformMeshNode a b N i ∧ uniformMeshNode a b N i ≤ b := by
  have hh := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
  have hb := uniformMeshNode_last a b hN; simp only [uniformMeshNode_def] at hb ⊢
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh), (add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh) a).trans_eq hb⟩

private lemma uniformMeshNode_le_of_lt {a b : ℝ} (hab : a ≤ b) (N : ℕ) {c₁ c₂ : ℕ} (h : c₁ < c₂) :
    uniformMeshNode a b N (c₁ + 1) ≤ uniformMeshNode a b N c₂ := add_le_add_right
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (div_nonneg (sub_nonneg.mpr hab) (by simp))) a
namespace MeasureTheory
theorem setIntegral_openBox_prod {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ r, a r ≤ b r)
    {f : Fin d → ℝ → ℝ} : ∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin d))),
      (∏ r, f r (x r)) = ∏ r, ∫ t in a r..b r, f r t := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).setIntegral_preimage_emb (MeasurableEquiv.toLp 2
      _).measurableEmbedding _ ↑(openBox a b), show (WithLp.toLp 2 : (Fin d → ℝ) → _) ⁻¹'
      ↑(openBox a b) = Set.univ.pi fun r ↦ Set.Ioo (a r) (b r) from by ext; simp, show (volume :
      Measure (Fin d → ℝ)) = Measure.pi (fun _ ↦ volume) from rfl, Measure.restrict_pi_pi]
  exact (integral_fin_nat_prod_eq_prod _).trans (prod_congr rfl fun r _ ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hab r)])

theorem setIntegral_openBox_boxAffineMap {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ r, a r < b r)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : ∫ y in ↑(openBox a b), g y =
      (∏ r, (b r - a r)) * ∫ x in ↑(openBox (0 : Fin d → ℝ) 1), g (boxAffineMap a b x) := by
  let E := EuclideanSpace ℝ (Fin d); let L := (boxLinearEquiv hab : E →L[ℝ] E).toLinearMap
  have hd := det_boxLinearEquiv hab; have hp := prod_pos (s := univ) fun r _ ↦ sub_pos.mpr (hab r)
  have hfun : (fun y ↦ y + WithLp.toLp 2 a) ∘ ⇑L = boxAffineMap a b :=
    funext fun x ↦ (boxAffineMap_eq_boxLinearEquiv_add hab x).symm
  have hset := (hfun ▸ (Homeomorph.addRight (WithLp.toLp 2 a)).measurableEmbedding.comp
    (boxLinearEquiv hab).toHomeomorph.measurableEmbedding : MeasurableEmbedding (boxAffineMap a b)
    ).setIntegral_map (μ := volume) g ↑(openBox a b)
  rw [← hfun, ← Measure.map_map (by fun_prop) (show Measurable ⇑L from
      (boxLinearEquiv hab).continuous.measurable), Measure.map_linearMap_addHaar_eq_smul_addHaar
      (f := L) volume (hd ▸ hp).ne',
    Measure.map_smul _ (by fun_prop), map_add_right_eq_self, hd, abs_of_pos (inv_pos.mpr hp),
    hfun, preimage_boxAffineMap_openBox hab, Measure.restrict_smul, integral_smul_measure,
    smul_eq_mul, ENNReal.toReal_ofReal (inv_pos.mpr hp).le] at hset
  rw [← hset, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
end MeasureTheory
namespace Quadrature
theorem shiftedLegendreReal_eval_zero (k : ℕ) : (shiftedLegendreReal k).eval 0 = 1 := by
  rw [shiftedLegendreReal_def, eval_map, eval₂_at_zero, coeff_shiftedLegendre]; simp

theorem shiftedLegendreReal_eval_one (k : ℕ) : (shiftedLegendreReal k).eval 1 = (-1 : ℝ) ^ k := by
  simpa [aeval_def, eval₂_eq_eval_map, ← shiftedLegendreReal_def, shiftedLegendreReal_eval_zero,
    show algebraMap ℤ ℝ = Int.castRingHom ℝ from rfl] using shiftedLegendre_eval_symm k (R := ℝ) 1
section UnitGL
variable (k : ℕ)
/-- The `j`-th node (`j : Fin k`) of the `k`-point Gauss–Legendre rule on `[0, 1]`. -/
def glUnitNode (j : Fin k) : ℝ := gaussLegendreUnitNodes (k - 1) ⟨j.val, by omega⟩

@[simp, grind =] theorem glUnitNode_def (j) :
    glUnitNode k j = gaussLegendreUnitNodes (k - 1) ⟨j.val, by omega⟩ := rfl

/-- The `j`-th weight (`j : Fin k`) of the `k`-point Gauss–Legendre rule on `[0, 1]`. -/
def glUnitWeight (j : Fin k) : ℝ := (gaussLegendreUnitRule (k - 1)).weights ⟨j.val, by omega⟩

@[simp, grind =] theorem glUnitWeight_def (j) :
    glUnitWeight k j = (gaussLegendreUnitRule (k - 1)).weights ⟨j.val, by omega⟩ := rfl

/-- Evaluation of the `k`-point Gauss–Legendre quadrature rule on `[0, 1]`. -/
def glUnitQuad (f : ℝ → ℝ) : ℝ := ∑ j : Fin k, glUnitWeight k j * f (glUnitNode k j)

@[simp, grind =] theorem glUnitQuad_def (f) :
    glUnitQuad k f = ∑ j : Fin k, glUnitWeight k j * f (glUnitNode k j) := rfl

theorem glUnitNode_mem_Ioo (j) : glUnitNode k j ∈ Set.Ioo 0 1 := gaussLegendreUnitNodes_mem_Ioo _ _

theorem glUnitNode_mem_Icc (j) : glUnitNode k j ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (glUnitNode_mem_Ioo k j)

theorem strictMono_glUnitNode : StrictMono (glUnitNode k) :=
  fun _ _ h ↦ strictMono_gaussLegendreUnitNodes _ h

theorem injective_glUnitNode : Injective (glUnitNode k) := (strictMono_glUnitNode k).injective

theorem glUnitWeight_pos (j) : 0 < glUnitWeight k j := isPositive_gaussLegendreUnitRule _ _
end UnitGL
theorem eval_shiftedLegendreReal_glUnitNode {k : ℕ} (hk : 1 ≤ k) (j : Fin k) :
    (shiftedLegendreReal k).eval (glUnitNode k j) = 0 := by
  simpa [glUnitNode_def, Nat.sub_add_cancel hk] using
    eval_shiftedLegendreReal_gaussLegendreUnitNodes (k - 1) ⟨j.val, by omega⟩

theorem glUnitQuad_eq_unitRule_eval {k : ℕ} (hk : 1 ≤ k) (f : ℝ → ℝ) :
    glUnitQuad k f = (gaussLegendreUnitRule (k - 1)).eval f := by
  simpa [glUnitQuad_def, UnitRule.eval_apply, smul_eq_mul] using sum_fin_sub_add_one hk
    fun m ↦ (gaussLegendreUnitRule (k - 1)).weights m * f (gaussLegendreUnitNodes (k - 1) m)

theorem glUnitQuad_exact_poly {k : ℕ} (hk : 1 ≤ k) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * k - 1) :
    glUnitQuad k (fun t ↦ p.eval t) = ∫ t in (0 : ℝ)..1, p.eval t :=
  (glUnitQuad_eq_unitRule_eval hk _).trans (isExactOfDegree_gaussLegendreUnitRule _ p (by omega))

theorem sum_glUnitWeight {k : ℕ} (hk : 1 ≤ k) : ∑ j : Fin k, glUnitWeight k j = 1 := by
  simpa [sub_zero, one_mul] using glUnitQuad_exact_poly hk (p := 1) (by simp)
section ScaledGL
variable (a b : ℝ) (k : ℕ)
/-- The `j`-th node (`j : Fin k`) of the `k`-point Gauss–Legendre rule scaled to `[a, b]`. -/
def glNode (j : Fin k) : ℝ := a + (b - a) * glUnitNode k j

@[simp, grind =] theorem glNode_def (j) : glNode a b k j = a + (b - a) * glUnitNode k j := rfl

/-- The `j`-th weight (`j : Fin k`) of the `k`-point Gauss–Legendre rule scaled to `[a, b]`. -/
def glWeight (j : Fin k) : ℝ := (b - a) * glUnitWeight k j

@[simp, grind =] theorem glWeight_def (j) : glWeight a b k j = (b - a) * glUnitWeight k j := rfl

/-- Evaluation of the `k`-point Gauss–Legendre quadrature rule on `[a, b]`. -/
def glQuad (f : ℝ → ℝ) : ℝ := ∑ j : Fin k, glWeight a b k j * f (glNode a b k j)

@[simp, grind =] theorem glQuad_def (f) :
    glQuad a b k f = ∑ j : Fin k, glWeight a b k j * f (glNode a b k j) := rfl

theorem glQuad_zero : glQuad a b k (fun _ ↦ 0) = 0 := by simp

theorem glQuad_add (f g) : glQuad a b k (fun x ↦ f x + g x) =
    glQuad a b k f + glQuad a b k g := by simp [mul_add, sum_add_distrib]

theorem glQuad_sub (f g) : glQuad a b k (fun x ↦ f x - g x) =
    glQuad a b k f - glQuad a b k g := by simp [mul_sub, sum_sub_distrib]

theorem glQuad_smul (c : ℝ) (f) : glQuad a b k (fun x ↦ c * f x) =
    c * glQuad a b k f := by simp [mul_sum, mul_left_comm]

theorem glQuad_congr {f g} (h : ∀ j, f (glNode a b k j) = g (glNode a b k j)) :
    glQuad a b k f = glQuad a b k g := sum_congr rfl fun j _ ↦ by rw [h j]
end ScaledGL
theorem glNode_mem_Ioo {a b : ℝ} (hab : a < b) (k : ℕ) (j : Fin k) : glNode a b k j ∈ Set.Ioo a b :=
  ⟨by nlinarith [(glUnitNode_mem_Ioo k j).1, sub_pos.mpr hab, glNode_def a b k j],
   by nlinarith [(glUnitNode_mem_Ioo k j).2, sub_pos.mpr hab, glNode_def a b k j]⟩

theorem glNode_mem_Icc {a b : ℝ} (hab : a ≤ b) (k : ℕ) (j : Fin k) : glNode a b k j ∈ Set.Icc a b :=
  ⟨by nlinarith [(glUnitNode_mem_Icc k j).1, sub_nonneg.mpr hab, glNode_def a b k j],
   by nlinarith [(glUnitNode_mem_Icc k j).2, sub_nonneg.mpr hab, glNode_def a b k j]⟩

theorem strictMono_glNode {a b : ℝ} (hab : a < b) (k : ℕ) : StrictMono (glNode a b k) := fun _ _ h ↦
  add_lt_add_right (mul_lt_mul_of_pos_left (strictMono_glUnitNode k h) (sub_pos.mpr hab)) a

theorem injective_glNode {a b : ℝ} (hab : a < b) (k : ℕ) : Function.Injective (glNode a b k) :=
  (strictMono_glNode hab k).injective

theorem glWeight_pos {a b : ℝ} (hab : a < b) (k : ℕ) (j : Fin k) : 0 < glWeight a b k j :=
  mul_pos (sub_pos.mpr hab) (glUnitWeight_pos k j)

theorem sum_glWeight (a b : ℝ) {k : ℕ} (hk : 1 ≤ k) : ∑ j : Fin k, glWeight a b k j = b - a := by
  simp_rw [glWeight_def, ← mul_sum, sum_glUnitWeight hk, mul_one]

theorem glQuad_nonneg {a b : ℝ} (hab : a ≤ b) (k : ℕ) {f : ℝ → ℝ}
    (hf : ∀ j, 0 ≤ f (glNode a b k j)) : 0 ≤ glQuad a b k f := sum_nonneg fun j _ ↦
  mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) (glUnitWeight_pos k j).le) (hf j)

theorem glQuad_exact_poly (a b : ℝ) {k : ℕ} (hk : 1 ≤ k) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * k - 1) : glQuad a b k (fun x ↦ p.eval x) = ∫ x in a..b, p.eval x := by
  let q := p.comp (C a + C (b - a) * X)
  have hl : (C a + C (b - a) * X).natDegree ≤ 1 := by compute_degree!
  have hdeg : q.natDegree ≤ 2 * k - 1 := natDegree_comp_le.trans (by nlinarith)
  have hev : ∀ τ, q.eval τ = p.eval (a + τ * (b - a)) := fun τ ↦ by simp [q, mul_comm]
  have hp1 := integral_affine_pullback_eq a b (fun x ↦ p.eval x); simp_rw [← hev] at hp1
  rw [hp1, ← glUnitQuad_exact_poly hk hdeg, glQuad_def, glUnitQuad_def, mul_sum]
  exact sum_congr rfl fun j _ ↦ by
    simp only [glWeight_def, glNode_def, hev, mul_comm (glUnitNode k j) (b - a), mul_assoc]
section CompositeGL
variable (a b : ℝ) (N k : ℕ)
/-- Node of the `N`-cell composite `k`-point Gauss–Legendre rule on `[a, b]`. -/
def compositeGLNode1D (j : Fin N × Fin k) : ℝ :=
  glNode (uniformMeshNode a b N j.1.val) (uniformMeshNode a b N (j.1.val + 1)) k j.2

theorem compositeGLNode1D_def (j) : compositeGLNode1D a b N k j =
    glNode (uniformMeshNode a b N j.1.val) (uniformMeshNode a b N (j.1.val + 1)) k j.2 := rfl

@[simp, grind =] theorem compositeGLNode1D_apply (j) : compositeGLNode1D a b N k j =
    uniformMeshNode a b N j.1.val + ((b - a) / N) * glUnitNode k j.2 := by
  rw [compositeGLNode1D_def, glNode_def, uniformMeshNode_succ, add_sub_cancel_left]

/-- Weight of the `N`-cell composite `k`-point Gauss–Legendre rule on `[a, b]`. -/
def compositeGLWeight1D (j : Fin N × Fin k) : ℝ :=
  glWeight (uniformMeshNode a b N j.1.val) (uniformMeshNode a b N (j.1.val + 1)) k j.2

theorem compositeGLWeight1D_def (j) : compositeGLWeight1D a b N k j =
    glWeight (uniformMeshNode a b N j.1.val) (uniformMeshNode a b N (j.1.val + 1)) k j.2 := rfl

@[simp, grind =] theorem compositeGLWeight1D_apply (j) :
    compositeGLWeight1D a b N k j = ((b - a) / N) * glUnitWeight k j.2 := by
  rw [compositeGLWeight1D_def, glWeight_def, uniformMeshNode_succ, add_sub_cancel_left]

/-- Evaluation of the `N`-cell composite `k`-point Gauss–Legendre quadrature rule on `[a, b]`. -/
def compositeGLQuad1D (f : ℝ → ℝ) : ℝ :=
  ∑ j : Fin N × Fin k, compositeGLWeight1D a b N k j * f (compositeGLNode1D a b N k j)

@[simp, grind =] theorem compositeGLQuad1D_def (f) : compositeGLQuad1D a b N k f =
    ∑ j : Fin N × Fin k, compositeGLWeight1D a b N k j * f (compositeGLNode1D a b N k j) := rfl

theorem compositeGLQuad1D_eq_sum_cells (f) : compositeGLQuad1D a b N k f = ∑ c : Fin N,
    glQuad (uniformMeshNode a b N c.val) (uniformMeshNode a b N (c.val + 1)) k f :=
  Fintype.sum_prod_type _

theorem compositeGLQuad1D_zero : compositeGLQuad1D a b N k (fun _ ↦ 0) = 0 := by simp

theorem compositeGLQuad1D_add (f g) : compositeGLQuad1D a b N k (fun x ↦ f x + g x) =
    compositeGLQuad1D a b N k f + compositeGLQuad1D a b N k g := by simp [mul_add, sum_add_distrib]

theorem compositeGLQuad1D_sub (f g) : compositeGLQuad1D a b N k (fun x ↦ f x - g x) =
    compositeGLQuad1D a b N k f - compositeGLQuad1D a b N k g := by simp [mul_sub, sum_sub_distrib]

theorem compositeGLQuad1D_smul (c : ℝ) (f) : compositeGLQuad1D a b N k (fun x ↦ c * f x) =
    c * compositeGLQuad1D a b N k f := by simp [mul_sum, mul_left_comm]

theorem compositeGLQuad1D_congr {f g} (h : ∀ j, f (compositeGLNode1D a b N k j) =
    g (compositeGLNode1D a b N k j)) : compositeGLQuad1D a b N k f =
    compositeGLQuad1D a b N k g := sum_congr rfl fun j _ ↦ by rw [h j]
end CompositeGL
section CompositeGLProps
variable {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
include hab hN
theorem compositeGLWeight1D_pos (k : ℕ) (j : Fin N × Fin k) : 0 < compositeGLWeight1D a b N k j :=
  compositeGLWeight1D_apply a b N k j ▸ mul_pos (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN))
    (glUnitWeight_pos k j.2)

theorem compositeGLNode1D_mem_Ioo_cell (k : ℕ) (j : Fin N × Fin k) : compositeGLNode1D a b N k j ∈
    Set.Ioo (uniformMeshNode a b N j.1.val) (uniformMeshNode a b N (j.1.val + 1)) := glNode_mem_Ioo
  ((lt_add_of_pos_right _ (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN))).trans_eq
    (uniformMeshNode_succ a b N j.1.val).symm) k j.2

theorem compositeGLNode1D_mem_Ioo (k : ℕ) (j : Fin N × Fin k) :
    compositeGLNode1D a b N k j ∈ Set.Ioo a b :=
  let hc := compositeGLNode1D_mem_Ioo_cell hab hN k j
  ⟨(uniformMeshNode_mem_Icc hab.le hN j.1.isLt.le).1.trans_lt hc.1,
    hc.2.trans_le (uniformMeshNode_mem_Icc hab.le hN j.1.isLt).2⟩

theorem injective_compositeGLNode1D (k : ℕ) : Function.Injective (compositeGLNode1D a b N k) := by
  intro ⟨c₁, q₁⟩ ⟨c₂, q₂⟩ heq; have hh := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  have h1 := compositeGLNode1D_mem_Ioo_cell hab hN k (c₁, q₁)
  have h2 := compositeGLNode1D_mem_Ioo_cell hab hN k (c₂, q₂)
  have hc : c₁ = c₂ := by_contra fun hne ↦ by rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with
    h | h <;> linarith [heq ▸ h1.1, heq ▸ h1.2, h2.1, h2.2, uniformMeshNode_le_of_lt hab.le N h]
  subst hc; exact Prod.ext rfl (injective_glUnitNode k (by simpa [hh.ne'] using heq))

theorem compositeGLQuad1D_exact_piecewise_poly {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    (p : Fin N → ℝ[X]) (hp_deg : ∀ c, (p c).natDegree ≤ 2 * k - 1) (hp_eq : ∀ c : Fin N,
      Set.EqOn f (fun x ↦ (p c).eval x) (Set.Ioo (uniformMeshNode a b N c.1)
        (uniformMeshNode a b N (c.1 + 1)))) :
    IntervalIntegrable f volume a b ∧ compositeGLQuad1D a b N k f = ∫ x in a..b, f x := by
  let u := uniformMeshNode a b N
  have hcell : ∀ c : Fin N, IntervalIntegrable f volume (u c.1) (u (c.1 + 1)) ∧
      glQuad (u c.1) (u (c.1 + 1)) k f = ∫ x in u c.1..u (c.1 + 1), f x := fun c ↦ by
    have hlt : u c.1 < u (c.1 + 1) := (lt_add_of_pos_right _ (div_pos (sub_pos.mpr hab)
      (Nat.cast_pos.mpr hN))).trans_eq (uniformMeshNode_succ a b N c.1).symm
    have hae : f =ᵐ[volume.restrict (Set.Ioc (u c.1) (u (c.1 + 1)))] fun x ↦ (p c).eval x := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (ae_restrict_mem measurableSet_Ioo).mono (hp_eq c)
    refine ⟨((Polynomial.differentiable (𝕜 := ℝ) (p := p c)).continuous.intervalIntegrable _ _
      ).congr_ae ((Set.uIoc_of_le hlt.le).symm ▸ hae.symm), ?_⟩
    rw [glQuad_congr _ _ k (g := fun x ↦ (p c).eval x) fun q ↦ hp_eq c (glNode_mem_Ioo hlt k q),
      glQuad_exact_poly _ _ hk (hp_deg c), intervalIntegral.integral_of_le hlt.le,
      intervalIntegral.integral_of_le hlt.le, ← integral_congr_ae hae]
  have h := fun c hc ↦ (hcell ⟨c, hc⟩).1
  refine ⟨by simpa [u, uniformMeshNode_last a b hN] using IntervalIntegrable.trans_iterate h, ?_⟩
  rw [compositeGLQuad1D_eq_sum_cells, sum_congr rfl fun c _ ↦ (hcell c).2,
    Fin.sum_univ_eq_sum_range (fun c ↦ ∫ x in u c..u (c + 1), f x),
    intervalIntegral.sum_integral_adjacent_intervals h]; simp [u, uniformMeshNode_last a b hN]

theorem compositeGLQuad1D_exact_poly {k} (hk : 1 ≤ k) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * k - 1) :
    compositeGLQuad1D a b N k (fun x ↦ p.eval x) = ∫ x in a..b, p.eval x :=
  (compositeGLQuad1D_exact_piecewise_poly hab hN hk (fun _ ↦ p) (fun _ ↦ hp) fun _ _ _ ↦ rfl).2
end CompositeGLProps
theorem sum_compositeGLWeight1D (a b : ℝ) {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ∑ j : Fin N × Fin k, compositeGLWeight1D a b N k j = b - a := by
  simp only [Fintype.sum_prod_type, compositeGLWeight1D_apply, ← mul_sum, sum_glUnitWeight hk,
    mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))

theorem compositeGLQuad1D_nonneg {a b : ℝ} (hab : a ≤ b) (N k : ℕ) {f : ℝ → ℝ}
    (hf : ∀ j, 0 ≤ f (compositeGLNode1D a b N k j)) : 0 ≤ compositeGLQuad1D a b N k f :=
  sum_nonneg fun j _ ↦ mul_nonneg (compositeGLWeight1D_apply a b N k j ▸ mul_nonneg
    (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)) (glUnitWeight_pos k j.2).le) (hf j)
section TensorUnitGL
variable (d k : ℕ)
/-- `d`-dimensional tensor-product `k`-point Gauss–Legendre node on `[0, 1]^d`. -/
def tensorGLUnitNode (i : Fin d → Fin k) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun r ↦ glUnitNode k (i r))

theorem tensorGLUnitNode_def (i) :
    tensorGLUnitNode d k i = WithLp.toLp 2 (fun r ↦ glUnitNode k (i r)) := rfl

@[simp, grind =] theorem tensorGLUnitNode_apply (i) (r : Fin d) :
    tensorGLUnitNode d k i r = glUnitNode k (i r) := rfl

/-- `d`-dimensional tensor-product `k`-point Gauss–Legendre weight on `[0, 1]^d`. -/
def tensorGLUnitWeight (i : Fin d → Fin k) : ℝ := ∏ r : Fin d, glUnitWeight k (i r)

@[simp, grind =] theorem tensorGLUnitWeight_def (i) :
    tensorGLUnitWeight d k i = ∏ r : Fin d, glUnitWeight k (i r) := rfl

/-- `d`-dimensional tensor-product `k`-point Gauss–Legendre quadrature on `[0, 1]^d`. -/
def tensorGLUnitQuad (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ i : Fin d → Fin k, tensorGLUnitWeight d k i * f (tensorGLUnitNode d k i)

@[simp, grind =] theorem tensorGLUnitQuad_def (f) : tensorGLUnitQuad d k f =
    ∑ i : Fin d → Fin k, tensorGLUnitWeight d k i * f (tensorGLUnitNode d k i) := rfl

theorem tensorGLUnitWeight_pos (i) : 0 < tensorGLUnitWeight d k i :=
  prod_pos fun r _ ↦ glUnitWeight_pos k (i r)

theorem tensorGLUnitNode_mem_openBox (i) : tensorGLUnitNode d k i ∈ openBox (0 : Fin d → ℝ) 1 :=
  mem_openBox_iff.mpr fun r ↦ glUnitNode_mem_Ioo k (i r)

theorem injective_tensorGLUnitNode : Function.Injective (tensorGLUnitNode d k) :=
  fun _ _ heq ↦ funext fun r ↦ injective_glUnitNode k (congrArg (fun x ↦ x r) heq)

theorem tensorGLUnitQuad_zero : tensorGLUnitQuad d k (fun _ ↦ 0) = 0 := by simp

theorem tensorGLUnitQuad_add (f g) : tensorGLUnitQuad d k (fun x ↦ f x + g x) =
    tensorGLUnitQuad d k f + tensorGLUnitQuad d k g := by simp [mul_add, sum_add_distrib]

theorem tensorGLUnitQuad_sub (f g) : tensorGLUnitQuad d k (fun x ↦ f x - g x) =
    tensorGLUnitQuad d k f - tensorGLUnitQuad d k g := by simp [mul_sub, sum_sub_distrib]

theorem tensorGLUnitQuad_smul (c : ℝ) (f) : tensorGLUnitQuad d k (fun x ↦ c * f x) =
    c * tensorGLUnitQuad d k f := by simp [mul_sum, mul_left_comm]

theorem tensorGLUnitQuad_congr {f g} (h : ∀ i, f (tensorGLUnitNode d k i) =
    g (tensorGLUnitNode d k i)) : tensorGLUnitQuad d k f = tensorGLUnitQuad d k g :=
  sum_congr rfl fun i _ ↦ by rw [h i]

theorem tensorGLUnitQuad_nonneg {f} (hf : ∀ i, 0 ≤ f (tensorGLUnitNode d k i)) :
    0 ≤ tensorGLUnitQuad d k f :=
  sum_nonneg fun i _ ↦ mul_nonneg (tensorGLUnitWeight_pos d k i).le (hf i)
end TensorUnitGL
theorem sum_tensorGLUnitWeight (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i : Fin d → Fin k, tensorGLUnitWeight d k i = 1 := by
  simp_rw [tensorGLUnitWeight_def, ← Fintype.prod_sum, sum_glUnitWeight hk, prod_const_one]

theorem tensorGLUnitQuad_exact_monomial {d k : ℕ} (hk : 1 ≤ k) {α : Fin d → ℕ}
    (hα : ∀ r, α r ≤ 2 * k - 1) : tensorGLUnitQuad d k (monomialFun α) =
      ∫ x in ↑(openBox (0 : Fin d → ℝ) 1), monomialFun α x := by
  have hR : (∫ x in ↑(openBox (0 : Fin d → ℝ) 1), monomialFun α x) =
      ∏ r : Fin d, ∫ t in (0 : ℝ)..1, t ^ α r := by
    simp_rw [monomialFun_def]; exact setIntegral_openBox_prod (fun _ ↦ zero_le_one)
  rw [hR]; simp_rw [tensorGLUnitQuad_def, monomialFun_def, tensorGLUnitWeight_def,
    tensorGLUnitNode_apply, ← prod_mul_distrib,
    (Fintype.prod_sum fun r q ↦ glUnitWeight k q * glUnitNode k q ^ α r).symm]
  exact prod_congr rfl fun r _ ↦ by
    simpa [glUnitQuad_def] using glUnitQuad_exact_poly hk (p := X ^ α r) (by simpa using hα r)

theorem tensorGLUnitQuad_exact_coordPoly {d k : ℕ} (hk : 1 ≤ k) {p}
    (hp : p ∈ coordPolySubmodule (fun _ : Fin d ↦ 2 * k - 1)) :
    tensorGLUnitQuad d k p = ∫ x in ↑(openBox (0 : Fin d → ℝ) 1), p x := by
  have hi : ∀ {q}, q ∈ coordPolySubmodule (fun _ : Fin d ↦ 2 * k - 1) → IntegrableOn q
      ↑(openBox (0 : Fin d → ℝ) 1) volume := fun hq ↦ ((contDiff_of_mem_coordPolySubmodule
    hq).continuous.continuousOn.integrableOn_compact (isBounded_openBox 0 1).isCompact_closure
    ).mono_set subset_closure
  rw [coordPolySubmodule_def] at hp; refine Submodule.span_induction ?_ (by simp)
    (fun _ _ hf hg ihf ihg ↦ by rw [Pi.add_def, tensorGLUnitQuad_add, ihf, ihg, integral_add
      (hi (coordPolySubmodule_def _ ▸ hf)) (hi (coordPolySubmodule_def _ ▸ hg))])
    (fun c f _ ihf ↦ by rw [show (c • f : _ → ℝ) = fun x ↦ c * f x from rfl,
      tensorGLUnitQuad_smul, ihf, ← smul_eq_mul, ← integral_smul]; rfl) hp
  rintro _ ⟨α, hα, rfl⟩; exact tensorGLUnitQuad_exact_monomial hk hα
section BoxGL
variable {d : ℕ} (a b : Fin d → ℝ) (k : ℕ)
/-- `d`-dimensional tensor-product `k`-point Gauss–Legendre node mapped to `openBox a b`. -/
def boxGLNode (i : Fin d → Fin k) : EuclideanSpace ℝ (Fin d) :=
  boxAffineMap a b (tensorGLUnitNode d k i)

theorem boxGLNode_def (i) : boxGLNode a b k i = boxAffineMap a b (tensorGLUnitNode d k i) := rfl

@[simp, grind =] theorem boxGLNode_apply (i) (r : Fin d) :
    boxGLNode a b k i r = glNode (a r) (b r) k (i r) := by simp [boxGLNode_def]

/-- `d`-dimensional tensor-product `k`-point Gauss–Legendre weight on `openBox a b`. -/
def boxGLWeight (i : Fin d → Fin k) : ℝ := ∏ r : Fin d, glWeight (a r) (b r) k (i r)

theorem boxGLWeight_def (i) : boxGLWeight a b k i = ∏ r : Fin d, glWeight (a r) (b r) k (i r) := rfl

@[simp, grind =] theorem boxGLWeight_apply (i) : boxGLWeight a b k i = (∏ r : Fin d,
    (b r - a r)) * tensorGLUnitWeight d k i := by simp [boxGLWeight_def, prod_mul_distrib]

/-- `d`-dimensional tensor-product `k`-point Gauss–Legendre quadrature on `openBox a b`. -/
def boxGLQuad (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ i : Fin d → Fin k, boxGLWeight a b k i * f (boxGLNode a b k i)

@[simp, grind =] theorem boxGLQuad_def (f) :
    boxGLQuad a b k f = ∑ i : Fin d → Fin k, boxGLWeight a b k i * f (boxGLNode a b k i) := rfl

theorem boxGLQuad_eq_prod_mul_tensorGLUnitQuad (f) : boxGLQuad a b k f =
    (∏ r : Fin d, (b r - a r)) * tensorGLUnitQuad d k (fun x ↦ f (boxAffineMap a b x)) := by
  rw [boxGLQuad_def, tensorGLUnitQuad_def, mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [boxGLWeight_apply, boxGLNode_def]; ring
end BoxGL
theorem boxGLWeight_pos {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ r, a r < b r) (k : ℕ) (i) :
    0 < boxGLWeight a b k i := prod_pos fun r _ ↦ glWeight_pos (hab r) k _

theorem boxGLNode_mem_openBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ r, a r < b r) (k : ℕ) (i) :
    boxGLNode a b k i ∈ openBox a b := mapsTo_boxAffineMap hab (tensorGLUnitNode_mem_openBox _ _ _)

theorem injective_boxGLNode {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ r, a r < b r) (k : ℕ) :
    Function.Injective (boxGLNode a b k) := fun _ _ heq ↦ injective_tensorGLUnitNode d k <| by
  simpa [boxGLNode_def] using congrArg (boxAffineMapInv hab) heq

theorem boxGLQuad_exact_coordPoly {d k : ℕ} {a b : Fin d → ℝ} (hab : ∀ r, a r < b r) (hk : 1 ≤ k)
    {p} (hp : p ∈ coordPolySubmodule (fun _ : Fin d ↦ 2 * k - 1)) :
    boxGLQuad a b k p = ∫ x in ↑(openBox a b), p x := by
  rw [boxGLQuad_eq_prod_mul_tensorGLUnitQuad, setIntegral_openBox_boxAffineMap hab p,
    tensorGLUnitQuad_exact_coordPoly hk (comp_boxAffineMap_mem_coordPolySubmodule a b hp)]
end Quadrature
namespace FiniteElement
open Quadrature
theorem prod_eval_mem_coordPolySubmodule {d : ℕ} (p : Fin d → ℕ) (q : Fin d → ℝ[X])
    (hq : ∀ r, (q r).natDegree ≤ p r) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ r, (q r).eval (x r)) ∈ coordPolySubmodule p := by
  convert Submodule.sum_mem _ (t := univ) fun (α : ∀ r, Fin (p r + 1)) _ ↦ Submodule.smul_mem _
    (∏ r, (q r).coeff (α r).val) (monomialFun_mem_coordPolySubmodule fun r ↦
      Nat.le_of_lt_succ (α r).isLt) using 1
  ext x; simp_rw [fun r ↦ (eval_eq_sum_range' (Nat.lt_succ_of_le (hq r)) (x r)).trans
    (Fin.sum_univ_eq_sum_range _ _).symm, Fintype.prod_sum, prod_mul_distrib,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomialFun_def]

theorem coordPolySubmodule_mono {n : ℕ} {p q : Fin n → ℕ} (hpq : ∀ i, p i ≤ q i) :
    coordPolySubmodule p ≤ coordPolySubmodule q := coordPolySubmodule_def _ ▸ Submodule.span_le.mpr
  fun _ ⟨_, hα, h⟩ ↦ h ▸ monomialFun_mem_coordPolySubmodule fun i ↦ (hα i).trans (hpq i)

theorem mul_mem_coordPolySubmodule {n : ℕ} {p q : Fin n → ℕ} {f g}
    (hf : f ∈ coordPolySubmodule p) (hg : g ∈ coordPolySubmodule q) :
    (fun x ↦ f x * g x) ∈ coordPolySubmodule (p + q) := by
  rw [coordPolySubmodule_def] at hf hg; refine (Submodule.span_le
    (p := (coordPolySubmodule (p + q)).comap (LinearMap.mulRight ℝ g))).mpr (fun _ h1 ↦ by
    rcases h1 with ⟨α, hα, rfl⟩; refine (Submodule.span_le (p := (coordPolySubmodule
      (p + q)).comap (LinearMap.mulLeft ℝ (monomialFun α)))).mpr (fun _ h2 ↦ by
      rcases h2 with ⟨β, hβ, rfl⟩; change monomialFun α * monomialFun β ∈ coordPolySubmodule (p + q)
      convert monomialFun_mem_coordPolySubmodule (α := α + β) fun i ↦ Nat.add_le_add (hα i) (hβ i)
      ext x; simp [monomialFun_def, pow_add, prod_mul_distrib]) hg) hf

theorem two_coord_mul_mem_coordPolySubmodule {n k : ℕ} {r₀ r₁ : Fin n} (hne : r₀ ≠ r₁)
    (p₀ p₁ : ℝ[X]) (hp₀ : p₀.natDegree ≤ k) (hp₁ : p₁.natDegree ≤ k) :
    (fun x : EuclideanSpace ℝ (Fin n) ↦ p₀.eval (x r₀) * p₁.eval (x r₁)) ∈
      coordPolySubmodule (fun _ : Fin n ↦ k) := by
  convert prod_eval_mem_coordPolySubmodule (fun _ : Fin n ↦ k) (fun i ↦ if i = r₀ then p₀ else
    if i = r₁ then p₁ else 1) (fun i ↦ by split_ifs <;> simp [hp₀, hp₁]) using 1; ext x
  rw [← mul_prod_erase _ _ (mem_univ r₀), ← mul_prod_erase _ _ (mem_erase.mpr ⟨hne.symm,
    mem_univ r₁⟩), prod_eq_one fun i hi ↦ by simp [ne_of_mem_erase hi,
    ne_of_mem_erase (mem_of_mem_erase hi)]]; simp [hne.symm]

/-- `d`-dimensional tensor-product `k`-point Gauss–Legendre nodal Lagrange basis function. -/
def tensorGLBasis (d k : ℕ) (i : Fin d → Fin k) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ r : Fin d, (nodalPoly (gaussLegendreUnitNodes (k - 1)) ⟨(i r).val, by omega⟩).eval (x r)

@[grind =] theorem tensorGLBasis_def (d k : ℕ) (i) (x) : tensorGLBasis d k i x =
    ∏ r, (nodalPoly (gaussLegendreUnitNodes (k - 1)) ⟨(i r).val, by omega⟩).eval (x r) := rfl

theorem tensorGLBasis_reproduce {d k : ℕ} (hk : 1 ≤ k) {p}
    (hp : p ∈ coordPolySubmodule (fun _ : Fin d ↦ k - 1)) (x) :
    ∑ i : Fin d → Fin k, p (tensorGLUnitNode d k i) * tensorGLBasis d k i x = p x := by
  rw [coordPolySubmodule_def] at hp; refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ihf ihg ↦ by simp [add_mul, sum_add_distrib, ihf, ihg]) (fun c _ _ ihf ↦
    by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, ihf]) hp
  rintro _ ⟨α, hα, rfl⟩; simp_rw [monomialFun_def, tensorGLBasis_def, tensorGLUnitNode_apply,
    glUnitNode_def, ← prod_mul_distrib, (Fintype.prod_sum fun r (q : Fin k) ↦
      (gaussLegendreUnitNodes (k - 1) ⟨q.val, by omega⟩) ^ α r *
      (nodalPoly (gaussLegendreUnitNodes (k - 1)) ⟨q.val, by omega⟩).eval (x r)).symm]
  refine prod_congr rfl fun r _ ↦ (sum_fin_sub_add_one hk fun q ↦
    gaussLegendreUnitNodes (k - 1) q ^ α r *
      (nodalPoly (gaussLegendreUnitNodes (k - 1)) q).eval (x r)).trans ?_
  simpa [eval_finsetSum] using congrArg (Polynomial.eval (x r)) (nodalPoly_reproduce
    (injective_gaussLegendreUnitNodes _) (X ^ α r)
    ((degree_X_pow (α r)).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (hα r)))))

@[simp, grind =] theorem tensorGLBasis_eval_node (d k : ℕ) (i j : Fin d → Fin k) :
    tensorGLBasis d k i (tensorGLUnitNode d k j) = if i = j then 1 else 0 := by
  simp_rw [tensorGLBasis_def, tensorGLUnitNode_apply, glUnitNode_def,
    nodalPoly_eval (injective_gaussLegendreUnitNodes _)]
  split_ifs with hij <;> [simp [hij]; exact (Function.ne_iff.mp hij).elim fun r hr ↦
    prod_eq_zero (mem_univ r) (ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (Fin.mk.inj h)) hr)]

theorem tensorGLBasis_linearIndependent (d k : ℕ) : LinearIndependent ℝ (tensorGLBasis d k) :=
  Fintype.linearIndependent_iff.mpr fun _ hc j ↦ by
    simpa [tensorGLBasis_eval_node] using congrFun hc (tensorGLUnitNode d k j)
section TensorBasis
variable (d : ℕ) {k : ℕ} (hk : 1 ≤ k)
include hk
theorem tensorGLBasis_mem_coordPolySubmodule (i : Fin d → Fin k) :
    tensorGLBasis d k i ∈ coordPolySubmodule (fun _ : Fin d ↦ k - 1) :=
  prod_eval_mem_coordPolySubmodule _ (fun r ↦ nodalPoly (gaussLegendreUnitNodes (k - 1))
    ⟨(i r).val, by omega⟩) fun _ ↦ nodalPoly_natDegree_le (injective_gaussLegendreUnitNodes _) _

theorem sum_tensorGLBasis (x) : ∑ i : Fin d → Fin k, tensorGLBasis d k i x = 1 := by
  simp_rw [tensorGLBasis_def, (Fintype.prod_sum fun r (q : Fin k) ↦
    (nodalPoly (gaussLegendreUnitNodes (k - 1)) ⟨q.val, by omega⟩).eval (x r)).symm]
  refine prod_eq_one fun r _ ↦ (sum_fin_sub_add_one hk fun q ↦
    (nodalPoly (gaussLegendreUnitNodes (k - 1)) q).eval (x r)).trans ?_
  simp [← eval_finsetSum, sum_nodalPoly (injective_gaussLegendreUnitNodes _)]

theorem sum_tensorGLWeight_mul_eval_basis (i j : Fin d → Fin k) : tensorGLUnitQuad d k
    (fun x ↦ tensorGLBasis d k i x * tensorGLBasis d k j x) = (if i = j then tensorGLUnitWeight
    d k i else 0) ∧ ∫ x in ↑(openBox (0 : Fin d → ℝ) 1), tensorGLBasis d k i x *
    tensorGLBasis d k j x = if i = j then tensorGLUnitWeight d k i else 0 := by
  have hq : tensorGLUnitQuad d k (fun x ↦ tensorGLBasis d k i x * tensorGLBasis d k j x) =
      if i = j then tensorGLUnitWeight d k i else 0 := by
    simp only [tensorGLUnitQuad_def, tensorGLBasis_eval_node, mul_ite, mul_one, mul_zero]
    rw [sum_eq_single i (fun _ _ hm ↦ by simp [hm.symm]) (by simp)]; simp [eq_comm]
  exact ⟨hq, (tensorGLUnitQuad_exact_coordPoly hk (coordPolySubmodule_mono (fun _ ↦ by
    dsimp; omega) (mul_mem_coordPolySubmodule (tensorGLBasis_mem_coordPolySubmodule d hk i)
    (tensorGLBasis_mem_coordPolySubmodule d hk j)))).symm.trans hq⟩

theorem integral_tensorGL_reconstruct_mul_eq_sum (u v : (Fin d → Fin k) → ℝ) :
    ∫ x in ↑(openBox (0 : Fin d → ℝ) 1), (∑ i, u i * tensorGLBasis d k i x) *
      (∑ j, v j * tensorGLBasis d k j x) = ∑ i, tensorGLUnitWeight d k i * u i * v i := by
  have hmem : ∀ w : (Fin d → Fin k) → ℝ, (fun x ↦ ∑ i, w i * tensorGLBasis d k i x) ∈
      coordPolySubmodule (fun _ : Fin d ↦ k - 1) := fun w ↦ by
    convert Submodule.sum_mem (coordPolySubmodule _) (t := univ) fun i _ ↦ Submodule.smul_mem _
      (w i) (tensorGLBasis_mem_coordPolySubmodule d hk i) using 1; ext; simp
  rw [← tensorGLUnitQuad_exact_coordPoly hk (coordPolySubmodule_mono (fun _ ↦ by dsimp; omega)
    (mul_mem_coordPolySubmodule (hmem u) (hmem v))), tensorGLUnitQuad_def]
  exact sum_congr rfl fun m _ ↦ by simp [tensorGLBasis_eval_node, mul_assoc]
end TensorBasis
theorem fderiv_single_mem_coordPolySubmodule {n : ℕ} {deg : Fin n → ℕ} {p}
    (hp : p ∈ coordPolySubmodule deg) (r : Fin n) :
    (fun x ↦ fderiv ℝ p x (EuclideanSpace.single r 1)) ∈ coordPolySubmodule deg := by
  have hd : ∀ {q}, q ∈ Submodule.span ℝ _ → Differentiable ℝ q := fun hq ↦
    (contDiff_of_mem_coordPolySubmodule (coordPolySubmodule_def deg ▸ hq)).differentiable (by simp)
  rw [coordPolySubmodule_def] at hp; refine Submodule.span_induction ?_ (by
    convert (coordPolySubmodule deg).zero_mem; simp) (fun _ _ hf hg a b ↦ by
    convert Submodule.add_mem _ a b using 1; ext x; rw [fderiv_add (hd hf x) (hd hg x)]; rfl)
    (fun c _ hf a ↦ by
      convert Submodule.smul_mem _ c a using 1; ext x; rw [fderiv_const_smul (hd hf x)]; rfl) hp
  rintro _ ⟨α, hα, rfl⟩; convert Submodule.smul_mem _ (α r : ℝ) (monomialFun_mem_coordPolySubmodule
    (p := deg) (α := Function.update α r (α r - 1)) fun i ↦ by by_cases h : i = r <;> simp [h,
      hα i, (Nat.sub_le _ 1).trans (hα _)]) using 1; ext x
  rw [show monomialFun α = fun y ↦ ∏ i, (EuclideanSpace.proj (𝕜 := ℝ) i y) ^ α i from
    funext (monomialFun_def α), (HasFDerivAt.finsetProd (u := univ) (x := x) fun i _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.pow (α i)).fderiv, sum_apply,
    sum_eq_single r (fun i _ hi ↦ by simp [hi]) (by simp)]
  have hprod : (∏ i ∈ univ.erase r, x i ^ Function.update α r (α r - 1) i) = ∏ i ∈ univ.erase r,
      x i ^ α i := prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  simp [monomialFun_def, ← mul_prod_erase univ _ (mem_univ r), hprod]; ring
section BoxCell
variable {d : ℕ} (a b : Fin d → ℝ) (N : Fin d → ℕ) (α : ∀ r : Fin d, Fin (N r))
/-- Lower coordinate endpoints of cell `α` in a uniform `(N r)`-per-axis partition of `openBox`. -/
def boxCellLower (r : Fin d) : ℝ := uniformMeshNode (a r) (b r) (N r) (α r).val

@[simp, grind =] theorem boxCellLower_def (r) :
    boxCellLower a b N α r = uniformMeshNode (a r) (b r) (N r) (α r).val := rfl

/-- Upper coordinate endpoints of cell `α` in a uniform `(N r)`-per-axis partition of `openBox`. -/
def boxCellUpper (r : Fin d) : ℝ := uniformMeshNode (a r) (b r) (N r) ((α r).val + 1)

@[simp, grind =] theorem boxCellUpper_def (r) :
    boxCellUpper a b N α r = uniformMeshNode (a r) (b r) (N r) ((α r).val + 1) := rfl

/-- Open sub-hyperrectangle `C_α` in a uniform `(N r)`-per-axis partition of `openBox a b`. -/
def boxCellBox : Opens (EuclideanSpace ℝ (Fin d)) :=
  openBox (boxCellLower a b N α) (boxCellUpper a b N α)

theorem boxCellBox_def :
    boxCellBox a b N α = openBox (boxCellLower a b N α) (boxCellUpper a b N α) := rfl

@[simp, grind =] theorem mem_boxCellBox_iff (x) : x ∈ boxCellBox a b N α ↔
    ∀ r, boxCellLower a b N α r < x r ∧ x r < boxCellUpper a b N α r := mem_openBox_iff
end BoxCell
theorem pairwise_disjoint_boxCellBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ r, a r < b r)
    (N : Fin d → ℕ) : Pairwise fun α β : (∀ r : Fin d, Fin (N r)) ↦
      Disjoint (boxCellBox a b N α : Set (EuclideanSpace ℝ (Fin d))) ↑(boxCellBox a b N β) := by
  intro α β hne; rw [Set.disjoint_left]; intro x hxα hxβ; obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
  have h1 := (mem_boxCellBox_iff ..).mp hxα r; have h2 := (mem_boxCellBox_iff ..).mp hxβ r
  simp only [boxCellUpper_def, boxCellLower_def] at h1 h2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr) with h | h <;>
    linarith [h1.1, h1.2, h2.1, h2.2, uniformMeshNode_le_of_lt (hab r).le (N r) h]

theorem volume_hyperplane_eq_zero {d : ℕ} (r : Fin d) (c : ℝ) : volume
    {x : EuclideanSpace ℝ (Fin d) | x r = c} = 0 :=
  (PiLp.volume_preserving_toLp (Fin d)).measure_preimage (s := {x | x r = c}) (by measurability) ▸
    Measure.pi_hyperplane (fun _ : Fin d ↦ (volume : Measure ℝ)) r c
section BoxPartition
variable {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ r, a r < b r) {N : Fin d → ℕ} (hN : ∀ r, 1 ≤ N r)
include hab hN
theorem boxCellLower_lt_boxCellUpper (α) (r : Fin d) : boxCellLower a b N α r <
    boxCellUpper a b N α r := (lt_add_of_pos_right _ (div_pos (sub_pos.mpr (hab r))
  (Nat.cast_pos.mpr (hN r)))).trans_eq (uniformMeshNode_succ (a r) (b r) (N r) (α r).val).symm

theorem boxCellBox_le_openBox (α : ∀ r : Fin d, Fin (N r)) : boxCellBox a b N α ≤ openBox a b := by
  intro x hx; rw [mem_boxCellBox_iff] at hx; rw [mem_openBox_iff]; intro r
  exact ⟨(uniformMeshNode_mem_Icc (hab r).le (hN r) (α r).isLt.le).1.trans_lt (hx r).1,
    (hx r).2.trans_le (uniformMeshNode_mem_Icc (hab r).le (hN r) (α r).isLt).2⟩

theorem volume_openBox_sdiff_iUnion_boxCellBox : volume (↑(openBox a b) \ ⋃ α :
    (∀ r : Fin d, Fin (N r)), (boxCellBox a b N α : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
  refine measure_mono_null (fun x ⟨hxO, hxU⟩ ↦ ?_) (measure_iUnion_null fun r ↦
    measure_iUnion_null fun (m : Fin (N r)) ↦ volume_hyperplane_eq_zero r
      (uniformMeshNode (a r) (b r) (N r) m.val))
  by_contra hnot; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot
  have hcoord : ∀ r : Fin d, ∃ j : Fin (N r), uniformMeshNode (a r) (b r) (N r) j.val < x r ∧
      x r < uniformMeshNode (a r) (b r) (N r) (j.val + 1) := fun r ↦ by
    let h := (b r - a r) / (N r : ℝ); let m := Nat.floor ((x r - a r) / h)
    have hh : 0 < h := div_pos (sub_pos.mpr (hab r)) (Nat.cast_pos.mpr (hN r))
    have hp := div_nonneg (sub_nonneg.mpr (mem_openBox_iff.mp hxO r).1.le) hh.le
    have hm : m < N r := Nat.cast_lt.mp <| (Nat.floor_le hp).trans_lt <| by
      rw [div_lt_iff₀ hh]; linarith [(mem_openBox_iff.mp hxO r).2,
        mul_div_cancel₀ (b r - a r) (Nat.cast_pos.mpr (hN r)).ne']
    refine ⟨⟨m, hm⟩, lt_of_le_of_ne ?_ (Ne.symm (hnot r ⟨m, hm⟩)), ?_⟩ <;> rw [uniformMeshNode_def]
      <;> [linarith [(le_div_iff₀ hh).mp (Nat.floor_le hp)];
        (push_cast; linarith [(div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((x r - a r) / h))])]
  choose α hα using hcoord; exact hxU <| Set.mem_iUnion.mpr ⟨α, (mem_boxCellBox_iff ..).mpr hα⟩

theorem openBox_ae_eq_iUnion_boxCellBox : (⋃ α : (∀ r : Fin d, Fin (N r)),
    (boxCellBox a b N α : Set (EuclideanSpace ℝ (Fin d)))) =ᵐ[volume] ↑(openBox a b) :=
  ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr (Set.iUnion_subset fun α ↦ SetLike.coe_subset_coe.mpr
    (boxCellBox_le_openBox hab hN α))]; simp, volume_openBox_sdiff_iUnion_boxCellBox hab hN⟩

theorem setIntegral_openBox_eq_sum_boxCellBox {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf :
    IntegrableOn f ↑(openBox a b) volume) : ∫ x in ↑(openBox a b), f x = ∑ α, ∫ x in
    ↑(boxCellBox a b N α), f x := (setIntegral_congr_set (openBox_ae_eq_iUnion_boxCellBox hab
  hN)).symm.trans <| integral_iUnion_fintype (fun α ↦ (boxCellBox a b N α).isOpen.measurableSet)
  (pairwise_disjoint_boxCellBox hab N) fun α ↦ hf.mono_set (boxCellBox_le_openBox hab hN α)

theorem integrableOn_openBox_of_boxCellBox {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ α,
    IntegrableOn f ↑(boxCellBox a b N α) volume) : IntegrableOn f ↑(openBox a b) volume :=
  (integrableOn_finite_iUnion.mpr hf).congr_set_ae (openBox_ae_eq_iUnion_boxCellBox hab hN).symm
end BoxPartition
theorem closure_openBox_eq {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ r, a r < b r) :
    closure ↑(openBox a b) = {x : EuclideanSpace ℝ (Fin d) | ∀ r, a r ≤ x r ∧ x r ≤ b r} := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toHomeomorph
  rw [show (openBox a b : Set (EuclideanSpace ℝ (Fin d))) = e ⁻¹' (Set.univ.pi fun r ↦
    Set.Ioo (a r) (b r)) from by ext; simp [e, Set.mem_pi], ← e.preimage_closure, closure_pi_set]
  ext; simpa [e, Set.mem_pi] using forall_congr' fun r ↦ by rw [closure_Ioo (hab r).ne]; rfl

theorem eq_zero_on_open_of_continuousOn_nonneg_integral_eq_zero {d : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : ContinuousOn f ↑U) (hf_nn : ∀ x ∈ ↑U, 0 ≤ f x) (hf_int : IntegrableOn f ↑U volume)
    (hf_zero : ∫ x in ↑U, f x = 0) : ∀ x ∈ ↑U, f x = 0 := fun x hx ↦ by_contra fun hne ↦
  ((hf_cont.isOpen_inter_preimage U.isOpen isOpen_ne).measure_pos volume ⟨x, hx, hne⟩).ne' <| by
    simpa [Filter.EventuallyEq, ae_restrict_iff' U.isOpen.measurableSet, ae_iff, not_imp,
      Set.inter_def] using (setIntegral_eq_zero_iff_of_nonneg_ae ((ae_restrict_mem
      U.isOpen.measurableSet).mono hf_nn) hf_int).mp hf_zero
end FiniteElement
end
