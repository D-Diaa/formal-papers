module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# $\psi$-Riemann–Liouville and $\psi$-Caputo Fractional Calculus

Develops left-sided $\psi$-Riemann–Liouville fractional integrals and derivatives and $\psi$-Caputo
fractional derivatives with respect to a strictly increasing $C^1$ scale $\psi$ on real normed and
Banach spaces $E$, extending `PaperLib.Analysis.SpecialFunctions.RiemannLiouville` and
`PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall`.

## Main declarations

- `FractionalCalculus.psiRiemannLiouvilleIntegral`,
  `FractionalCalculus.PsiRiemannLiouvilleIntegrable`,
  `FractionalCalculus.psiRiemannLiouvilleDeriv`, `FractionalCalculus.psiCaputoDeriv`,
  `FractionalCalculus.IsFractionalScale`, `FractionalCalculus.scaleInv`.
- `FractionalCalculus.psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral`,
  `FractionalCalculus.psiRiemannLiouvilleIntegrable_of_continuousOn`,
  `FractionalCalculus.norm_psiRiemannLiouvilleIntegral_le`,
  `FractionalCalculus.continuousOn_psiRiemannLiouvilleIntegral`,
  `FractionalCalculus.psiRiemannLiouvilleIntegral_sub_rpow`,
  `FractionalCalculus.psiRiemannLiouvilleIntegral_const`,
  `FractionalCalculus.psiCaputoDeriv_sub_rpow`,
  `FractionalCalculus.psiCaputoDeriv_max_zero_sub_rpow_smul`.
- `FractionalCalculus.psiRiemannLiouvilleIntegral_psiRiemannLiouvilleIntegral`,
  `FractionalCalculus.psiRiemannLiouvilleDeriv_psiRiemannLiouvilleIntegral`,
  `FractionalCalculus.psiCaputoDeriv_eq_psiRiemannLiouvilleDeriv_sub`,
  `FractionalCalculus.psiRiemannLiouvilleIntegral_psiCaputoDeriv`,
  `FractionalCalculus.eqOn_of_psiRiemannLiouvilleIntegral_eqOn_zero`,
  `FractionalCalculus.psiRiemannLiouvilleDeriv_sub_eqOn_iff_eq_add_psiIntegral`,
  `FractionalCalculus.psiRiemannLiouvilleDeriv_sub_eq_psiCaputoDeriv`,
  `FractionalCalculus.psiFractionalGronwall_le`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace FractionalCalculus

/-! ### 1. Definitions and Algebraic API -/

section PsiDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided $\psi$-Riemann–Liouville fractional integral of order $\alpha$ anchored at $a$. -/
@[expose]
noncomputable def psiRiemannLiouvilleIntegral (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∫ t in Ioo a x, (((ψ x - ψ t) ^ (α - 1) / Real.Gamma α) * deriv ψ t) • f t

/-- Definitional unfolding of `FractionalCalculus.psiRiemannLiouvilleIntegral`. -/
lemma psiRiemannLiouvilleIntegral_def (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    psiRiemannLiouvilleIntegral α a ψ f x =
      ∫ t in Ioo a x, (((ψ x - ψ t) ^ (α - 1) / Real.Gamma α) * deriv ψ t) • f t := rfl

/-- Integrability predicate for the left-sided $\psi$-Riemann–Liouville fractional integral. -/
@[expose]
def PsiRiemannLiouvilleIntegrable (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) : Prop :=
  IntegrableOn (fun t ↦ (((ψ x - ψ t) ^ (α - 1) / Real.Gamma α) * deriv ψ t) • f t) (Ioo a x)

theorem psiRiemannLiouvilleIntegrable_iff {α a : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E} {x : ℝ} :
    PsiRiemannLiouvilleIntegrable α a ψ f x ↔
      IntegrableOn (fun t ↦ (((ψ x - ψ t) ^ (α - 1) / Real.Gamma α) * deriv ψ t) • f t)
        (Ioo a x) := Iff.rfl

/-- Left-sided $\psi$-Riemann–Liouville fractional derivative of order $\alpha$ anchored at $a$
(first-order formula for $0 < \alpha < 1$). -/
@[expose]
noncomputable def psiRiemannLiouvilleDeriv (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) : E :=
  (deriv ψ x)⁻¹ • deriv (psiRiemannLiouvilleIntegral (1 - α) a ψ f) x

/-- Definitional unfolding of `FractionalCalculus.psiRiemannLiouvilleDeriv`. -/
lemma psiRiemannLiouvilleDeriv_def (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    psiRiemannLiouvilleDeriv α a ψ f x =
      (deriv ψ x)⁻¹ • deriv (psiRiemannLiouvilleIntegral (1 - α) a ψ f) x := rfl

/-- Left-sided $\psi$-Caputo fractional derivative of order $\alpha$ anchored at $a$
(first-order formula for $0 < \alpha < 1$). -/
@[expose]
noncomputable def psiCaputoDeriv (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) : E :=
  psiRiemannLiouvilleIntegral (1 - α) a ψ (fun t ↦ (deriv ψ t)⁻¹ • deriv f t) x

/-- Definitional unfolding of `FractionalCalculus.psiCaputoDeriv`. -/
lemma psiCaputoDeriv_def (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    psiCaputoDeriv α a ψ f x =
      psiRiemannLiouvilleIntegral (1 - α) a ψ (fun t ↦ (deriv ψ t)⁻¹ • deriv f t) x := rfl

theorem psiRiemannLiouvilleIntegrable_of_le {α a x : ℝ} (h : x ≤ a) (ψ : ℝ → ℝ) (f : ℝ → E) :
    PsiRiemannLiouvilleIntegrable α a ψ f x := by
  rw [psiRiemannLiouvilleIntegrable_iff, Ioo_eq_empty_of_le h]; exact integrableOn_empty

theorem psiRiemannLiouvilleIntegrable_same (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) :
    PsiRiemannLiouvilleIntegrable α a ψ f a := psiRiemannLiouvilleIntegrable_of_le le_rfl ψ f

theorem psiRiemannLiouvilleIntegrable_zero (α a : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    PsiRiemannLiouvilleIntegrable α a ψ (0 : ℝ → E) x := by simp [PsiRiemannLiouvilleIntegrable]

theorem PsiRiemannLiouvilleIntegrable.neg {α a x : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hf : PsiRiemannLiouvilleIntegrable α a ψ f x) :
    PsiRiemannLiouvilleIntegrable α a ψ (-f) x := by
  rw [psiRiemannLiouvilleIntegrable_iff] at hf ⊢; simp_rw [Pi.neg_apply, smul_neg]
  exact Integrable.neg hf

theorem PsiRiemannLiouvilleIntegrable.smul {α a x : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E} (c : ℝ)
    (hf : PsiRiemannLiouvilleIntegrable α a ψ f x) :
    PsiRiemannLiouvilleIntegrable α a ψ (c • f) x := by
  rw [psiRiemannLiouvilleIntegrable_iff] at hf ⊢; simp_rw [Pi.smul_apply, smul_comm _ c]
  exact Integrable.smul c hf

theorem PsiRiemannLiouvilleIntegrable.add {α a x : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (hf : PsiRiemannLiouvilleIntegrable α a ψ f x) (hg : PsiRiemannLiouvilleIntegrable α a ψ g x) :
    PsiRiemannLiouvilleIntegrable α a ψ (f + g) x := by
  rw [psiRiemannLiouvilleIntegrable_iff] at hf hg ⊢; simp_rw [Pi.add_apply, smul_add]
  exact Integrable.add hf hg

theorem PsiRiemannLiouvilleIntegrable.sub {α a x : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (hf : PsiRiemannLiouvilleIntegrable α a ψ f x) (hg : PsiRiemannLiouvilleIntegrable α a ψ g x) :
    PsiRiemannLiouvilleIntegrable α a ψ (f - g) x := by
  rw [psiRiemannLiouvilleIntegrable_iff] at hf hg ⊢; simp_rw [Pi.sub_apply, smul_sub]
  exact Integrable.sub hf hg

theorem PsiRiemannLiouvilleIntegrable.congr {α a x : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (h : EqOn f g (Ioo a x)) (hf : PsiRiemannLiouvilleIntegrable α a ψ f x) :
    PsiRiemannLiouvilleIntegrable α a ψ g x :=
  (psiRiemannLiouvilleIntegrable_iff.mp hf).congr_fun (fun _ ht ↦ by dsimp; rw [h ht])
    measurableSet_Ioo

@[grind =] theorem psiRiemannLiouvilleIntegrable_id (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    PsiRiemannLiouvilleIntegrable α a id f x ↔ RiemannLiouvilleIntegrable α a f x := by
  simp [PsiRiemannLiouvilleIntegrable, riemannLiouvilleIntegrable_iff]

theorem psiRiemannLiouvilleIntegral_congr {α a x : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (h : EqOn f g (Ioo a x)) :
    psiRiemannLiouvilleIntegral α a ψ f x = psiRiemannLiouvilleIntegral α a ψ g x :=
  setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [h ht]

@[grind =] theorem psiRiemannLiouvilleIntegral_of_le {α a x : ℝ} (h : x ≤ a) (ψ : ℝ → ℝ)
    (f : ℝ → E) : psiRiemannLiouvilleIntegral α a ψ f x = 0 := by
  rw [psiRiemannLiouvilleIntegral_def, Ioo_eq_empty_of_le h, setIntegral_empty]

@[simp, grind =] theorem psiRiemannLiouvilleIntegral_same (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) :
    psiRiemannLiouvilleIntegral α a ψ f a = 0 := psiRiemannLiouvilleIntegral_of_le le_rfl ψ f

@[simp, grind =] theorem psiRiemannLiouvilleIntegral_zero (α a : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    psiRiemannLiouvilleIntegral α a ψ (0 : ℝ → E) x = 0 := by simp [psiRiemannLiouvilleIntegral_def]

@[simp, grind =] theorem psiRiemannLiouvilleIntegral_neg (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E)
    (x : ℝ) : psiRiemannLiouvilleIntegral α a ψ (-f) x = -psiRiemannLiouvilleIntegral α a ψ f x :=
  by simp [psiRiemannLiouvilleIntegral_def, integral_neg]

@[simp, grind =] theorem psiRiemannLiouvilleIntegral_const_smul (α a c : ℝ) (ψ : ℝ → ℝ)
    (f : ℝ → E) (x : ℝ) :
    psiRiemannLiouvilleIntegral α a ψ (c • f) x = c • psiRiemannLiouvilleIntegral α a ψ f x := by
  rw [psiRiemannLiouvilleIntegral_def, psiRiemannLiouvilleIntegral_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ smul_comm _ c _

theorem psiRiemannLiouvilleIntegral_add {α a x : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (hf : PsiRiemannLiouvilleIntegrable α a ψ f x) (hg : PsiRiemannLiouvilleIntegrable α a ψ g x) :
    psiRiemannLiouvilleIntegral α a ψ (f + g) x =
      psiRiemannLiouvilleIntegral α a ψ f x + psiRiemannLiouvilleIntegral α a ψ g x := by
  simp only [psiRiemannLiouvilleIntegral_def, Pi.add_apply, smul_add]; exact integral_add hf hg

theorem psiRiemannLiouvilleIntegral_sub {α a x : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (hf : PsiRiemannLiouvilleIntegrable α a ψ f x) (hg : PsiRiemannLiouvilleIntegrable α a ψ g x) :
    psiRiemannLiouvilleIntegral α a ψ (f - g) x =
      psiRiemannLiouvilleIntegral α a ψ f x - psiRiemannLiouvilleIntegral α a ψ g x := by
  simp only [psiRiemannLiouvilleIntegral_def, Pi.sub_apply, smul_sub]; exact integral_sub hf hg

@[simp, grind =] theorem psiRiemannLiouvilleIntegral_id (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    psiRiemannLiouvilleIntegral α a id f x = riemannLiouvilleIntegral α a f x := by
  simp [psiRiemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]

@[simp, grind =] theorem psiRiemannLiouvilleIntegral_one (a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E)
    (x : ℝ) : psiRiemannLiouvilleIntegral 1 a ψ f x = ∫ t in Ioo a x, deriv ψ t • f t := by
  simp [psiRiemannLiouvilleIntegral_def]

@[grind =] theorem psiRiemannLiouvilleDeriv_of_lt {α a x : ℝ} (h : x < a) (ψ : ℝ → ℝ)
    (f : ℝ → E) : psiRiemannLiouvilleDeriv α a ψ f x = 0 := by
  have hev := eventuallyEq_of_mem (Iio_mem_nhds h) fun _ hy ↦
    psiRiemannLiouvilleIntegral_of_le (α := 1 - α) (mem_Iio.mp hy).le ψ f
  rw [psiRiemannLiouvilleDeriv_def, hev.deriv_eq, deriv_const, smul_zero]

@[simp, grind =] theorem psiRiemannLiouvilleDeriv_zero (α a : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    psiRiemannLiouvilleDeriv α a ψ (0 : ℝ → E) x = 0 := by
  rw [psiRiemannLiouvilleDeriv_def, show psiRiemannLiouvilleIntegral (1 - α) a ψ (0 : ℝ → E) = 0
    from funext (psiRiemannLiouvilleIntegral_zero (1 - α) a ψ), Pi.zero_def, deriv_const, smul_zero]

@[simp, grind =] theorem psiRiemannLiouvilleDeriv_neg (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    psiRiemannLiouvilleDeriv α a ψ (-f) x = -psiRiemannLiouvilleDeriv α a ψ f x := by
  rw [psiRiemannLiouvilleDeriv_def, psiRiemannLiouvilleDeriv_def,
    show psiRiemannLiouvilleIntegral (1 - α) a ψ (-f) = -psiRiemannLiouvilleIntegral (1 - α) a ψ f
      from funext (psiRiemannLiouvilleIntegral_neg (1 - α) a ψ f), deriv.neg, smul_neg]

@[simp, grind =] theorem psiRiemannLiouvilleDeriv_const_smul (α a c : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E)
    (x : ℝ) : psiRiemannLiouvilleDeriv α a ψ (c • f) x = c • psiRiemannLiouvilleDeriv α a ψ f x :=
  by rw [psiRiemannLiouvilleDeriv_def, psiRiemannLiouvilleDeriv_def, show
    psiRiemannLiouvilleIntegral (1 - α) a ψ (c • f) = c • psiRiemannLiouvilleIntegral (1 - α) a ψ f
      from funext (psiRiemannLiouvilleIntegral_const_smul (1 - α) a c ψ f),
    deriv_const_smul_field, smul_comm]

theorem psiRiemannLiouvilleDeriv_congr {α a b x : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (hx : x ∈ Ioo a b) (h : EqOn f g (Ioo a b)) :
    psiRiemannLiouvilleDeriv α a ψ f x = psiRiemannLiouvilleDeriv α a ψ g x := by
  have hev := eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy ↦
    psiRiemannLiouvilleIntegral_congr (α := 1 - α) (ψ := ψ) (h.mono (Ioo_subset_Ioo_right hy.2.le))
  rw [psiRiemannLiouvilleDeriv_def, psiRiemannLiouvilleDeriv_def, hev.deriv_eq]

@[simp, grind =] theorem psiRiemannLiouvilleDeriv_id (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    psiRiemannLiouvilleDeriv α a id f x = riemannLiouvilleDeriv α a f x := by
  rw [psiRiemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def, deriv_id, inv_one, one_smul]
  congr 1; ext y; exact psiRiemannLiouvilleIntegral_id (1 - α) a f y

/-- Kernel integral form of `psiCaputoDeriv` when $\psi'$ does not vanish on $(a, x)$. -/
theorem psiCaputoDeriv_eq_integral {α a x : ℝ} {ψ : ℝ → ℝ}
    (hψ : ∀ t ∈ Ioo a x, deriv ψ t ≠ 0) (f : ℝ → E) :
    psiCaputoDeriv α a ψ f x =
      ∫ t in Ioo a x, ((ψ x - ψ t) ^ (-α) / Real.Gamma (1 - α)) • deriv f t := by
  rw [psiCaputoDeriv_def, psiRiemannLiouvilleIntegral_def]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
    rw [show (1 - α) - 1 = -α by ring, smul_smul, mul_assoc, mul_inv_cancel₀ (hψ t ht), mul_one]

theorem psiCaputoDeriv_congr {α a x : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E} (h : EqOn f g (Ioo a x)) :
    psiCaputoDeriv α a ψ f x = psiCaputoDeriv α a ψ g x :=
  psiRiemannLiouvilleIntegral_congr fun t ht ↦ by
    rw [(eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) h).deriv_eq]

@[grind =] theorem psiCaputoDeriv_of_le {α a x : ℝ} (h : x ≤ a) (ψ : ℝ → ℝ) (f : ℝ → E) :
    psiCaputoDeriv α a ψ f x = 0 := psiRiemannLiouvilleIntegral_of_le h ψ _

@[simp, grind =] theorem psiCaputoDeriv_same (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) :
    psiCaputoDeriv α a ψ f a = 0 := psiCaputoDeriv_of_le le_rfl ψ f

@[simp] theorem psiCaputoDeriv_const (α a : ℝ) (ψ : ℝ → ℝ) (c : E) (x : ℝ) :
    psiCaputoDeriv α a ψ (fun _ ↦ c) x = 0 := by
  rw [psiCaputoDeriv_def, show (fun t ↦ (deriv ψ t)⁻¹ • deriv (fun _ : ℝ ↦ c) t) = 0 from
    funext fun t ↦ by simp [deriv_const], psiRiemannLiouvilleIntegral_zero]

@[simp, grind =] theorem psiCaputoDeriv_zero (α a : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    psiCaputoDeriv α a ψ (0 : ℝ → E) x = 0 := psiCaputoDeriv_const α a ψ 0 x

@[simp, grind =] theorem psiCaputoDeriv_neg (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    psiCaputoDeriv α a ψ (-f) x = -psiCaputoDeriv α a ψ f x := by
  rw [psiCaputoDeriv_def, psiCaputoDeriv_def, show (fun t ↦ (deriv ψ t)⁻¹ • deriv (-f) t) =
    -(fun t ↦ (deriv ψ t)⁻¹ • deriv f t) from funext fun t ↦ by
      rw [Pi.neg_apply, deriv.neg, smul_neg], psiRiemannLiouvilleIntegral_neg]

@[simp, grind =] theorem psiCaputoDeriv_const_smul (α a c : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    psiCaputoDeriv α a ψ (c • f) x = c • psiCaputoDeriv α a ψ f x := by
  rw [psiCaputoDeriv_def, psiCaputoDeriv_def, show (fun t ↦ (deriv ψ t)⁻¹ • deriv (c • f) t) =
    c • (fun t ↦ (deriv ψ t)⁻¹ • deriv f t) from funext fun t ↦ by
      rw [Pi.smul_apply, deriv_const_smul_field, smul_comm], psiRiemannLiouvilleIntegral_const_smul]

theorem psiCaputoDeriv_add {α a x : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (hf_diff : ∀ t ∈ Ioo a x, DifferentiableAt ℝ f t)
    (hg_diff : ∀ t ∈ Ioo a x, DifferentiableAt ℝ g t)
    (hf_int : PsiRiemannLiouvilleIntegrable (1 - α) a ψ (fun t ↦ (deriv ψ t)⁻¹ • deriv f t) x)
    (hg_int : PsiRiemannLiouvilleIntegrable (1 - α) a ψ (fun t ↦ (deriv ψ t)⁻¹ • deriv g t) x) :
    psiCaputoDeriv α a ψ (f + g) x = psiCaputoDeriv α a ψ f x + psiCaputoDeriv α a ψ g x := by
  rw [psiCaputoDeriv_def, psiCaputoDeriv_def, psiCaputoDeriv_def,
    ← psiRiemannLiouvilleIntegral_add hf_int hg_int]
  exact psiRiemannLiouvilleIntegral_congr fun t ht ↦ by
    rw [Pi.add_apply, deriv_add (hf_diff t ht) (hg_diff t ht), smul_add]

theorem psiCaputoDeriv_sub {α a x : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (hf_diff : ∀ t ∈ Ioo a x, DifferentiableAt ℝ f t)
    (hg_diff : ∀ t ∈ Ioo a x, DifferentiableAt ℝ g t)
    (hf_int : PsiRiemannLiouvilleIntegrable (1 - α) a ψ (fun t ↦ (deriv ψ t)⁻¹ • deriv f t) x)
    (hg_int : PsiRiemannLiouvilleIntegrable (1 - α) a ψ (fun t ↦ (deriv ψ t)⁻¹ • deriv g t) x) :
    psiCaputoDeriv α a ψ (f - g) x = psiCaputoDeriv α a ψ f x - psiCaputoDeriv α a ψ g x := by
  rw [psiCaputoDeriv_def, psiCaputoDeriv_def, psiCaputoDeriv_def,
    ← psiRiemannLiouvilleIntegral_sub hf_int hg_int]
  exact psiRiemannLiouvilleIntegral_congr fun t ht ↦ by
    rw [Pi.sub_apply, deriv_sub (hf_diff t ht) (hg_diff t ht), smul_sub]

@[simp, grind =] theorem psiCaputoDeriv_id (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    psiCaputoDeriv α a id f x = caputoDeriv α a f x := by
  rw [psiCaputoDeriv_def, caputoDeriv_def, psiRiemannLiouvilleIntegral_id]; simp
end PsiDefs

/-! ### 2. Admissible Scale Functions and Inverse Scale -/

section ScaleFunctions

/-- A scale function $\psi : \mathbb{R} \to \mathbb{R}$ is admissible on $[a, b]$ when $\psi$ is
differentiable on $[a, b]$, $\psi'$ is continuous on $[a, b]$, and $\psi'(t) > 0$ on $[a, b]$. -/
@[expose]
def IsFractionalScale (ψ : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ t ∈ Icc a b, DifferentiableAt ℝ ψ t) ∧ ContinuousOn (deriv ψ) (Icc a b) ∧
    (∀ t ∈ Icc a b, 0 < deriv ψ t)

theorem isFractionalScale_iff {ψ : ℝ → ℝ} {a b : ℝ} :
    IsFractionalScale ψ a b ↔ (∀ t ∈ Icc a b, DifferentiableAt ℝ ψ t) ∧
      ContinuousOn (deriv ψ) (Icc a b) ∧ (∀ t ∈ Icc a b, 0 < deriv ψ t) := Iff.rfl

theorem IsFractionalScale.differentiableAt {ψ : ℝ → ℝ} {a b : ℝ}
    (hψ : IsFractionalScale ψ a b) {t : ℝ} (ht : t ∈ Icc a b) : DifferentiableAt ℝ ψ t := hψ.1 t ht

theorem IsFractionalScale.continuousOn_deriv {ψ : ℝ → ℝ} {a b : ℝ}
    (hψ : IsFractionalScale ψ a b) : ContinuousOn (deriv ψ) (Icc a b) := hψ.2.1

theorem IsFractionalScale.deriv_pos {ψ : ℝ → ℝ} {a b : ℝ}
    (hψ : IsFractionalScale ψ a b) (t : ℝ) (ht : t ∈ Icc a b) : 0 < deriv ψ t := hψ.2.2 t ht

theorem IsFractionalScale.deriv_ne_zero {ψ : ℝ → ℝ} {a b : ℝ}
    (hψ : IsFractionalScale ψ a b) {t : ℝ} (ht : t ∈ Icc a b) : deriv ψ t ≠ 0 :=
  (hψ.deriv_pos t ht).ne'

theorem IsFractionalScale.continuousOn {ψ : ℝ → ℝ} {a b : ℝ}
    (hψ : IsFractionalScale ψ a b) : ContinuousOn ψ (Icc a b) :=
  fun _ ht ↦ (hψ.differentiableAt ht).continuousAt.continuousWithinAt

theorem IsFractionalScale.mono {ψ : ℝ → ℝ} {a b c d : ℝ}
    (hψ : IsFractionalScale ψ a b) (hsub : Icc c d ⊆ Icc a b) : IsFractionalScale ψ c d :=
  ⟨fun _ ht ↦ hψ.differentiableAt (hsub ht), hψ.continuousOn_deriv.mono hsub,
    fun t ht ↦ hψ.deriv_pos t (hsub ht)⟩

theorem IsFractionalScale.strictMonoOn {ψ : ℝ → ℝ} {a b : ℝ}
    (hψ : IsFractionalScale ψ a b) : StrictMonoOn ψ (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) hψ.continuousOn
    fun t ht ↦ hψ.deriv_pos t (interior_subset ht)

theorem IsFractionalScale.injOn {ψ : ℝ → ℝ} {a b : ℝ}
    (hψ : IsFractionalScale ψ a b) : InjOn ψ (Icc a b) := hψ.strictMonoOn.injOn

theorem IsFractionalScale.image_Ioo {ψ : ℝ → ℝ} {a b : ℝ}
    (hψ : IsFractionalScale ψ a b) (hab : a ≤ b) : ψ '' Ioo a b = Ioo (ψ a) (ψ b) :=
  hψ.continuousOn.image_Ioo_of_strictMonoOn hab hψ.strictMonoOn

theorem IsFractionalScale.image_Icc {ψ : ℝ → ℝ} {a b : ℝ}
    (hψ : IsFractionalScale ψ a b) (hab : a ≤ b) : ψ '' Icc a b = Icc (ψ a) (ψ b) :=
  hψ.continuousOn.image_Icc_of_monotoneOn hab hψ.strictMonoOn.monotoneOn

/-- The identity map `id` is an admissible scale on every interval $[a, b]$. -/
theorem isFractionalScale_id (a b : ℝ) : IsFractionalScale id a b := by
  have hder : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := funext fun t ↦ deriv_id t
  exact ⟨fun _ _ ↦ differentiableAt_id, by rw [hder]; exact continuousOn_const,
    fun _ _ ↦ by rw [hder]; exact zero_lt_one⟩

/-- Any affine map $t \mapsto c t + d$ ($c > 0$) is an admissible scale on $[a, b]$. -/
theorem isFractionalScale_affine {c : ℝ} (hc : 0 < c) (d a b : ℝ) :
    IsFractionalScale (fun t ↦ c * t + d) a b := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ c * s + d) c t := fun t ↦ by
    simpa only [mul_one, add_zero] using
      HasDerivAt.fun_add ((hasDerivAt_id' t).const_mul c) (hasDerivAt_const t d)
  have hder : deriv (fun t : ℝ ↦ c * t + d) = fun _ ↦ c := funext fun t ↦ (hd t).deriv
  exact ⟨fun t _ ↦ (hd t).differentiableAt,
    by rw [hder]; exact continuousOn_const, fun _ _ ↦ by rw [hder]; exact hc⟩

/-- The exponential map `Real.exp` is an admissible scale on every interval $[a, b]$. -/
theorem isFractionalScale_exp (a b : ℝ) : IsFractionalScale Real.exp a b :=
  ⟨fun _ _ ↦ Real.differentiableAt_exp, Real.continuous_exp.continuousOn.congr fun _ _ ↦ by simp,
    fun t _ ↦ by rw [Real.deriv_exp]; exact Real.exp_pos t⟩

/-- The shifted square-root scale $t \mapsto \sqrt{t + c}$ is admissible on $[a, b]$ whenever
$0 < a + c$. -/
theorem isFractionalScale_sqrt_add {a b c : ℝ} (hac : 0 < a + c) :
    IsFractionalScale (fun t ↦ Real.sqrt (t + c)) a b := by
  have hderiv : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ Real.sqrt (s + c)) (1 / (2 * Real.sqrt (t + c))) t := fun t ht ↦ by
    simpa [add_zero] using
      HasDerivAt.sqrt ((hasDerivAt_id' t).fun_add (hasDerivAt_const t c)) (by linarith [ht.1])
  exact ⟨fun t ht ↦ (hderiv t ht).differentiableAt, (continuousOn_const.div
    (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_id.add continuousOn_const))) fun t ht ↦ mul_ne_zero two_ne_zero
      (Real.sqrt_pos.mpr (by dsimp; linarith [ht.1])).ne').congr fun t ht ↦ (hderiv t ht).deriv,
    fun t ht ↦ by rw [(hderiv t ht).deriv]; exact one_div_pos.mpr (mul_pos two_pos
      (Real.sqrt_pos.mpr (by linarith [ht.1])))⟩

/-- The shifted square-root scale $t \mapsto \sqrt{t + 1}$ is admissible on $[0, b]$. -/
theorem isFractionalScale_sqrt_shift (b : ℝ) :
    IsFractionalScale (fun t ↦ Real.sqrt (t + 1)) 0 b :=
  isFractionalScale_sqrt_add (by linarith)

/-- Inverse scale function $\psi^{-1}$ on $[a, b]$, defined as `Function.invFunOn ψ (Icc a b)`. -/
@[expose]
noncomputable def scaleInv (ψ : ℝ → ℝ) (a b : ℝ) : ℝ → ℝ := Function.invFunOn ψ (Icc a b)

/-- Definitional unfolding of `FractionalCalculus.scaleInv`. -/
lemma scaleInv_def (ψ : ℝ → ℝ) (a b : ℝ) : scaleInv ψ a b = Function.invFunOn ψ (Icc a b) := rfl

theorem scaleInv_mem {ψ : ℝ → ℝ} {a b u : ℝ} (hu : u ∈ ψ '' Icc a b) :
    scaleInv ψ a b u ∈ Icc a b := Function.invFunOn_mem hu

theorem IsFractionalScale.scaleInv_mem_Icc {ψ : ℝ → ℝ} {a b u : ℝ}
    (hψ : IsFractionalScale ψ a b) (hab : a ≤ b) (hu : u ∈ Icc (ψ a) (ψ b)) :
    scaleInv ψ a b u ∈ Icc a b := by rw [← hψ.image_Icc hab] at hu; exact scaleInv_mem hu

theorem comp_scaleInv {ψ : ℝ → ℝ} {a b u : ℝ}
    (hψ : IsFractionalScale ψ a b) (hab : a ≤ b) (hu : u ∈ Icc (ψ a) (ψ b)) :
    ψ (scaleInv ψ a b u) = u := by rw [← hψ.image_Icc hab] at hu; exact Function.invFunOn_eq hu

theorem scaleInv_comp {ψ : ℝ → ℝ} {a b t : ℝ}
    (hψ : IsFractionalScale ψ a b) (ht : t ∈ Icc a b) : scaleInv ψ a b (ψ t) = t :=
  hψ.injOn (Function.invFunOn_apply_mem ht) ht (Function.invFunOn_apply_eq ht)

theorem IsFractionalScale.scaleInv_mem_Ioo {ψ : ℝ → ℝ} {a b u : ℝ}
    (hψ : IsFractionalScale ψ a b) (hab : a ≤ b) (hu : u ∈ Ioo (ψ a) (ψ b)) :
    scaleInv ψ a b u ∈ Ioo a b := by
  have hmem := hψ.scaleInv_mem_Icc hab (Ioo_subset_Icc_self hu)
  have hψeq := comp_scaleInv hψ hab (Ioo_subset_Icc_self hu)
  exact ⟨lt_of_le_of_ne hmem.1 fun heq ↦ hu.1.ne (by rw [← heq] at hψeq; exact hψeq),
    lt_of_le_of_ne hmem.2 fun heq ↦ hu.2.ne (by rw [heq] at hψeq; exact hψeq.symm)⟩

theorem scaleInv_id {a b u : ℝ} (hu : u ∈ Icc a b) : scaleInv id a b u = u :=
  scaleInv_comp (isFractionalScale_id a b) hu

/-- Continuity of `scaleInv ψ a b` on $[\psi(a), \psi(b)]$. -/
theorem continuousOn_scaleInv {ψ : ℝ → ℝ} {a b : ℝ}
    (hψ : IsFractionalScale ψ a b) (hab : a ≤ b) :
    ContinuousOn (scaleInv ψ a b) (Icc (ψ a) (ψ b)) := by
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : Icc a b ≃ Icc (ψ a) (ψ b) :=
    { toFun := fun t ↦ ⟨ψ t.1, hψ.image_Icc hab ▸ mem_image_of_mem ψ t.2⟩
      invFun := fun u ↦ ⟨scaleInv ψ a b u.1, hψ.scaleInv_mem_Icc hab u.2⟩
      left_inv := fun t ↦ Subtype.ext (scaleInv_comp hψ t.2)
      right_inv := fun u ↦ Subtype.ext (comp_scaleInv hψ hab u.2) }
  have he : Continuous e :=
    (continuousOn_iff_continuous_domRestrict.mp hψ.continuousOn).subtype_mk _
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtype_val.comp he.continuous_symm_of_equiv_compact_to_t2)

/-- Pointwise differentiability of `scaleInv ψ a b` on $(\psi(a), \psi(b))$. -/
theorem hasDerivAt_scaleInv {ψ : ℝ → ℝ} {a b u : ℝ} (hψ : IsFractionalScale ψ a b)
    (hab : a ≤ b) (hu : u ∈ Ioo (ψ a) (ψ b)) :
    HasDerivAt (scaleInv ψ a b) (deriv ψ (scaleInv ψ a b u))⁻¹ u := by
  have hmem := hψ.scaleInv_mem_Icc hab (Ioo_subset_Icc_self hu)
  exact (hψ.differentiableAt hmem).hasDerivAt.of_local_left_inverse
    ((continuousOn_scaleInv hψ hab u (Ioo_subset_Icc_self hu)).continuousAt
      (Icc_mem_nhds hu.1 hu.2)) (hψ.deriv_ne_zero hmem)
    (eventuallyEq_of_mem (Icc_mem_nhds hu.1 hu.2) fun _ hy ↦ comp_scaleInv hψ hab hy)

end ScaleFunctions

/-! ### 3. Pullback to Classical Riemann–Liouville, Norm Bounds, Continuity, and Power Rules -/

section PullbackAndBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pullback equivalence for `PsiRiemannLiouvilleIntegrable` along `scaleInv ψ a b`. -/
theorem psiRiemannLiouvilleIntegrable_iff_riemannLiouvilleIntegrable {α a b x : ℝ}
    {ψ : ℝ → ℝ} {f : ℝ → E} (hψ : IsFractionalScale ψ a b) (hx : x ∈ Icc a b) :
    PsiRiemannLiouvilleIntegrable α a ψ f x ↔
      RiemannLiouvilleIntegrable α (ψ a) (fun u ↦ f (scaleInv ψ a b u)) (ψ x) := by
  rcases hx.1.eq_or_lt with rfl | hax
  · simp [psiRiemannLiouvilleIntegrable_iff]
  · have hψ_ax := hψ.mono (Icc_subset_Icc_right hx.2)
    have hcov := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
      (s := Ioo a x) measurableSet_Ioo (fun t ht ↦ (hψ_ax.differentiableAt
        (Ioo_subset_Icc_self ht)).hasDerivAt.hasDerivWithinAt)
      (hψ_ax.strictMonoOn.monotoneOn.mono Ioo_subset_Icc_self)
      (fun u ↦ ((ψ x - u) ^ (α - 1) / Real.Gamma α) • f (scaleInv ψ a b u))
    rw [hψ_ax.image_Ioo hax.le] at hcov
    rw [psiRiemannLiouvilleIntegrable_iff, riemannLiouvilleIntegrable_iff, hcov]
    exact integrableOn_congr_fun (fun t ht ↦ by
      rw [scaleInv_comp hψ ⟨ht.1.le, ht.2.le.trans hx.2⟩, smul_smul, mul_comm (deriv ψ t)])
      measurableSet_Ioo

/-- **Change-of-variables pullback** of `psiRiemannLiouvilleIntegral`. -/
theorem psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral {α a b x : ℝ}
    {ψ : ℝ → ℝ} {f : ℝ → E} (hψ : IsFractionalScale ψ a b) (hx : x ∈ Icc a b) :
    psiRiemannLiouvilleIntegral α a ψ f x =
      riemannLiouvilleIntegral α (ψ a) (fun u ↦ f (scaleInv ψ a b u)) (ψ x) := by
  rcases hx.1.eq_or_lt with rfl | hax
  · simp
  · have hψ_ax := hψ.mono (Icc_subset_Icc_right hx.2)
    have hcov := integral_image_eq_integral_deriv_smul_of_monotoneOn
      (s := Ioo a x) measurableSet_Ioo (fun t ht ↦ (hψ_ax.differentiableAt
        (Ioo_subset_Icc_self ht)).hasDerivAt.hasDerivWithinAt)
      (hψ_ax.strictMonoOn.monotoneOn.mono Ioo_subset_Icc_self)
      (fun u ↦ ((ψ x - u) ^ (α - 1) / Real.Gamma α) • f (scaleInv ψ a b u))
    rw [hψ_ax.image_Ioo hax.le, ← riemannLiouvilleIntegral_def] at hcov
    rw [hcov, psiRiemannLiouvilleIntegral_def]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [scaleInv_comp hψ ⟨ht.1.le, ht.2.le.trans hx.2⟩, smul_smul, mul_comm (deriv ψ t)]

/-- For $\alpha > 0$, continuous functions on $[a, x]$ satisfy `PsiRiemannLiouvilleIntegrable`. -/
theorem psiRiemannLiouvilleIntegrable_of_continuousOn {α a x : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hα : 0 < α) (hψ : IsFractionalScale ψ a x) (hf : ContinuousOn f (Icc a x)) :
    PsiRiemannLiouvilleIntegrable α a ψ f x := by
  rcases le_or_gt x a with hle | hlt
  · exact psiRiemannLiouvilleIntegrable_of_le hle ψ f
  · rw [psiRiemannLiouvilleIntegrable_iff_riemannLiouvilleIntegrable hψ (right_mem_Icc.mpr hlt.le)]
    exact ContinuousOn.riemannLiouvilleIntegrable hα
      (hf.comp (continuousOn_scaleInv hψ hlt.le) fun _ hu ↦ hψ.scaleInv_mem_Icc hlt.le hu)

/-- Quantitative $L^\infty$ norm bound
$\|I_{a^+}^{\alpha; \psi} f(x)\| \le M (\psi(x) - \psi(a))^\alpha / \Gamma(\alpha + 1)$. -/
theorem norm_psiRiemannLiouvilleIntegral_le {α a x M : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hα : 0 < α) (hax : a ≤ x) (hψ : IsFractionalScale ψ a x) (hM : ∀ t ∈ Ioo a x, ‖f t‖ ≤ M) :
    ‖psiRiemannLiouvilleIntegral α a ψ f x‖ ≤ M * (ψ x - ψ a) ^ α / Real.Gamma (α + 1) := by
  rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hψ (right_mem_Icc.mpr hax)]
  exact norm_riemannLiouvilleIntegral_le hα
    (hψ.strictMonoOn.monotoneOn (left_mem_Icc.mpr hax) (right_mem_Icc.mpr hax) hax)
    fun _ hu ↦ hM _ (hψ.scaleInv_mem_Ioo hax hu)

/-- Continuity of $x \mapsto (I_{a^+}^{\alpha; \psi} f)(x)$ on $[a, b]$ for $\alpha > 0$. -/
theorem continuousOn_psiRiemannLiouvilleIntegral {α a b : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hα : 0 < α) (hab : a ≤ b) (hψ : IsFractionalScale ψ a b) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (psiRiemannLiouvilleIntegral α a ψ f) (Icc a b) :=
  ((continuousOn_riemannLiouvilleIntegral hα
    (hψ.strictMonoOn.monotoneOn (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)
    (hf.comp (continuousOn_scaleInv hψ hab) fun _ hu ↦ hψ.scaleInv_mem_Icc hab hu)).comp
    hψ.continuousOn fun _ ht ↦ hψ.image_Icc hab ▸ mem_image_of_mem ψ ht).congr
    fun _ hx ↦ psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hψ hx

end PullbackAndBounds

section PowerRules

/-- Euler Beta power rule for the $\psi$-Riemann–Liouville fractional integral. -/
theorem psiRiemannLiouvilleIntegral_sub_rpow {α β a x : ℝ} {ψ : ℝ → ℝ}
    (hα : 0 < α) (hβ : -1 < β) (hax : a < x) (hψ : IsFractionalScale ψ a x) :
    psiRiemannLiouvilleIntegral α a ψ (fun t ↦ (ψ t - ψ a) ^ β) x =
      Real.Gamma (β + 1) / Real.Gamma (α + β + 1) * (ψ x - ψ a) ^ (α + β) := by
  rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hψ (right_mem_Icc.mpr hax.le),
    riemannLiouvilleIntegral_congr (g := fun u ↦ (u - ψ a) ^ β) fun u hu ↦ by
      rw [comp_scaleInv hψ hax.le (Ioo_subset_Icc_self hu)]]
  exact riemannLiouvilleIntegral_sub_rpow hα hβ
    (hψ.strictMonoOn (left_mem_Icc.mpr hax.le) (right_mem_Icc.mpr hax.le) hax)

/-- Power rule for the $\psi$-Caputo fractional derivative ($\alpha < 1$, $\beta > 0$). -/
theorem psiCaputoDeriv_sub_rpow {α β a x : ℝ} {ψ : ℝ → ℝ}
    (hα1 : α < 1) (hβ : 0 < β) (hax : a < x) (hψ : IsFractionalScale ψ a x) :
    psiCaputoDeriv α a ψ (fun t ↦ (ψ t - ψ a) ^ β) x =
      Real.Gamma (β + 1) / Real.Gamma (β + 1 - α) * (ψ x - ψ a) ^ (β - α) := by
  rw [psiCaputoDeriv_def]
  have hcongr : psiRiemannLiouvilleIntegral (1 - α) a ψ
      (fun t ↦ (deriv ψ t)⁻¹ • deriv (fun s ↦ (ψ s - ψ a) ^ β) t) x =
      psiRiemannLiouvilleIntegral (1 - α) a ψ (β • fun t ↦ (ψ t - ψ a) ^ (β - 1)) x := by
    refine psiRiemannLiouvilleIntegral_congr fun t ht ↦ ?_
    have ht_ax : t ∈ Icc a x := Ioo_subset_Icc_self ht
    have hψt : ψ a < ψ t := hψ.strictMonoOn (left_mem_Icc.mpr hax.le) ht_ax ht.1
    have hd := (((hψ.differentiableAt ht_ax).hasDerivAt.sub_const (ψ a)).rpow_const
      (p := β) (Or.inl (sub_pos.mpr hψt).ne'))
    rw [hd.deriv, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; field_simp [hψ.deriv_ne_zero ht_ax]
  rw [hcongr, psiRiemannLiouvilleIntegral_const_smul, smul_eq_mul,
    psiRiemannLiouvilleIntegral_sub_rpow (by linarith) (by linarith) hax hψ,
    show β - 1 + 1 = β by ring, show 1 - α + (β - 1) + 1 = β + 1 - α by ring,
    show 1 - α + (β - 1) = β - α by ring, ← mul_assoc, ← mul_div_assoc,
    ← Real.Gamma_add_one hβ.ne']

end PowerRules

/-! ### 4. Banach-Space Power Rules, Semigroup, Inversions, and Volterra Equivalence -/

section BanachCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Evaluation of `psiRiemannLiouvilleIntegral` on a constant function $t \mapsto c$. -/
theorem psiRiemannLiouvilleIntegral_const {α a x : ℝ} {ψ : ℝ → ℝ}
    (hα : 0 < α) (hax : a ≤ x) (hψ : IsFractionalScale ψ a x) (c : E) :
    psiRiemannLiouvilleIntegral α a ψ (fun _ ↦ c) x =
      ((ψ x - ψ a) ^ α / Real.Gamma (α + 1)) • c := by
  rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hψ (right_mem_Icc.mpr hax)]
  exact riemannLiouvilleIntegral_const hα
    (hψ.strictMonoOn.monotoneOn (left_mem_Icc.mpr hax) (right_mem_Icc.mpr hax) hax) c

omit [CompleteSpace E] in
private lemma deriv_max_zero_sub_rpow_smul_of_lt {β a b c t : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsFractionalScale ψ a b) (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) (htc : t < c)
    (v : E) : deriv (fun s ↦ (max 0 (ψ s - ψ c)) ^ β • v) t = 0 := by
  have hev : (fun s ↦ (max 0 (ψ s - ψ c)) ^ β • v) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) ^ β • v :=
    eventuallyEq_of_mem ((hψ.differentiableAt ht).continuousAt.eventually
      (Iio_mem_nhds (hψ.strictMonoOn ht hc htc))) fun _ hs ↦ by
        rw [max_eq_left (sub_nonpos.mpr (mem_Iio.mp hs).le)]
  rw [hev.deriv_eq, deriv_const]

omit [CompleteSpace E] in
/-- Shifted truncated power rule (causal vanishing branch $x \le c$). -/
theorem psiCaputoDeriv_max_zero_sub_rpow_smul_of_le {α β a b c x : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsFractionalScale ψ a b) (hc : c ∈ Icc a b) (hxc : x ≤ c) (v : E) :
    psiCaputoDeriv α a ψ (fun t ↦ (max 0 (ψ t - ψ c)) ^ β • v) x = 0 := by
  rcases le_or_gt x a with hle | _
  · exact psiCaputoDeriv_of_le hle ψ _
  · rw [psiCaputoDeriv_def, psiRiemannLiouvilleIntegral_congr (g := (0 : ℝ → E)) fun t ht ↦ by
      rw [deriv_max_zero_sub_rpow_smul_of_lt hψ hc ⟨ht.1.le, (ht.2.le.trans hxc).trans hc.2⟩
        (ht.2.trans_le hxc) v, smul_zero, Pi.zero_apply], psiRiemannLiouvilleIntegral_zero]

/-- Shifted truncated power rule (active branch $c < x$). -/
theorem psiCaputoDeriv_max_zero_sub_rpow_smul_of_lt {α β a b c x : ℝ} {ψ : ℝ → ℝ}
    (hα1 : α < 1) (hβ : 0 < β) (hψ : IsFractionalScale ψ a b)
    (hc : c ∈ Icc a b) (hx : x ∈ Icc a b) (hcx : c < x) (v : E) :
    psiCaputoDeriv α a ψ (fun t ↦ (max 0 (ψ t - ψ c)) ^ β • v) x =
      (Real.Gamma (β + 1) / Real.Gamma (β + 1 - α) * (ψ x - ψ c) ^ (β - α)) • v := by
  let F : ℝ → E := fun t ↦ (((ψ x - ψ t) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * deriv ψ t) •
    ((deriv ψ t)⁻¹ • deriv (fun s ↦ (max 0 (ψ s - ψ c)) ^ β • v) t)
  let G : ℝ → E := fun t ↦ ((((ψ x - ψ t) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * deriv ψ t) *
    (β * (ψ t - ψ c) ^ (β - 1))) • v
  have hF_eq_G : ∀ t ∈ Ioo c x, F t = G t := fun t ht ↦ by
    have ht_ab : t ∈ Icc a b := ⟨hc.1.trans ht.1.le, ht.2.le.trans hx.2⟩
    have hψt : ψ c < ψ t := hψ.strictMonoOn hc ht_ab ht.1
    have hev : (fun s ↦ (max 0 (ψ s - ψ c)) ^ β • v) =ᶠ[𝓝 t] fun s ↦ (ψ s - ψ c) ^ β • v :=
      eventuallyEq_of_mem ((hψ.differentiableAt ht_ab).continuousAt.eventually
        (Ioi_mem_nhds hψt)) fun _ hs ↦ by rw [max_eq_right (sub_pos.mpr (mem_Ioi.mp hs)).le]
    have hd := (((hψ.differentiableAt ht_ab).hasDerivAt.sub_const (ψ c)).rpow_const
      (p := β) (Or.inl (sub_pos.mpr hψt).ne')).smul_const v
    dsimp only [F, G]; rw [hev.deriv_eq, hd.deriv, smul_smul, smul_smul]
    congr 1; field_simp [hψ.deriv_ne_zero ht_ab]
  have hae : F =ᵐ[volume.restrict (Ioo a x)] (Ioo c x).indicator G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_iff.mpr (measure_mono_null (fun t (ht : ¬t ≠ c) ↦ by simpa using ht)
        (measure_singleton c))] with t ht htc
    rcases lt_or_gt_of_ne htc with hlt | hgt
    · rw [indicator_of_notMem (fun h : t ∈ Ioo c x ↦ hlt.not_ge h.1.le)]; dsimp only [F]
      rw [deriv_max_zero_sub_rpow_smul_of_lt hψ hc ⟨ht.1.le, ht.2.le.trans hx.2⟩ hlt v,
        smul_zero, smul_zero]
    · rw [indicator_of_mem (⟨hgt, ht.2⟩ : t ∈ Ioo c x), hF_eq_G t ⟨hgt, ht.2⟩]
  have hpull : ∫ t in Ioo c x, G t =
      (β * psiRiemannLiouvilleIntegral (1 - α) c ψ (fun t ↦ (ψ t - ψ c) ^ (β - 1)) x) • v := by
    dsimp only [G]; rw [integral_smul_const, psiRiemannLiouvilleIntegral_def, ← integral_const_mul]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [smul_eq_mul]; ring
  rw [psiCaputoDeriv_def, psiRiemannLiouvilleIntegral_def, integral_congr_ae hae,
    setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo_left hc.1), hpull,
    psiRiemannLiouvilleIntegral_sub_rpow (by linarith) (by linarith) hcx
      (hψ.mono (Icc_subset_Icc hc.1 hx.2)), show β - 1 + 1 = β by ring,
    show 1 - α + (β - 1) + 1 = β + 1 - α by ring, show 1 - α + (β - 1) = β - α by ring,
    ← mul_assoc, ← mul_div_assoc, ← Real.Gamma_add_one hβ.ne']

/-- **Shifted truncated power rule** for the $\psi$-Caputo fractional derivative. -/
theorem psiCaputoDeriv_max_zero_sub_rpow_smul {α β a b c x : ℝ} {ψ : ℝ → ℝ}
    (hα1 : α < 1) (hβ : 0 < β) (hψ : IsFractionalScale ψ a b)
    (hc : c ∈ Icc a b) (hx : x ∈ Icc a b) (v : E) :
    psiCaputoDeriv α a ψ (fun t ↦ (max 0 (ψ t - ψ c)) ^ β • v) x =
      if x ≤ c then 0 else
        (Real.Gamma (β + 1) / Real.Gamma (β + 1 - α) * (ψ x - ψ c) ^ (β - α)) • v := by
  split_ifs with hxc
  · exact psiCaputoDeriv_max_zero_sub_rpow_smul_of_le hψ hc hxc v
  · exact psiCaputoDeriv_max_zero_sub_rpow_smul_of_lt hα1 hβ hψ hc hx (not_le.mp hxc) v

/-- **$\psi$-Riemann–Liouville fractional semigroup theorem** on a real Banach space $E$. -/
theorem psiRiemannLiouvilleIntegral_psiRiemannLiouvilleIntegral {α β a b x : ℝ}
    {ψ : ℝ → ℝ} {f : ℝ → E} (hα : 0 < α) (hβ : 0 < β) (hψ : IsFractionalScale ψ a b)
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    psiRiemannLiouvilleIntegral α a ψ (psiRiemannLiouvilleIntegral β a ψ f) x =
      psiRiemannLiouvilleIntegral (α + β) a ψ f x := by
  have hab : a ≤ b := hx.1.trans hx.2
  have hg : ContinuousOn (fun u ↦ f (scaleInv ψ a b u)) (Icc (ψ a) (ψ b)) :=
    hf.comp (continuousOn_scaleInv hψ hab) fun _ hu ↦ hψ.scaleInv_mem_Icc hab hu
  have hψx : ψ x ∈ Icc (ψ a) (ψ b) := hψ.image_Icc hab ▸ mem_image_of_mem ψ hx
  rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hψ hx,
    psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hψ hx,
    riemannLiouvilleIntegral_congr (g := riemannLiouvilleIntegral β (ψ a)
      (fun v ↦ f (scaleInv ψ a b v))) fun u hu ↦ by
        have hu_ab : u ∈ Icc (ψ a) (ψ b) := ⟨hu.1.le, hu.2.le.trans hψx.2⟩
        rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hψ
          (hψ.scaleInv_mem_Icc hab hu_ab), comp_scaleInv hψ hab hu_ab],
    riemannLiouvilleIntegral_riemannLiouvilleIntegral hα hβ hg hψx]

private lemma hasDerivAt_setIntegral_Ioo_of_continuousOn {a b x : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun y ↦ ∫ t in Ioo a y, g t) (g x) x :=
  (intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
    ⟨Ioo a b, Ioo_mem_nhds hx.1 hx.2,
      (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
    ((hg x (Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2))).congr_of_eventuallyEq
    (eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy ↦ by
      rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo])

/-- **Generalized $\psi$-Abel left-inversion**: for $0 < \alpha < 1$, $f$ continuous on $[a, b]$,
and $x \in (a, b)$, $(D_{a^+}^{\alpha; \psi}(I_{a^+}^{\alpha; \psi} f))(x) = f(x)$. -/
theorem psiRiemannLiouvilleDeriv_psiRiemannLiouvilleIntegral {α a b x : ℝ}
    {ψ : ℝ → ℝ} {f : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hψ : IsFractionalScale ψ a b)
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    psiRiemannLiouvilleDeriv α a ψ (psiRiemannLiouvilleIntegral α a ψ f) x = f x := by
  have hev : psiRiemannLiouvilleIntegral (1 - α) a ψ (psiRiemannLiouvilleIntegral α a ψ f)
      =ᶠ[𝓝 x] fun y ↦ ∫ t in Ioo a y, deriv ψ t • f t :=
    eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ by
      rw [psiRiemannLiouvilleIntegral_psiRiemannLiouvilleIntegral (by linarith) hα0 hψ hf
        (Ioo_subset_Icc_self hy), sub_add_cancel, psiRiemannLiouvilleIntegral_one]
  have hd : deriv (psiRiemannLiouvilleIntegral (1 - α) a ψ
      (psiRiemannLiouvilleIntegral α a ψ f)) x = deriv ψ x • f x :=
    ((hasDerivAt_setIntegral_Ioo_of_continuousOn
      (hψ.continuousOn_deriv.smul hf) hx).congr_of_eventuallyEq hev).deriv
  rw [psiRiemannLiouvilleDeriv_def, hd, smul_smul,
    inv_mul_cancel₀ (hψ.deriv_ne_zero (Ioo_subset_Icc_self hx)), one_smul]

private lemma contDiffOn_Icc_invDeriv_helpers {a b : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hab : a < b) (hψ : IsFractionalScale ψ a b) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    let g : ℝ → E := fun t ↦ (deriv ψ t)⁻¹ • derivWithin f (Icc a b) t
    ContinuousOn g (Icc a b) ∧ (∀ t ∈ Ioo a b, g t = (deriv ψ t)⁻¹ • deriv f t) ∧
      (∀ y ∈ Icc a b, psiRiemannLiouvilleIntegral 1 a ψ g y = f y - f a) := by
  intro g
  refine ⟨(hψ.continuousOn_deriv.inv₀ fun _ ht ↦ hψ.deriv_ne_zero ht).smul
      (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl),
    fun t ht ↦ by dsimp only [g]; rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)],
    fun y hy ↦ ?_⟩
  rw [psiRiemannLiouvilleIntegral_one, setIntegral_congr_fun measurableSet_Ioo
    (g := deriv f) fun t ht ↦ by
      dsimp only [g]
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.trans_le hy.2)), smul_smul,
        mul_inv_cancel₀ (hψ.deriv_ne_zero ⟨ht.1.le, ht.2.le.trans hy.2⟩), one_smul],
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.1]
  exact intervalIntegral.integral_deriv_of_contDiffOn_Icc (hf.mono (Icc_subset_Icc_right hy.2)) hy.1

/-- **$\psi$-Caputo–Riemann–Liouville boundary defect formula**: for $\alpha < 1$,
$f \in C^1([a, b]; E)$, and $x \in (a, b)$,
$(D_{a^+}^{\alpha; \psi} f)(x) = ({}^C D_{a^+}^{\alpha; \psi} f)(x) +
\frac{(\psi(x) - \psi(a))^{-\alpha}}{\Gamma(1 - \alpha)} f(a)$. -/
theorem psiCaputoDeriv_eq_psiRiemannLiouvilleDeriv_sub {α a b x : ℝ}
    {ψ : ℝ → ℝ} {f : ℝ → E} (hα1 : α < 1) (hψ : IsFractionalScale ψ a b)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hx : x ∈ Ioo a b) :
    psiRiemannLiouvilleDeriv α a ψ f x =
      psiCaputoDeriv α a ψ f x + ((ψ x - ψ a) ^ (-α) / Real.Gamma (1 - α)) • f a := by
  have hab : a < b := hx.1.trans hx.2
  let g : ℝ → E := fun t ↦ (deriv ψ t)⁻¹ • derivWithin f (Icc a b) t
  obtain ⟨hg_cont, hg_eq, hg_int⟩ := contDiffOn_Icc_invDeriv_helpers hab hψ hf
  have hcap_x : psiRiemannLiouvilleIntegral (1 - α) a ψ g x = psiCaputoDeriv α a ψ f x :=
    psiRiemannLiouvilleIntegral_congr fun t ht ↦ hg_eq t ⟨ht.1, ht.2.trans hx.2⟩
  have hev : psiRiemannLiouvilleIntegral (1 - α) a ψ f =ᶠ[𝓝 x] fun y ↦
      (∫ t in Ioo a y, deriv ψ t • psiRiemannLiouvilleIntegral (1 - α) a ψ g t) +
        ((ψ y - ψ a) ^ (1 - α) / Real.Gamma (2 - α)) • f a :=
    eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ by
      have hψ_ay := hψ.mono (Icc_subset_Icc_right hy.2.le)
      rw [psiRiemannLiouvilleIntegral_congr (g := (fun _ ↦ f a) +
            psiRiemannLiouvilleIntegral 1 a ψ g) fun t ht ↦ by
          dsimp only [Pi.add_apply]; rw [hg_int t ⟨ht.1.le, ht.2.le.trans hy.2.le⟩, add_sub_cancel],
        psiRiemannLiouvilleIntegral_add
          (psiRiemannLiouvilleIntegrable_of_continuousOn (by linarith) hψ_ay continuousOn_const)
          (psiRiemannLiouvilleIntegrable_of_continuousOn (by linarith) hψ_ay
            ((continuousOn_psiRiemannLiouvilleIntegral one_pos hab.le hψ hg_cont).mono
              (Icc_subset_Icc_right hy.2.le))),
        psiRiemannLiouvilleIntegral_const (by linarith) hy.1.le hψ_ay (f a),
        show 1 - α + 1 = 2 - α by ring,
        psiRiemannLiouvilleIntegral_psiRiemannLiouvilleIntegral (by linarith) one_pos hψ hg_cont
          (Ioo_subset_Icc_self hy), add_comm (1 - α) 1,
        ← psiRiemannLiouvilleIntegral_psiRiemannLiouvilleIntegral one_pos (by linarith) hψ hg_cont
          (Ioo_subset_Icc_self hy), psiRiemannLiouvilleIntegral_one, add_comm]
  have hd1 : HasDerivAt (fun y ↦ ∫ t in Ioo a y, deriv ψ t •
      psiRiemannLiouvilleIntegral (1 - α) a ψ g t) (deriv ψ x • psiCaputoDeriv α a ψ f x) x := by
    rw [← hcap_x]; exact hasDerivAt_setIntegral_Ioo_of_continuousOn (hψ.continuousOn_deriv.smul
      (continuousOn_psiRiemannLiouvilleIntegral (by linarith) hab.le hψ hg_cont)) hx
  have hd2 : HasDerivAt (fun y ↦ ((ψ y - ψ a) ^ (1 - α) / Real.Gamma (2 - α)) • f a)
      ((deriv ψ x * ((ψ x - ψ a) ^ (-α) / Real.Gamma (1 - α))) • f a) x := by
    have h1α : (1 : ℝ) - α ≠ 0 := by linarith
    refine ((((hψ.differentiableAt (Ioo_subset_Icc_self hx)).hasDerivAt.sub_const
      (ψ a)).rpow_const (p := 1 - α) (Or.inl (sub_pos.mpr (hψ.strictMonoOn
      (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hx) hx.1)).ne')).div_const
      (Real.Gamma (2 - α))).congr_deriv ?_ |>.smul_const (f a)
    rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α,
      show (1 - α) - 1 = -α by ring]
    field_simp [h1α, (Real.Gamma_pos_of_pos (by linarith : 0 < 1 - α)).ne']
  rw [psiRiemannLiouvilleDeriv_def, ((hd1.add hd2).congr_of_eventuallyEq hev).deriv, smul_add,
    smul_smul, smul_smul, inv_mul_cancel₀ (hψ.deriv_ne_zero (Ioo_subset_Icc_self hx)), one_smul]
  congr 2; field_simp [hψ.deriv_ne_zero (Ioo_subset_Icc_self hx)]

/-- **$\psi$-Caputo–Volterra right-inverse theorem**: for $0 < \alpha < 1$, $f \in C^1([a, b]; E)$,
and $x \in [a, b]$, $(I_{a^+}^{\alpha; \psi}({}^C D_{a^+}^{\alpha; \psi} f))(x) = f(x) - f(a)$. -/
theorem psiRiemannLiouvilleIntegral_psiCaputoDeriv {α a b x : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hψ : IsFractionalScale ψ a b)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hx : x ∈ Icc a b) :
    psiRiemannLiouvilleIntegral α a ψ (psiCaputoDeriv α a ψ f) x = f x - f a := by
  rcases hx.1.eq_or_lt with rfl | hax
  · simp
  · let g : ℝ → E := fun t ↦ (deriv ψ t)⁻¹ • derivWithin f (Icc a b) t
    obtain ⟨hg_cont, hg_eq, hg_int⟩ := contDiffOn_Icc_invDeriv_helpers (hax.trans_le hx.2) hψ hf
    rw [psiRiemannLiouvilleIntegral_congr
        (g := psiRiemannLiouvilleIntegral (1 - α) a ψ g) fun t ht ↦ by
          rw [psiCaputoDeriv_def]
          exact psiRiemannLiouvilleIntegral_congr fun s hs ↦
            (hg_eq s ⟨hs.1, hs.2.trans (ht.2.trans_le hx.2)⟩).symm,
      psiRiemannLiouvilleIntegral_psiRiemannLiouvilleIntegral hα0 (by linarith) hψ hg_cont hx,
      add_sub_cancel, hg_int x hx]

/-- Injectivity of `psiRiemannLiouvilleIntegral β a ψ` on `ContinuousOn` functions on $[a, b]$
for $0 < \beta \le 1$ and $a < b$. -/
theorem eqOn_of_psiRiemannLiouvilleIntegral_eqOn_zero {β a b : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hab : a < b) (hψ : IsFractionalScale ψ a b)
    (hf : ContinuousOn f (Icc a b))
    (hzero : EqOn (psiRiemannLiouvilleIntegral β a ψ f) 0 (Icc a b)) : EqOn f 0 (Icc a b) := by
  have hint1 : ∀ x ∈ Icc a b, psiRiemannLiouvilleIntegral 1 a ψ f x = 0 := fun x hx ↦ by
    rcases hβ1.eq_or_lt with rfl | _
    · exact hzero hx
    · rw [show (1 : ℝ) = (1 - β) + β by ring,
        ← psiRiemannLiouvilleIntegral_psiRiemannLiouvilleIntegral (by linarith) hβ0 hψ hf hx]
      exact (psiRiemannLiouvilleIntegral_congr fun t ht ↦
        hzero ⟨ht.1.le, ht.2.le.trans hx.2⟩).trans (psiRiemannLiouvilleIntegral_zero _ _ _ _)
  have hIoo : EqOn f 0 (Ioo a b) := fun x hx ↦ by
    have hd := hasDerivAt_setIntegral_Ioo_of_continuousOn (hψ.continuousOn_deriv.smul hf) hx
    have hev : (fun y ↦ ∫ t in Ioo a y, deriv ψ t • f t) =ᶠ[𝓝 x] 0 :=
      eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ by
        rw [← psiRiemannLiouvilleIntegral_one]; exact hint1 y (Ioo_subset_Icc_self hy)
    have hzero_d : deriv ψ x • f x = 0 :=
      (hd.congr_of_eventuallyEq hev.symm).deriv.symm.trans (deriv_const x 0)
    exact (smul_eq_zero.mp hzero_d).resolve_left (hψ.deriv_ne_zero (Ioo_subset_Icc_self hx))
  exact hIoo.of_subset_closure hf continuousOn_const Ioo_subset_Icc_self
    (closure_Ioo hab.ne).symm.subset

/-- **Regularized $\psi$-Caputo–Volterra equivalence for continuous functions** on $[a, b]$. -/
theorem psiRiemannLiouvilleDeriv_sub_eqOn_iff_eq_add_psiIntegral {α a b : ℝ}
    {ψ : ℝ → ℝ} {y g : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hψ : IsFractionalScale ψ a b)
    (hy : ContinuousOn y (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∀ x ∈ Ioo a b,
      DifferentiableAt ℝ (psiRiemannLiouvilleIntegral (1 - α) a ψ (fun t ↦ y t - y a)) x ∧
        psiRiemannLiouvilleDeriv α a ψ (fun t ↦ y t - y a) x = g x) ↔
      ∀ x ∈ Icc a b, y x = y a + psiRiemannLiouvilleIntegral α a ψ g x := by
  constructor
  · intro hdiff
    rcases le_or_gt b a with hba | hab
    · rcases eq_or_lt_of_le hba with rfl | hlt
      · intro x hx; rw [le_antisymm hx.1 hx.2]; simp
      · intro x hx; exact False.elim ((lt_of_le_of_lt (le_trans hx.1 hx.2) hlt).false)
    · let F := psiRiemannLiouvilleIntegral (1 - α) a ψ (fun t ↦ y t - y a)
      let G := psiRiemannLiouvilleIntegral 1 a ψ g
      have hG_at : ∀ x ∈ Ioo a b, HasDerivAt G (deriv ψ x • g x) x := fun x hx ↦ by
        rw [show G = fun y ↦ ∫ t in Ioo a y, deriv ψ t • g t from
          funext (psiRiemannLiouvilleIntegral_one a ψ g)]
        exact hasDerivAt_setIntegral_Ioo_of_continuousOn (hψ.continuousOn_deriv.smul hg) hx
      obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun x hx ↦ ((hdiff x hx).1.sub (hG_at x hx).differentiableAt).differentiableWithinAt)
        fun x hx ↦ by
          have h1 := (hdiff x hx).2; rw [psiRiemannLiouvilleDeriv_def] at h1
          have hF : deriv F x = deriv ψ x • g x := by
            rw [← h1, smul_smul, mul_inv_cancel₀ (hψ.deriv_ne_zero (Ioo_subset_Icc_self hx)),
              one_smul]
          rw [Pi.zero_apply, deriv_sub (hdiff x hx).1 (hG_at x hx).differentiableAt, hF,
            (hG_at x hx).deriv, sub_self]
      have hFG_Icc : EqOn (F - G) (fun _ ↦ C) (Icc a b) := Set.EqOn.of_subset_closure hC
        ((continuousOn_psiRiemannLiouvilleIntegral (sub_pos.mpr hα1) hab.le hψ
          (hy.sub continuousOn_const)).sub (continuousOn_psiRiemannLiouvilleIntegral one_pos
          hab.le hψ hg)) continuousOn_const Ioo_subset_Icc_self (closure_Ioo hab.ne).symm.subset
      have hC0 : C = 0 := by simpa [F, G] using (hFG_Icc (left_mem_Icc.mpr hab.le)).symm
      have hy_zero := eqOn_of_psiRiemannLiouvilleIntegral_eqOn_zero (sub_pos.mpr hα1) (by linarith)
        hab hψ ((hy.sub continuousOn_const).sub
          (continuousOn_psiRiemannLiouvilleIntegral hα0 hab.le hψ hg)) fun x hx ↦ by
        have hψ_ax := hψ.mono (Icc_subset_Icc_right hx.2)
        have hFG_x : F x = psiRiemannLiouvilleIntegral 1 a ψ g x :=
          sub_eq_zero.mp (hC0 ▸ hFG_Icc hx)
        have hsub := psiRiemannLiouvilleIntegral_sub (α := 1 - α) (a := a) (ψ := ψ)
          (psiRiemannLiouvilleIntegrable_of_continuousOn (sub_pos.mpr hα1) hψ_ax
            ((hy.sub (continuousOn_const (c := y a))).mono (Icc_subset_Icc_right hx.2)))
          (psiRiemannLiouvilleIntegrable_of_continuousOn (sub_pos.mpr hα1) hψ_ax
            ((continuousOn_psiRiemannLiouvilleIntegral hα0 hab.le hψ hg).mono
              (Icc_subset_Icc_right hx.2)))
        change psiRiemannLiouvilleIntegral (1 - α) a ψ
          ((y - fun _ ↦ y a) - psiRiemannLiouvilleIntegral α a ψ g) x = 0
        rw [hsub, psiRiemannLiouvilleIntegral_psiRiemannLiouvilleIntegral (sub_pos.mpr hα1) hα0 hψ
          hg hx, sub_add_cancel, ← hFG_x]; exact sub_self (F x)
      intro x hx; have hx0 := hy_zero hx; simp only [Pi.zero_apply, Pi.sub_apply] at hx0
      exact eq_add_of_sub_eq' (sub_eq_zero.mp hx0)
  · intro hvol x hx
    have hev : psiRiemannLiouvilleIntegral (1 - α) a ψ (fun t ↦ y t - y a) =ᶠ[𝓝 x]
        fun z ↦ ∫ t in Ioo a z, deriv ψ t • g t :=
      eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun z hz ↦ by
        rw [psiRiemannLiouvilleIntegral_congr (g := psiRiemannLiouvilleIntegral α a ψ g) fun t ht ↦
            by rw [hvol t ⟨ht.1.le, ht.2.le.trans hz.2.le⟩, add_sub_cancel_left],
          psiRiemannLiouvilleIntegral_psiRiemannLiouvilleIntegral (by linarith) hα0 hψ hg
            (Ioo_subset_Icc_self hz), sub_add_cancel, psiRiemannLiouvilleIntegral_one]
    have hd := (hasDerivAt_setIntegral_Ioo_of_continuousOn
      (hψ.continuousOn_deriv.smul hg) hx).congr_of_eventuallyEq hev
    have hd' : deriv (psiRiemannLiouvilleIntegral (1 - α) a ψ (fun t ↦ y t - y a)) x =
        deriv ψ x • g x := hd.deriv
    refine ⟨hd.differentiableAt, ?_⟩
    rw [psiRiemannLiouvilleDeriv_def, hd', smul_smul,
      inv_mul_cancel₀ (hψ.deriv_ne_zero (Ioo_subset_Icc_self hx)), one_smul]

/-- For $y \in C^1([a, b]; E)$, $\alpha < 1$, and $x \in (a, b)$,
$(D_{a^+}^{\alpha; \psi}(y - y(a)))(x) = ({}^C D_{a^+}^{\alpha; \psi} y)(x)$. -/
theorem psiRiemannLiouvilleDeriv_sub_eq_psiCaputoDeriv {α a b x : ℝ}
    {ψ : ℝ → ℝ} {y : ℝ → E} (hα1 : α < 1) (hψ : IsFractionalScale ψ a b)
    (hy : ContDiffOn ℝ 1 y (Icc a b)) (hx : x ∈ Ioo a b) :
    psiRiemannLiouvilleDeriv α a ψ (fun t ↦ y t - y a) x = psiCaputoDeriv α a ψ y x := by
  rw [psiCaputoDeriv_eq_psiRiemannLiouvilleDeriv_sub hα1 hψ (hy.sub contDiffOn_const) hx,
    sub_self, smul_zero, add_zero, psiCaputoDeriv_def, psiCaputoDeriv_def]
  exact psiRiemannLiouvilleIntegral_congr fun t _ ↦ by rw [deriv_sub_const]

end BanachCalculus

/-! ### 5. $\psi$-Fractional Gronwall Inequality -/

section PsiGronwall

/-- **$\psi$-Fractional Gronwall inequality** in Mittag–Leffler form. -/
theorem psiFractionalGronwall_le {α a b c K : ℝ} {ψ u : ℝ → ℝ}
    (hα : 0 < α) (hψ : IsFractionalScale ψ a b) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hu_cont : ContinuousOn u (Icc a b)) (hu_nn : ∀ x ∈ Icc a b, 0 ≤ u x)
    (hstep : ∀ x ∈ Icc a b,
      u x ≤ c + K * ∫ t in Ioo a x, ((ψ x - ψ t) ^ (α - 1) * deriv ψ t) * u t) :
    ∀ x ∈ Icc a b, u x ≤ c * Real.mittagLeffler α 1 (K * Real.Gamma α * (ψ x - ψ a) ^ α) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hax
  · simpa [Real.zero_rpow hα.ne', Real.mittagLeffler_zero] using (by simpa using hstep a hx)
  · have hab := hx.1.trans hx.2
    let B := ψ b - ψ a
    let v : ℝ → ℝ := fun s ↦ u (scaleInv ψ a b (ψ a + s))
    have hmap : ∀ s ∈ Icc 0 B, ψ a + s ∈ Icc (ψ a) (ψ b) := fun s hs ↦
      ⟨by linarith [hs.1], by dsimp only [B] at hs; linarith [hs.2]⟩
    have hv_step : ∀ r ∈ Ioc 0 B, v r ≤ c * r ^ ((1 : ℝ) - 1) +
        (fun _ : ℝ ↦ K) r * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * v s := fun r hr ↦ by
      let y := scaleInv ψ a b (ψ a + r)
      have hy_Icc := hψ.scaleInv_mem_Icc hab (hmap r (Ioc_subset_Icc_self hr))
      have hψy := comp_scaleInv hψ hab (hmap r (Ioc_subset_Icc_self hr))
      have hG := Real.Gamma_pos_of_pos hα
      have hint_pull : ∫ t in Ioo a y, ((ψ y - ψ t) ^ (α - 1) * deriv ψ t) * u t =
          Real.Gamma α * psiRiemannLiouvilleIntegral α a ψ u y := by
        rw [psiRiemannLiouvilleIntegral_def, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
          rw [smul_eq_mul]; field_simp [hG.ne']
      have hrl_pull : Real.Gamma α * psiRiemannLiouvilleIntegral α a ψ u y =
          ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * v s := by
        have hc_eq := intervalIntegral.integral_congr (a := ψ a) (b := ψ y) (μ := volume)
          (f := fun τ ↦ Real.Gamma α * (((ψ y - τ) ^ (α - 1) / Real.Gamma α) •
            u (scaleInv ψ a b τ))) (g := fun τ ↦ (ψ y - τ) ^ (α - 1) * u (scaleInv ψ a b τ))
          fun _ _ ↦ by dsimp only; rw [smul_eq_mul]; field_simp [hG.ne']
        have hshift := intervalIntegral.integral_comp_add_left
          (fun τ ↦ (ψ y - τ) ^ (α - 1) * u (scaleInv ψ a b τ)) (ψ a) (a := (0 : ℝ)) (b := r)
        rw [add_zero, ← hψy] at hshift
        rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hψ hy_Icc,
          riemannLiouvilleIntegral_def, ← integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by rw [hψy]; linarith [hr.1]), hc_eq, ← hshift]
        exact intervalIntegral.integral_congr fun _ _ ↦ by rw [hψy, add_sub_add_left_eq_sub]
      have hstep_y := hstep y hy_Icc
      rw [hint_pull, hrl_pull] at hstep_y; simpa [v, y] using hstep_y
    have hgronwall := fractional_gronwall_rpow_mittagLeffler hα one_pos hc
      (fun s hs ↦ hu_nn _ (hψ.scaleInv_mem_Icc hab (hmap s (Ioc_subset_Icc_self hs))))
      ((hu_cont.comp ((continuousOn_scaleInv hψ hab).comp
        (continuous_const.add continuous_id).continuousOn hmap)
        fun s hs ↦ hψ.scaleInv_mem_Icc hab (hmap s hs)).intervalIntegrable_of_Icc
        (sub_nonneg.mpr (hψ.strictMonoOn.monotoneOn (left_mem_Icc.mpr hab)
          (right_mem_Icc.mpr hab) hab)))
      (fun _ _ ↦ hK) monotoneOn_const hv_step
      ⟨sub_pos.mpr (hψ.strictMonoOn (left_mem_Icc.mpr hab) hx hax),
        sub_le_sub_right (hψ.strictMonoOn.monotoneOn hx (right_mem_Icc.mpr hab) hx.2) _⟩ le_rfl
    rw [add_sub_cancel, scaleInv_comp hψ hx] at hgronwall
    simpa only [Real.Gamma_one, mul_one, sub_self, Real.rpow_zero] using hgronwall

end PsiGronwall

/-! ### 6. Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Negative scale witness: for $a \le b$, $t \mapsto -t$ fails `IsFractionalScale` on $[a, b]$. -/
theorem not_isFractionalScale_neg_id {a b : ℝ} (hab : a ≤ b) :
    ¬ IsFractionalScale (fun t ↦ -t) a b := fun h ↦
  by have hpos := h.deriv_pos a (left_mem_Icc.mpr hab); rw [deriv_neg''] at hpos; linarith

/-- Concrete $\psi$-Caputo evaluation witness for $\psi = \exp$ anchored at $a = 0$. -/
theorem psiCaputoDeriv_exp_sub_one_sq {α x : ℝ} (hα : α < 1) (hx : 0 < x) :
    psiCaputoDeriv α 0 Real.exp (fun t ↦ (Real.exp t - 1) ^ 2) x =
      2 / Real.Gamma (3 - α) * (Real.exp x - 1) ^ (2 - α) := by
  have hfun : (fun t : ℝ ↦ (Real.exp t - 1) ^ 2) = fun t ↦ (Real.exp t - Real.exp 0) ^ (2 : ℝ) :=
    funext fun t ↦ by rw [Real.exp_zero, ← Real.rpow_two]
  rw [hfun, psiCaputoDeriv_sub_rpow hα (by norm_num) hx (isFractionalScale_exp 0 x),
    Real.exp_zero, show (2 : ℝ) + 1 = 3 by norm_num, show Real.Gamma (3 : ℝ) = 2 by
      rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num]

/-- Positive non-vacuity witness for `PsiRiemannLiouvilleIntegrable` on `[Nontrivial E]`. -/
theorem exists_psiRiemannLiouvilleIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {α a x : ℝ} {ψ : ℝ → ℝ} (hα : 0 < α) (hψ : IsFractionalScale ψ a x) :
    ∃ f : ℝ → E, f ≠ 0 ∧ PsiRiemannLiouvilleIntegrable α a ψ f x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨fun _ ↦ v, fun h ↦ hv (congrFun h 0),
    psiRiemannLiouvilleIntegrable_of_continuousOn hα hψ continuousOn_const⟩

/-- Negative non-tautology witness for `PsiRiemannLiouvilleIntegrable` on `[Nontrivial E]`. -/
theorem exists_not_psiRiemannLiouvilleIntegrable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {α a x : ℝ} {ψ : ℝ → ℝ} (hα : 0 < α) (hax : a < x)
    (hψ : IsFractionalScale ψ a x) :
    ∃ f : ℝ → E, ¬ PsiRiemannLiouvilleIntegrable α a ψ f x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun t ↦ (ψ x - ψ t) ^ (-α) • v, fun h ↦ ?_⟩
  rw [psiRiemannLiouvilleIntegrable_iff_riemannLiouvilleIntegrable hψ (right_mem_Icc.mpr hax.le),
    riemannLiouvilleIntegrable_iff] at h
  have hG := Real.Gamma_pos_of_pos hα
  have hψax := hψ.strictMonoOn (left_mem_Icc.mpr hax.le) (right_mem_Icc.mpr hax.le) hax
  have hcongr : IntegrableOn (fun u : ℝ ↦ (‖v‖ / Real.Gamma α) * (ψ x - u)⁻¹)
      (Ioo (ψ a) (ψ x)) := h.norm.congr <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hxu : 0 < ψ x - u := sub_pos.mpr hu.2
    rw [comp_scaleInv hψ hax.le (Ioo_subset_Icc_self hu), smul_smul, norm_smul,
      Real.norm_eq_abs, mul_comm (_ / _), ← mul_div_assoc, ← Real.rpow_add hxu,
      show -α + (α - 1) = -1 by ring, Real.rpow_neg_one, abs_div,
      abs_of_pos (inv_pos.mpr hxu), abs_of_pos hG]; ring
  have hinv := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
    (div_ne_zero (norm_pos_iff.mpr hv).ne' hG.ne')) _).mp hcongr
  have hI : IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume 0 (ψ x - ψ a) := by
    simpa [sub_self] using
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le hψax.le).mpr hinv).comp_sub_left (ψ x)).symm
  rw [intervalIntegrable_inv_iff] at hI
  rcases hI with h0 | h1
  · linarith
  · exact h1 (by rw [uIcc_of_le (sub_pos.mpr hψax).le]; exact ⟨le_rfl, (sub_pos.mpr hψax).le⟩)
end Witnesses
end FractionalCalculus
