module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddOrthogonality
public import Mathlib.Algebra.MonoidAlgebra.Basic
import TauCeti.CategoryTheory.Monoidal.Pivotal.Biproduct
import TauCeti.CategoryTheory.Monoidal.Pivotal.Simple
import TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor

/-!
# Type-$B_r$ Weyl Numerators, Spinor Pieri Rule, and Categorical Bridge

Develops:
1. Combinatorial type-$B_r$ dominant weights (`IsSoOddDom`), Weyl alternating numerators
   (`soOddWeylNum`), the spinor Pieri multiplication rule (`soOddSpinorChar_mul_weylNum`),
   coefficient extraction (`coeff_soOddWeylNum_dom`), and trigonometric specialization
   (`soOddCharEval_weylNum`).
2. The categorical bridge `soOddModularFusionRingOfRealization`, which turns any locally small
   `ℂ`-linear finite semisimple spherical ribbon category realizing the $\mathfrak{so}_{2r+1}$
   unit, quantum dimensions, ribbon twists, and Hopf links into a `ModularFusionRing` satisfying
   `IsSoOddKacPetersonRing` and `ExistsModularRealization`.
-/

@[expose] public section

namespace CategoryTheory

open Category Limits MonoidalCategory BraidedCategory ExactPairing
open scoped Matrix

/-! ### Combinatorial Type-$B_r$ Weyl Numerators and Spinor Character Ring -/

/-- Dominant integral weight predicate for $\mathfrak{so}_{2r+1}$ in doubled coordinates
$w = 2\lambda \in \mathbb{Z}^r$: all coordinates share parity, are nonnegative, and are weakly
decreasing. -/
def IsSoOddDom (r : ℕ) (w : Fin r → ℤ) : Prop :=
  (∀ a b : Fin r, w a % 2 = w b % 2) ∧ (∀ a : Fin r, 0 ≤ w a) ∧
    (∀ a b : Fin r, a ≤ b → w b ≤ w a)

instance instDecidablePredIsSoOddDom (r : ℕ) : DecidablePred (IsSoOddDom r) := fun w ↦ by
  unfold IsSoOddDom; infer_instance

/-- Doubled Weyl vector $2\rho = (2r - 1, 2r - 3, \dots, 1)$ for $\mathfrak{so}_{2r+1}$. -/
def soOddTwoRho (r : ℕ) (a : Fin r) : ℤ := 2 * (r : ℤ) - 2 * (a.1 : ℤ) - 1

@[simp]
lemma soOddTwoRho_def (r : ℕ) (a : Fin r) :
    soOddTwoRho r a = 2 * (r : ℤ) - 2 * (a.1 : ℤ) - 1 := rfl

/-- Every alcove weight is dominant. -/
lemma IsSoOddAlcove.isSoOddDom {r k : ℕ} {w : Fin r → ℤ} (hw : IsSoOddAlcove r k w) :
    IsSoOddDom r w :=
  ⟨hw.1, fun a ↦ (hw.2.1 a).1, hw.2.2.1⟩

/-- The shifted weight $w + 2\rho$ of a dominant weight is strictly positive and strictly
decreasing. -/
lemma isSoOddDom_add_twoRho {r : ℕ} {w : Fin r → ℤ} (hw : IsSoOddDom r w) :
    (∀ a : Fin r, 0 < w a + soOddTwoRho r a) ∧
    (∀ a b : Fin r, a < b → w b + soOddTwoRho r b < w a + soOddTwoRho r a) := by
  refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩
  · simp only [soOddTwoRho_def]; have := hw.2.1 a; have := a.2; omega
  · simp only [soOddTwoRho_def]; have := hw.2.2 a b hab.le; have : a.1 < b.1 := hab; omega

/-- Signed permutation action on $\mathbb{Z}^r$: `(σ, ε) · μ` sends `a` to `(±1) * μ (σ a)`. -/
def soOddWeylAct {r : ℕ} (σ : Equiv.Perm (Fin r)) (ε : Fin r → Bool) (μ : Fin r → ℤ) :
    Fin r → ℤ :=
  fun a ↦ (if ε a then -1 else 1) * μ (σ a)

@[simp]
lemma soOddWeylAct_apply {r : ℕ} (σ : Equiv.Perm (Fin r)) (ε : Fin r → Bool)
    (μ : Fin r → ℤ) (a : Fin r) :
    soOddWeylAct σ ε μ a = (if ε a then -1 else 1) * μ (σ a) := rfl

/-- Sign of `(σ, ε)` in the hyperoctahedral Weyl group $W(B_r)$. -/
def soOddWeylSign {r : ℕ} (σ : Equiv.Perm (Fin r)) (ε : Fin r → Bool) : ℤ :=
  (Equiv.Perm.sign σ : ℤ) * ∏ a : Fin r, if ε a then (-1 : ℤ) else 1

lemma soOddWeylSign_def {r : ℕ} (σ : Equiv.Perm (Fin r)) (ε : Fin r → Bool) :
    soOddWeylSign σ ε = (Equiv.Perm.sign σ : ℤ) * ∏ a : Fin r, if ε a then (-1 : ℤ) else 1 := rfl

/-- Type-$B_r$ Weyl alternating numerator $A_\mu = \sum_{w \in W(B_r)} \mathrm{sgn}(w) e^{w\mu}$
in the group ring $\mathbb{Z}[\mathbb{Z}^r]$. -/
noncomputable def soOddWeylNum (r : ℕ) (μ : Fin r → ℤ) : AddMonoidAlgebra ℤ (Fin r → ℤ) :=
  ∑ σ : Equiv.Perm (Fin r), ∑ ε : Fin r → Bool,
    AddMonoidAlgebra.single (soOddWeylAct σ ε μ) (soOddWeylSign σ ε)

lemma soOddWeylNum_def (r : ℕ) (μ : Fin r → ℤ) :
    soOddWeylNum r μ = ∑ σ : Equiv.Perm (Fin r), ∑ ε : Fin r → Bool,
      AddMonoidAlgebra.single (soOddWeylAct σ ε μ) (soOddWeylSign σ ε) := rfl

/-- Type-$B_r$ Weyl denominator $A_{2\rho} \in \mathbb{Z}[\mathbb{Z}^r]$. -/
noncomputable def soOddWeylDen (r : ℕ) : AddMonoidAlgebra ℤ (Fin r → ℤ) :=
  soOddWeylNum r (soOddTwoRho r)

@[simp]
lemma soOddWeylDen_def (r : ℕ) : soOddWeylDen r = soOddWeylNum r (soOddTwoRho r) := rfl

/-- Formal character $\chi_S = \sum_{\delta \in \{\pm 1\}^r} e^\delta$ of the spinor module in
doubled coordinates. -/
noncomputable def soOddSpinorChar (r : ℕ) : AddMonoidAlgebra ℤ (Fin r → ℤ) :=
  ∑ δ : Fin r → Bool, AddMonoidAlgebra.single (fun a ↦ if δ a then (-1 : ℤ) else 1) (1 : ℤ)

lemma soOddSpinorChar_def (r : ℕ) :
    soOddSpinorChar r = ∑ δ : Fin r → Bool,
      AddMonoidAlgebra.single (fun a ↦ if δ a then (-1 : ℤ) else 1) (1 : ℤ) := rfl

/-- `soOddWeylNum` vanishes whenever some coordinate of $\mu$ is zero. -/
theorem soOddWeylNum_eq_zero_of_coord_zero {r : ℕ} {μ : Fin r → ℤ} (a0 : Fin r) (h0 : μ a0 = 0) :
    soOddWeylNum r μ = 0 := by
  simp only [soOddWeylNum_def]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  let b0 : Fin r := σ.symm a0
  let flip : (Fin r → Bool) → (Fin r → Bool) := fun ε b ↦ if b = b0 then !ε b else ε b
  have hflip_inv : ∀ ε, flip (flip ε) = ε := fun ε ↦ by
    funext b; by_cases hb : b = b0 <;> simp [flip, hb]
  have hact : ∀ ε, soOddWeylAct σ (flip ε) μ = soOddWeylAct σ ε μ := fun ε ↦ by
    funext b; simp only [soOddWeylAct_apply, flip]
    by_cases hb : b = b0
    · subst hb; simp [b0, h0]
    · simp [hb]
  have hsgn : ∀ ε, soOddWeylSign σ (flip ε) = -soOddWeylSign σ ε := fun ε ↦ by
    simp only [soOddWeylSign_def]
    rw [← mul_neg]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b0),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b0), ← neg_mul]
    congr 1
    · simp only [flip, ↓reduceIte]; cases ε b0 <;> norm_num
    · refine Finset.prod_congr rfl fun b hb ↦ ?_
      simp [flip, (Finset.mem_erase.mp hb).1]
  have hneg :
      (∑ ε : Fin r → Bool, AddMonoidAlgebra.single (soOddWeylAct σ ε μ) (soOddWeylSign σ ε)) =
      -(∑ ε : Fin r → Bool, AddMonoidAlgebra.single (soOddWeylAct σ ε μ) (soOddWeylSign σ ε)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun ε _ ↦ flip ε) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ by simpa [hflip_inv] using congrArg flip h)
      (fun ε _ ↦ ⟨flip ε, Finset.mem_univ _, hflip_inv ε⟩) (fun ε _ ↦ ?_)
    rw [hact ε, hsgn ε, AddMonoidAlgebra.single_neg, neg_neg]
  ext w
  have hw := congrArg (fun f : AddMonoidAlgebra ℤ (Fin r → ℤ) ↦ f.coeff w) hneg
  simp only [AddMonoidAlgebra.coeff_neg, AddMonoidAlgebra.coeff_zero, Finsupp.neg_apply,
    Finsupp.zero_apply] at hw ⊢
  omega

/-- `soOddWeylNum` vanishes whenever two distinct coordinates of $\mu$ are equal. -/
theorem soOddWeylNum_eq_zero_of_coord_eq {r : ℕ} {μ : Fin r → ℤ} {a1 a2 : Fin r} (hne : a1 ≠ a2)
    (heq : μ a1 = μ a2) : soOddWeylNum r μ = 0 := by
  simp only [soOddWeylNum_def]
  let sw : Equiv.Perm (Fin r) := Equiv.swap a1 a2
  let pair : Equiv.Perm (Fin r) → Equiv.Perm (Fin r) := fun σ ↦ sw * σ
  have hpair_inv : ∀ σ, pair (pair σ) = σ := fun σ ↦ by
    simp [pair, ← mul_assoc, sw, Equiv.swap_mul_self]
  have hact : ∀ σ ε, soOddWeylAct (pair σ) ε μ = soOddWeylAct σ ε μ := fun σ ε ↦ by
    funext b; simp only [soOddWeylAct_apply, pair, Equiv.Perm.coe_mul, Function.comp_apply, sw]
    congr 1
    by_cases h1 : σ b = a1
    · rw [h1, Equiv.swap_apply_left, heq]
    · by_cases h2 : σ b = a2
      · rw [h2, Equiv.swap_apply_right, heq]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hsgn : ∀ σ ε, soOddWeylSign (pair σ) ε = -soOddWeylSign σ ε := fun σ ε ↦ by
    simp only [soOddWeylSign_def, pair, map_mul, sw, Equiv.Perm.sign_swap hne, Units.val_mul,
      Units.val_neg, Units.val_one]
    ring
  have hneg :
      (∑ σ : Equiv.Perm (Fin r), ∑ ε : Fin r → Bool,
        AddMonoidAlgebra.single (soOddWeylAct σ ε μ) (soOddWeylSign σ ε)) =
      -(∑ σ : Equiv.Perm (Fin r), ∑ ε : Fin r → Bool,
        AddMonoidAlgebra.single (soOddWeylAct σ ε μ) (soOddWeylSign σ ε)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun σ _ ↦ pair σ) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ by simpa [hpair_inv] using congrArg pair h)
      (fun σ _ ↦ ⟨pair σ, Finset.mem_univ _, hpair_inv σ⟩) (fun σ _ ↦ ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [hact σ ε, hsgn σ ε, AddMonoidAlgebra.single_neg, neg_neg]
  ext w
  have hw := congrArg (fun f : AddMonoidAlgebra ℤ (Fin r → ℤ) ↦ f.coeff w) hneg
  simp only [AddMonoidAlgebra.coeff_neg, AddMonoidAlgebra.coeff_zero, Finsupp.neg_apply,
    Finsupp.zero_apply] at hw ⊢
  omega

/-- **Spinor Pieri rule in Weyl numerator form**: for every dominant weight $w$,
$$\chi_S \cdot A_{w + 2\rho} = \sum_{\substack{\delta \in \{\pm 1\}^r \\ w + \delta \text{ dom}}}
  A_{(w + \delta) + 2\rho}.$$ -/
theorem soOddSpinorChar_mul_weylNum {r : ℕ} {w : Fin r → ℤ} (hw : IsSoOddDom r w) :
    soOddSpinorChar r * soOddWeylNum r (w + soOddTwoRho r) =
      ∑ δ ∈ Finset.univ.filter (fun δ : Fin r → Bool ↦
          IsSoOddDom r (fun a ↦ w a + if δ a then -1 else 1)),
        soOddWeylNum r (fun a ↦ w a + (if δ a then -1 else 1) + soOddTwoRho r a) := by
  have hstep1 :
      soOddSpinorChar r * soOddWeylNum r (w + soOddTwoRho r) =
      ∑ δ : Fin r → Bool,
        soOddWeylNum r (fun a ↦ w a + (if δ a then -1 else 1) + soOddTwoRho r a) := by
    rw [soOddSpinorChar_def, soOddWeylNum_def, Finset.sum_mul]
    simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single, one_mul]
    calc
      ∑ δ : Fin r → Bool, ∑ σ : Equiv.Perm (Fin r), ∑ ε : Fin r → Bool,
          AddMonoidAlgebra.single ((fun a ↦ if δ a then (-1 : ℤ) else 1) +
            soOddWeylAct σ ε (w + soOddTwoRho r)) (soOddWeylSign σ ε)
          = ∑ σ : Equiv.Perm (Fin r), ∑ δ : Fin r → Bool, ∑ ε : Fin r → Bool,
              AddMonoidAlgebra.single ((fun a ↦ if δ a then (-1 : ℤ) else 1) +
                soOddWeylAct σ ε (w + soOddTwoRho r)) (soOddWeylSign σ ε) :=
            Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin r), ∑ ε : Fin r → Bool, ∑ δ : Fin r → Bool,
              AddMonoidAlgebra.single ((fun a ↦ if δ a then (-1 : ℤ) else 1) +
                soOddWeylAct σ ε (w + soOddTwoRho r)) (soOddWeylSign σ ε) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin r), ∑ ε : Fin r → Bool, ∑ δ : Fin r → Bool,
              AddMonoidAlgebra.single (soOddWeylAct σ ε
                (fun a ↦ w a + (if δ a then (-1 : ℤ) else 1) + soOddTwoRho r a))
                (soOddWeylSign σ ε) := by
            refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun ε _ ↦ ?_
            let bij : (Fin r → Bool) → (Fin r → Bool) :=
              fun δ a ↦ xor (ε (σ.symm a)) (δ (σ.symm a))
            have hbij_inv : ∀ δ, bij (fun a ↦ xor (ε a) (δ (σ a))) = δ := fun δ ↦ by
              funext a; simp [bij]
            refine Finset.sum_bij (fun δ _ ↦ bij δ) (fun _ _ ↦ Finset.mem_univ _)
              (fun δ₁ _ δ₂ _ h ↦ by
                funext b
                have hb := congrFun h (σ b)
                simp only [bij, Equiv.symm_apply_apply] at hb
                cases h1 : ε b <;> cases h2 : δ₁ b <;> cases h3 : δ₂ b <;>
                  simp [h1, h2, h3] at hb ⊢)
              (fun δ _ ↦ ⟨fun a ↦ xor (ε a) (δ (σ a)), Finset.mem_univ _, hbij_inv δ⟩)
              (fun δ _ ↦ ?_)
            congr 1; funext a
            simp only [Pi.add_apply, soOddWeylAct_apply, bij, Equiv.symm_apply_apply]
            cases ε a <;> cases δ a <;> simp <;> ring
      _ = ∑ σ : Equiv.Perm (Fin r), ∑ δ : Fin r → Bool, ∑ ε : Fin r → Bool,
              AddMonoidAlgebra.single (soOddWeylAct σ ε
                (fun a ↦ w a + (if δ a then (-1 : ℤ) else 1) + soOddTwoRho r a))
                (soOddWeylSign σ ε) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ δ : Fin r → Bool, ∑ σ : Equiv.Perm (Fin r), ∑ ε : Fin r → Bool,
              AddMonoidAlgebra.single (soOddWeylAct σ ε
                (fun a ↦ w a + (if δ a then (-1 : ℤ) else 1) + soOddTwoRho r a))
                (soOddWeylSign σ ε) :=
            Finset.sum_comm
  rw [hstep1]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun δ _ hnot ↦ ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
  have hpar : ∀ a b : Fin r, (w a + if δ a then -1 else 1) % 2 =
      (w b + if δ b then -1 else 1) % 2 := fun a b ↦ by
    have h := hw.1 a b
    cases δ a <;> cases δ b <;> simp <;> omega
  by_cases hneg : ∃ a : Fin r, w a + (if δ a then -1 else 1) < 0
  · obtain ⟨a, ha⟩ := hneg
    have ha2 : a.1 < r := a.2
    have hwa0 : w a = 0 := by have := hw.2.1 a; cases h : δ a <;> simp [h] at ha <;> omega
    have hlast0 : w ⟨r - 1, by omega⟩ = 0 := by
      have hle := hw.2.2 a ⟨r - 1, by omega⟩ (by change a.1 ≤ r - 1; omega)
      have hge := hw.2.1 ⟨r - 1, by omega⟩
      omega
    by_cases halast : a.1 = r - 1
    · refine soOddWeylNum_eq_zero_of_coord_zero a ?_
      simp only [soOddTwoRho_def]; cases h : δ a <;> simp [h] at ha ⊢ <;> omega
    · by_cases hdlast : δ ⟨r - 1, by omega⟩ = true
      · refine soOddWeylNum_eq_zero_of_coord_zero ⟨r - 1, by omega⟩ ?_
        simp only [soOddTwoRho_def, hlast0, hdlast, ↓reduceIte]; omega
      · have hda : δ a = true := by cases h : δ a <;> simp [h, hwa0] at ha ⊢
        have hex_step : ∃ c : ℕ, ∃ hc : c + 1 < r,
            w ⟨c, by omega⟩ = 0 ∧ δ ⟨c, by omega⟩ = true ∧ δ ⟨c + 1, hc⟩ = false := by
          have hP : ∃ n : ℕ, ∃ hn : n < r, a.1 ≤ n ∧ w ⟨n, hn⟩ = 0 ∧ δ ⟨n, hn⟩ = true ∧
              ∀ m, ∀ hm : m < r, n < m → δ ⟨m, hm⟩ = false := by
            let S := (Finset.univ : Finset (Fin r)).filter fun b ↦ a ≤ b ∧ δ b = true
            have hSne : S.Nonempty := ⟨a, by simp [S, hda]⟩
            let bmax := S.max' hSne
            have hbmax_mem : bmax ∈ S := Finset.max'_mem S hSne
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hbmax_mem
            have hwb : w bmax = 0 := by
              have hle := hw.2.2 a bmax hbmax_mem.1
              have hge := hw.2.1 bmax; omega
            refine ⟨bmax.1, bmax.2, hbmax_mem.1, hwb, hbmax_mem.2, fun m hm hgt ↦ ?_⟩
            by_contra hne
            have htrue : δ ⟨m, hm⟩ = true := by cases h : δ ⟨m, hm⟩ <;> simp_all
            have hmem' : (⟨m, hm⟩ : Fin r) ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨le_trans hbmax_mem.1 (le_of_lt hgt), htrue⟩
            have hle' : (⟨m, hm⟩ : Fin r) ≤ bmax := Finset.le_max' S _ hmem'
            exact Nat.not_le_of_lt hgt hle'
          obtain ⟨n, hn, _, hwn, hdn, hmax⟩ := hP
          have hlt : n + 1 < r := by
            by_contra hge
            have heq : (⟨n, hn⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq] at hdn; exact hdlast hdn
          exact ⟨n, hlt, hwn, hdn, hmax (n + 1) hlt (Nat.lt_succ_self n)⟩
        obtain ⟨c, hc, hwc, hdc, hdc1⟩ := hex_step
        have hwc1 : w ⟨c + 1, hc⟩ = 0 := by
          have hle := hw.2.2 ⟨c, by omega⟩ ⟨c + 1, hc⟩ (by change c ≤ c + 1; omega)
          have hge := hw.2.1 ⟨c + 1, hc⟩; omega
        refine soOddWeylNum_eq_zero_of_coord_eq (a1 := ⟨c, by omega⟩) (a2 := ⟨c + 1, hc⟩)
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega) ?_
        simp only [soOddTwoRho_def, hwc, hwc1, hdc, hdc1, Bool.false_eq_true, ↓reduceIte]
        omega
  · push Not at hneg
    have hnot_anti : ¬ ∀ a b : Fin r, a ≤ b →
        w b + (if δ b then -1 else 1) ≤ w a + (if δ a then -1 else 1) :=
      fun h ↦ hnot ⟨hpar, hneg, h⟩
    push Not at hnot_anti
    obtain ⟨a, b, hab, hlt⟩ := hnot_anti
    have hweq : w a = w b := by
      have hle := hw.2.2 a b hab; have hp := hw.1 a b
      cases h1 : δ a <;> cases h2 : δ b <;> simp [h1, h2] at hlt <;> omega
    have hda : δ a = true := by
      cases h1 : δ a <;> cases h2 : δ b <;> simp [h1, h2, hweq] at hlt ⊢; omega
    have hdb : δ b = false := by cases h : δ b <;> simp [h, hda, hweq] at hlt ⊢
    have hex_adj : ∃ c : ℕ, ∃ hc : c + 1 < r,
        a.1 ≤ c ∧ c + 1 ≤ b.1 ∧ δ ⟨c, by omega⟩ = true ∧ δ ⟨c + 1, hc⟩ = false := by
      let S := (Finset.univ : Finset (Fin r)).filter fun x ↦ a ≤ x ∧ x ≤ b ∧ δ x = true
      have hSne : S.Nonempty := ⟨a, by simp [S, hab, hda]⟩
      let x := S.max' hSne
      have hx : x ∈ S := Finset.max'_mem S hSne
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxb : x < b := lt_of_le_of_ne hx.2.1 fun h ↦ by
        have hbx : δ b = true := h ▸ hx.2.2
        simp [hdb] at hbx
      have hc : x.1 + 1 < r := by have := b.2; omega
      refine ⟨x.1, hc, hx.1, Nat.succ_le_of_lt hxb, hx.2.2, ?_⟩
      by_contra hne
      have htrue : δ ⟨x.1 + 1, hc⟩ = true := by cases h : δ ⟨x.1 + 1, hc⟩ <;> simp_all
      have hmem' : (⟨x.1 + 1, hc⟩ : Fin r) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨le_trans hx.1 (by change x.1 ≤ x.1 + 1; omega), Nat.succ_le_of_lt hxb, htrue⟩
      have hle' := Finset.le_max' S _ hmem'
      exact Nat.not_succ_le_self x.1 hle'
    obtain ⟨c, hc, hac, hcb, hdc, hdc1⟩ := hex_adj
    have hwc : w ⟨c, by omega⟩ = w a := le_antisymm (hw.2.2 a ⟨c, by omega⟩ hac)
      (hweq ▸ hw.2.2 ⟨c, by omega⟩ b (by change c ≤ b.1; omega))
    have hwc1 : w ⟨c + 1, hc⟩ = w a :=
      le_antisymm (hw.2.2 a ⟨c + 1, hc⟩ (by change a.1 ≤ c + 1; omega))
        (hweq ▸ hw.2.2 ⟨c + 1, hc⟩ b hcb)
    refine soOddWeylNum_eq_zero_of_coord_eq (a1 := ⟨c, by omega⟩) (a2 := ⟨c + 1, hc⟩)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega) ?_
    simp only [soOddTwoRho_def, hwc, hwc1, hdc, hdc1, Bool.false_eq_true, ↓reduceIte]
    omega

/-- Coefficient of `e^{w + 2ρ}` in `soOddWeylNum r (v + 2ρ)` is `1` if `w = v` and `0` otherwise. -/
theorem coeff_soOddWeylNum_dom {r : ℕ} {w v : Fin r → ℤ} (hw : IsSoOddDom r w)
    (hv : IsSoOddDom r v) :
    (soOddWeylNum r (v + soOddTwoRho r)).coeff (w + soOddTwoRho r) = if w = v then 1 else 0 := by
  have hsum : (soOddWeylNum r (v + soOddTwoRho r)).coeff (w + soOddTwoRho r) =
      ∑ σ : Equiv.Perm (Fin r), ∑ ε : Fin r → Bool,
        if soOddWeylAct σ ε (v + soOddTwoRho r) = w + soOddTwoRho r then
          soOddWeylSign σ ε else 0 := by
    simp only [soOddWeylNum_def, AddMonoidAlgebra.coeff_sum]
    change Finsupp.applyAddHom (w + soOddTwoRho r) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    exact Finsupp.single_apply
  rw [hsum]
  have ⟨hwpos, hwanti⟩ := isSoOddDom_add_twoRho hw
  have ⟨hvpos, hvanti⟩ := isSoOddDom_add_twoRho hv
  have huniq : ∀ (σ : Equiv.Perm (Fin r)) (ε : Fin r → Bool),
      soOddWeylAct σ ε (v + soOddTwoRho r) = w + soOddTwoRho r ↔
        w = v ∧ σ = 1 ∧ ε = fun _ ↦ false := by
    intro σ ε
    constructor
    · intro h
      have hε : ε = fun _ ↦ false := by
        funext a
        have ha := congrFun h a
        simp only [soOddWeylAct_apply, Pi.add_apply] at ha
        cases hεa : ε a
        · rfl
        · simp only [hεa, ↓reduceIte, neg_one_mul] at ha
          have h1 := hwpos a; have h2 := hvpos (σ a); omega
      subst hε
      have hact_eq : ∀ a : Fin r, (v + soOddTwoRho r) (σ a) = (w + soOddTwoRho r) ((1 :
          Equiv.Perm (Fin r)) a) := fun a ↦ by
        have ha := congrFun h a
        simp only [soOddWeylAct_apply, Bool.false_eq_true, ↓reduceIte, one_mul] at ha
        simpa using ha
      obtain ⟨hσ, hvw⟩ := strictAnti_perm_eq hvanti hwanti hact_eq
      subst hσ
      refine ⟨?_, rfl, rfl⟩
      funext a
      have ha := congrFun hvw a
      omega
    · rintro ⟨rfl, rfl, rfl⟩
      funext a; simp [soOddWeylAct_apply]
  by_cases hwv : w = v
  · subst hwv
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
    · rw [Finset.sum_eq_single (fun _ : Fin r ↦ false)]
      · have hid : soOddWeylAct (1 : Equiv.Perm (Fin r)) (fun _ ↦ false) (w + soOddTwoRho r) =
            w + soOddTwoRho r := (huniq 1 (fun _ ↦ false)).mpr ⟨rfl, rfl, rfl⟩
        simp [hid, soOddWeylSign_def]
      · intro ε _ hε
        have hne : soOddWeylAct (1 : Equiv.Perm (Fin r)) ε (w + soOddTwoRho r) ≠
            w + soOddTwoRho r := fun h ↦ hε ((huniq 1 ε).mp h).2.2
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro σ _ hσ
      refine Finset.sum_eq_zero fun ε _ ↦ ?_
      have hne : soOddWeylAct σ ε (w + soOddTwoRho r) ≠ w + soOddTwoRho r :=
        fun h ↦ hσ ((huniq σ ε).mp h).2.1
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hwv, ↓reduceIte]
    refine Finset.sum_eq_zero fun σ _ ↦ Finset.sum_eq_zero fun ε _ ↦ ?_
    have hne : soOddWeylAct σ ε (v + soOddTwoRho r) ≠ w + soOddTwoRho r :=
      fun h ↦ hwv ((huniq σ ε).mp h).1
    simp [hne]

/-- Evaluation homomorphism `AddMonoidAlgebra ℤ (Fin r → ℤ) →+* ℂ` sending
`e^w ↦ exp(i ∑ w_a θ_a)`. -/
noncomputable def soOddCharEval (r : ℕ) (θ : Fin r → ℝ) :
    AddMonoidAlgebra ℤ (Fin r → ℤ) →+* ℂ :=
  (AddMonoidAlgebra.lift ℤ ℂ (Fin r → ℤ)
    { toFun := fun (w : Multiplicative (Fin r → ℤ)) ↦
        Complex.exp (Complex.I * ∑ a : Fin r, (((Multiplicative.toAdd w) a : ℤ) : ℂ) * (θ a : ℂ))
      map_one' := by simp
      map_mul' := fun w₁ w₂ ↦ by
        rw [← Complex.exp_add]
        congr 1
        simp only [toAdd_mul, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
          mul_add] }).toRingHom

/-- Evaluating `soOddWeylNum r μ` at `θ` gives `(2i)^r * det_{a, b} sin(μ_a θ_b)`. -/
theorem soOddCharEval_weylNum (r : ℕ) (θ : Fin r → ℝ) (μ : Fin r → ℤ) :
    soOddCharEval r θ (soOddWeylNum r μ) =
      (2 * Complex.I) ^ r *
        ((Matrix.det (Matrix.of fun a b : Fin r ↦ Real.sin ((μ a : ℝ) * θ b)) : ℝ) : ℂ) := by
  simp only [soOddWeylNum_def, map_sum, soOddCharEval, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AddMonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_ofAdd, zsmul_eq_mul]
  have hinner (σ : Equiv.Perm (Fin r)) :
      (∑ ε : Fin r → Bool,
        (soOddWeylSign σ ε : ℂ) *
          Complex.exp (Complex.I * ∑ a : Fin r,
            ((soOddWeylAct σ ε μ a : ℤ) : ℂ) * (θ a : ℂ))) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (2 * Complex.I) ^ r *
        ∏ a : Fin r, ((Real.sin ((μ (σ a) : ℝ) * θ a) : ℝ) : ℂ) := by
    have hterm (ε : Fin r → Bool) :
        (soOddWeylSign σ ε : ℂ) *
          Complex.exp (Complex.I * ∑ a : Fin r,
            ((soOddWeylAct σ ε μ a : ℤ) : ℂ) * (θ a : ℂ)) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ a : Fin r, ((if ε a then (-1 : ℂ) else 1) *
            Complex.exp (Complex.I * (if ε a then (-1 : ℂ) else 1) *
              (μ (σ a) : ℂ) * (θ a : ℂ))) := by
      simp only [soOddWeylSign_def, Int.cast_mul, Int.cast_prod, Finset.mul_sum, Complex.exp_sum,
        mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      cases h : ε a <;> simp only [h, soOddWeylAct_apply, Bool.false_eq_true, ↓reduceIte,
        one_mul, neg_one_mul, Int.cast_neg, Int.cast_one]
      congr 2; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (a : Fin r) (b : Bool) ↦ (if b then (-1 : ℂ) else 1) *
      Complex.exp (Complex.I * (if b then (-1 : ℂ) else 1) * (μ (σ a) : ℂ) * (θ a : ℂ)))]
    have hfac (a : Fin r) :
        (∑ b : Bool, (if b then (-1 : ℂ) else 1) *
          Complex.exp (Complex.I * (if b then (-1 : ℂ) else 1) * (μ (σ a) : ℂ) * (θ a : ℂ))) =
        (2 * Complex.I) * ((Real.sin ((μ (σ a) : ℝ) * θ a) : ℝ) : ℂ) := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, neg_one_mul, one_mul, mul_one, Complex.ofReal_sin,
        Complex.ofReal_mul, Complex.ofReal_intCast, Complex.sin]
      have h1 : Complex.I * -1 * (μ (σ a) : ℂ) * (θ a : ℂ) =
          -((μ (σ a) : ℂ) * (θ a : ℂ)) * Complex.I := by ring
      have h2 : Complex.I * (μ (σ a) : ℂ) * (θ a : ℂ) =
          (μ (σ a) : ℂ) * (θ a : ℂ) * Complex.I := by ring
      rw [h1, h2]
      have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      field_simp [h2I]
      rw [Complex.I_sq]; ring
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  simp_rw [hinner]
  rw [Matrix.det_apply, Complex.ofReal_sum]
  simp_rw [Units.smul_def, zsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_prod, Matrix.of_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  ring

/-! ### Categorical Bridge to `ModularFusionRing` and `ExistsModularRealization` -/

section CategoricalBridge

/-- Partial right trace over `Y` of the double braiding `β_{X, Y} ≫ β_{Y, X}`, giving a central
endomorphism of `X`. -/
private noncomputable def doubleBraidCentral {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C] (X Y : C) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ η_ Y Yᘁ ≫ (α_ X Y Yᘁ).inv ≫
    ((β_ X Y).hom ≫ (β_ Y X).hom) ▷ Yᘁ ≫ (α_ X Y Yᘁ).hom ≫
    X ◁ @ExactPairing.evaluation C _ _ Yᘁ Y (TauCeti.pivotalExactPairing Y) ≫ (ρ_ X).hom

private lemma trace_doubleBraidCentral {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C]
    [TauCeti.SphericalCategory C] (X Y : C) :
    TauCeti.trace (doubleBraidCentral X Y) = hopfLink X Y := by
  unfold doubleBraidCentral
  rw [hopfLink_def, TauCeti.trace_eq_rightTrace, TauCeti.trace_eq_rightTrace,
    ← TauCeti.rightTrace_tensorObj]

private lemma doubleBraidCentral_tensor {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C] (X Y Z : C) :
    doubleBraidCentral X (Y ⊗ Z) = doubleBraidCentral X Z ≫ doubleBraidCentral X Y := by
  -- Transport `(Y ⊗ Z)ᘁ` to `Zᘁ ⊗ Yᘁ` via `rightDualTensorIso Y Z`
  have h1 : doubleBraidCentral X (Y ⊗ Z) =
      (ρ_ X).inv ≫
        X ◁ (@ExactPairing.coevaluation C _ _ (Y ⊗ Z) (Zᘁ ⊗ Yᘁ)
          (@ExactPairing.tensor C _ _ Y Z Yᘁ Zᘁ _ _)) ≫
        (α_ X (Y ⊗ Z) (Zᘁ ⊗ Yᘁ)).inv ≫
        ((β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom) ▷ (Zᘁ ⊗ Yᘁ) ≫
        (α_ X (Y ⊗ Z) (Zᘁ ⊗ Yᘁ)).hom ≫
        X ◁ (@ExactPairing.evaluation C _ _ (Zᘁ ⊗ Yᘁ) (Y ⊗ Z)
          (@ExactPairing.tensor C _ _ Zᘁ Yᘁ Z Y (TauCeti.pivotalExactPairing Z)
            (TauCeti.pivotalExactPairing Y))) ≫
        (ρ_ X).hom := by
    simp only [doubleBraidCentral, TauCeti.pivotalExactPairing_tensor_evaluation]
    rw [← TauCeti.coevaluation_comp_whiskerLeft_rightDualTensorIso_hom Y Z]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hslide :
        (α_ X (Y ⊗ Z) (Y ⊗ Z)ᘁ).inv ≫
          ((β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom) ▷ (Y ⊗ Z)ᘁ ≫
          (α_ X (Y ⊗ Z) (Y ⊗ Z)ᘁ).hom ≫
          X ◁ (Y ⊗ Z) ◁ (rightDualTensorIso Y Z).hom =
        X ◁ (Y ⊗ Z) ◁ (rightDualTensorIso Y Z).hom ≫
          (α_ X (Y ⊗ Z) (Zᘁ ⊗ Yᘁ)).inv ≫
          ((β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom) ▷ (Zᘁ ⊗ Yᘁ) ≫
          (α_ X (Y ⊗ Z) (Zᘁ ⊗ Yᘁ)).hom := by
      have hex :
          ((β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom) ▷ (Y ⊗ Z)ᘁ ≫
            (X ⊗ Y ⊗ Z) ◁ (rightDualTensorIso Y Z).hom =
          (X ⊗ Y ⊗ Z) ◁ (rightDualTensorIso Y Z).hom ≫
            ((β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom) ▷ (Zᘁ ⊗ Yᘁ) :=
        (whisker_exchange ((β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom)
          (rightDualTensorIso Y Z).hom).symm
      calc
        _ = (α_ X (Y ⊗ Z) (Y ⊗ Z)ᘁ).inv ≫
              (((β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom) ▷ (Y ⊗ Z)ᘁ ≫
                (X ⊗ Y ⊗ Z) ◁ (rightDualTensorIso Y Z).hom) ≫
              (α_ X (Y ⊗ Z) (Zᘁ ⊗ Yᘁ)).hom := by monoidal
        _ = (α_ X (Y ⊗ Z) (Y ⊗ Z)ᘁ).inv ≫
              ((X ⊗ Y ⊗ Z) ◁ (rightDualTensorIso Y Z).hom ≫
                ((β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom) ▷ (Zᘁ ⊗ Yᘁ)) ≫
              (α_ X (Y ⊗ Z) (Zᘁ ⊗ Yᘁ)).hom := by rw [hex]
        _ = _ := by monoidal
    rw [reassoc_of% hslide]
  rw [h1, ExactPairing.tensor_coevaluation,
    @ExactPairing.tensor_evaluation C _ _ _ _ _ _ (TauCeti.pivotalExactPairing Z)
      (TauCeti.pivotalExactPairing Y)]
  -- Expand the double braiding `β_{X, Y ⊗ Z} ≫ β_{Y ⊗ Z, X}` via the two hexagons
  have hbraid :
      (β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom =
      (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
        Y ◁ ((β_ X Z).hom ≫ (β_ Z X).hom) ≫
        (α_ Y X Z).inv ≫ (β_ Y X).hom ▷ Z ≫ (α_ X Y Z).hom := by
    rw [braiding_tensor_right_hom, braiding_tensor_left_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [hbraid]
  -- Pull the inner `Z`-loop (`doubleBraidCentral X Z`) out past `β_{X, Y}` and `β_{Y, X}`
  have hnat : (β_ X Y).hom ≫ Y ◁ doubleBraidCentral X Z =
      doubleBraidCentral X Z ▷ Y ≫ (β_ X Y).hom :=
    (braiding_naturality_left (doubleBraidCentral X Z) Y).symm
  have hinner :
      (ρ_ X).inv ≫ X ◁ η_ Y Yᘁ ≫ (α_ X Y Yᘁ).inv ≫
        ((β_ X Y).hom ≫ Y ◁ doubleBraidCentral X Z ≫ (β_ Y X).hom) ▷ Yᘁ ≫
        (α_ X Y Yᘁ).hom ≫
        X ◁ @ExactPairing.evaluation C _ _ Yᘁ Y (TauCeti.pivotalExactPairing Y) ≫ (ρ_ X).hom =
      doubleBraidCentral X Z ≫ doubleBraidCentral X Y := by
    rw [← Category.assoc (β_ X Y).hom, hnat, Category.assoc, comp_whiskerRight, Category.assoc,
      ← associator_inv_naturality_left_assoc,
      whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
    rfl
  have hmid :
      (ρ_ (X ⊗ Y)).inv ≫ (X ⊗ Y) ◁ η_ Z Zᘁ ≫ (α_ (X ⊗ Y) Z Zᘁ).inv ≫
        ((β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ ((β_ X Z).hom ≫ (β_ Z X).hom) ≫
          (α_ Y X Z).inv ≫ (β_ Y X).hom ▷ Z) ▷ Zᘁ ≫ (α_ (X ⊗ Y) Z Zᘁ).hom ≫
        (X ⊗ Y) ◁ @ExactPairing.evaluation C _ _ Zᘁ Z (TauCeti.pivotalExactPairing Z) ≫
        (ρ_ (X ⊗ Y)).hom =
      (β_ X Y).hom ≫ Y ◁ doubleBraidCentral X Z ≫ (β_ Y X).hom := by
    have hL : (X ⊗ Y) ◁ η_ Z Zᘁ ≫ (β_ X Y).hom ▷ (Z ⊗ Zᘁ) =
        (β_ X Y).hom ▷ 𝟙_ C ≫ (Y ⊗ X) ◁ η_ Z Zᘁ :=
      whisker_exchange (β_ X Y).hom (η_ Z Zᘁ)
    have hR : (β_ Y X).hom ▷ (Z ⊗ Zᘁ) ≫
        (X ⊗ Y) ◁ @ExactPairing.evaluation C _ _ Zᘁ Z (TauCeti.pivotalExactPairing Z) =
        (Y ⊗ X) ◁ @ExactPairing.evaluation C _ _ Zᘁ Z (TauCeti.pivotalExactPairing Z) ≫
        (β_ Y X).hom ▷ 𝟙_ C :=
      (whisker_exchange (β_ Y X).hom
        (@ExactPairing.evaluation C _ _ Zᘁ Z (TauCeti.pivotalExactPairing Z))).symm
    calc
      _ = (ρ_ (X ⊗ Y)).inv ≫ ((X ⊗ Y) ◁ η_ Z Zᘁ ≫ (β_ X Y).hom ▷ (Z ⊗ Zᘁ)) ⊗≫
            Y ◁ ((β_ X Z).hom ≫ (β_ Z X).hom) ▷ Zᘁ ⊗≫
            ((β_ Y X).hom ▷ (Z ⊗ Zᘁ) ≫
              (X ⊗ Y) ◁ @ExactPairing.evaluation C _ _ Zᘁ Z (TauCeti.pivotalExactPairing Z)) ≫
            (ρ_ (X ⊗ Y)).hom := by monoidal
      _ = (ρ_ (X ⊗ Y)).inv ≫ ((β_ X Y).hom ▷ 𝟙_ C ≫ (Y ⊗ X) ◁ η_ Z Zᘁ) ⊗≫
            Y ◁ ((β_ X Z).hom ≫ (β_ Z X).hom) ▷ Zᘁ ⊗≫
            ((Y ⊗ X) ◁ @ExactPairing.evaluation C _ _ Zᘁ Z (TauCeti.pivotalExactPairing Z) ≫
              (β_ Y X).hom ▷ 𝟙_ C) ≫ (ρ_ (X ⊗ Y)).hom := by rw [hL, hR]
      _ = (β_ X Y).hom ≫ Y ◁ doubleBraidCentral X Z ≫ (β_ Y X).hom := by
            simp only [doubleBraidCentral]; monoidal
  rw [← hinner, ← hmid]
  monoidal

private lemma hopfLink_biproduct {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C]
    [TauCeti.SphericalCategory C] {ι : Type*} [Fintype ι] (X : C) (f : ι → C) [HasBiproduct f] :
    hopfLink X (⨁ f) = ∑ i : ι, hopfLink X (f i) := by
  simp only [hopfLink_def, TauCeti.trace_eq_rightTrace]
  have hid : 𝟙 (X ⊗ ⨁ f) = ∑ i : ι, (X ◁ biproduct.π f i) ≫ (X ◁ biproduct.ι f i) := by
    rw [← MonoidalCategory.whiskerLeft_id, ← biproduct.total, whiskerLeft_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MonoidalCategory.whiskerLeft_comp]
  calc
    TauCeti.rightTrace ((β_ X (⨁ f)).hom ≫ (β_ (⨁ f) X).hom)
        = TauCeti.rightTrace (𝟙 (X ⊗ ⨁ f) ≫ (β_ X (⨁ f)).hom ≫ (β_ (⨁ f) X).hom) := by
            rw [Category.id_comp]
    _ = ∑ i : ι, TauCeti.rightTrace
          (((X ◁ biproduct.π f i) ≫ (X ◁ biproduct.ι f i)) ≫
            (β_ X (⨁ f)).hom ≫ (β_ (⨁ f) X).hom) := by
          rw [hid, Preadditive.sum_comp, TauCeti.rightTrace_sum]
    _ = ∑ i : ι, TauCeti.rightTrace ((β_ X (f i)).hom ≫ (β_ (f i) X).hom) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Category.assoc, TauCeti.rightTrace_comm, Category.assoc, Category.assoc]
          have hnat :
              (X ◁ biproduct.ι f i) ≫ (β_ X (⨁ f)).hom ≫ (β_ (⨁ f) X).hom ≫
                (X ◁ biproduct.π f i) =
              (β_ X (f i)).hom ≫ (β_ (f i) X).hom ≫
                (X ◁ (biproduct.ι f i ≫ biproduct.π f i)) := by
            rw [braiding_naturality_right_assoc, braiding_naturality_left_assoc,
              ← MonoidalCategory.whiskerLeft_comp]
          rw [hnat, biproduct.ι_π_self, MonoidalCategory.whiskerLeft_id, Category.comp_id]

private lemma twist_hom_conj {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [TauCeti.BalancedCategory C] {X Y : C} (e : X ≅ Y) :
    e.hom ≫ TauCeti.BalancedCategory.twist.hom.app Y ≫ e.inv =
      TauCeti.BalancedCategory.twist.hom.app X := by
  have hnat := TauCeti.BalancedCategory.twist.hom.naturality e.hom
  dsimp only [Functor.id_map, Functor.id_obj] at hnat
  rw [← Category.assoc, hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **Categorical bridge for affine $\mathfrak{so}_{2r+1}$**: any locally small `ℂ`-linear finite
semisimple spherical ribbon category with finite-dimensional morphism spaces whose simple classes
biject with `soOddAlcove r k` and match the Kac--Peterson unit, quantum dimensions, ribbon twists,
and Hopf links realizes a `ModularFusionRing` satisfying `IsSoOddKacPetersonRing` and
`ExistsModularRealization`. -/
theorem soOddModularFusionRingOfRealization {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (D : Type 1) [Category.{0} D] [Abelian D] [Linear ℂ D]
    [TauCeti.IsFiniteSemisimpleCategory D] [MonoidalCategory D] [MonoidalPreadditive D]
    [MonoidalLinear ℂ D] [BraidedCategory D] [RigidCategory D] [TauCeti.PivotalCategory D]
    [TauCeti.SphericalCategory D] [TauCeti.BalancedCategory D] [TauCeti.RibbonCategory D]
    [Simple (𝟙_ D)] [∀ X Y : D, FiniteDimensional ℂ (X ⟶ Y)]
    (e : soOddAlcove r k ≃ TauCeti.SimpleClasses D)
    (hunit : e (soOddUnit r k) = TauCeti.SimpleClasses.classOf (𝟙_ D))
    (hqdim : ∀ i : soOddAlcove r k,
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (TauCeti.quantumDim (e i).repr)) =
        (soOddQDim r k i : ℂ))
    (htwist : ∀ i : soOddAlcove r k,
      TauCeti.BalancedCategory.twist.hom.app (e i).repr =
        soOddTwist r k i • 𝟙 (e i).repr)
    (hsMatrix : ∀ i j : soOddAlcove r k,
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (hopfLink (e i).repr (e j).repr)) =
        (soOddSMatrix r k i j : ℂ)) :
    ∃ M : ModularFusionRing (soOddAlcove r k),
      IsSoOddKacPetersonRing r k hr (Equiv.refl _) M ∧ ExistsModularRealization M := by
  let fusion : soOddAlcove r k → soOddAlcove r k → soOddAlcove r k → ℕ :=
    fun i j m ↦ TauCeti.simpleMultiplicities ((e i).repr ⊗ (e j).repr) (e m)
  have hunit_iso : (e (soOddUnit r k)).repr ≅ 𝟙_ D := by
    have h1 := TauCeti.SimpleClasses.classOfReprIso (𝟙_ D)
    rw [← hunit] at h1
    exact h1
  have hfusion_comm (i j m : soOddAlcove r k) : fusion i j m = fusion j i m := by
    simp only [fusion]
    rw [TauCeti.simpleMultiplicities_eq_of_iso (β_ (e i).repr (e j).repr)]
  have hfusion_unit_left (i j : soOddAlcove r k) :
      fusion (soOddUnit r k) i j = if i = j then 1 else 0 := by
    classical
    simp only [fusion]
    have hiso : (e (soOddUnit r k)).repr ⊗ (e i).repr ≅ (e i).repr :=
      tensorIso hunit_iso (Iso.refl _) ≪≫ λ_ (e i).repr
    rw [TauCeti.simpleMultiplicities_eq_of_iso hiso, TauCeti.simpleMultiplicities_simple,
      TauCeti.SimpleClasses.classOf_repr, Finsupp.single_apply]
    simp only [e.injective.eq_iff]
  have hsMatrix_orthogC (i j : soOddAlcove r k) :
      ∑ x : soOddAlcove r k, (soOddSMatrix r k i x : ℂ) * star (soOddSMatrix r k j x : ℂ) =
        if i = j then ((∑ m : soOddAlcove r k, soOddQDim r k m ^ 2 : ℝ) : ℂ) else 0 := by
    simp only [Complex.star_def, Complex.conj_ofReal]
    have h := congrArg Complex.ofReal (soOddSMatrix_orthog hr hk i j)
    rw [Complex.ofReal_sum] at h
    simpa only [Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_zero] using h
  -- Categorical character identity: `S_{a,x} * S_{b,x} / d_x = ∑_m N_{a,b}^m * S_{m,x}`
  have hchar (a b x : soOddAlcove r k) :
      (soOddSMatrix r k a x : ℂ) * (soOddSMatrix r k b x : ℂ) / (soOddQDim r k x : ℂ) =
        ∑ m : soOddAlcove r k, (fusion a b m : ℂ) * (soOddSMatrix r k m x : ℂ) := by
    have hdx_ne : (soOddQDim r k x : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (soOddQDim_pos hr hk x).ne'
    -- Express `doubleBraidCentral (e x).repr (e u).repr` as scalar `(S_{u, x} / d_x) • 𝟙`
    have hscalar (u : soOddAlcove r k) :
        doubleBraidCentral (e x).repr (e u).repr =
          ((soOddSMatrix r k u x : ℂ) / (soOddQDim r k x : ℂ)) • 𝟙 (e x).repr := by
      let c : ℂ := TauCeti.endAlgEquivOfSimple ℂ (e x).repr
        (End.of (doubleBraidCentral (e x).repr (e u).repr))
      have hc_id : doubleBraidCentral (e x).repr (e u).repr = c • 𝟙 (e x).repr :=
        (TauCeti.endAlgEquivOfSimple_smul_id
          (End.of (doubleBraidCentral (e x).repr (e u).repr))).symm
      have htr : TauCeti.trace (doubleBraidCentral (e x).repr (e u).repr) =
          c • TauCeti.quantumDim (e x).repr := by
        rw [hc_id, TauCeti.trace_smul, TauCeti.trace_id]
      rw [trace_doubleBraidCentral] at htr
      have htrC := congrArg (fun f ↦ TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of f)) htr
      rw [hsMatrix x u, End.of_smul, map_smul, smul_eq_mul, hqdim x, soOddSMatrix_symm] at htrC
      have hc_eq : c = (soOddSMatrix r k u x : ℂ) / (soOddQDim r k x : ℂ) :=
        (eq_div_iff hdx_ne).mpr htrC.symm
      rw [hc_id, hc_eq]
    -- Step 1: evaluate `hopfLink` on `(e a).repr ⊗ (e b).repr` via `doubleBraidCentral_tensor`
    have hLHS :
        TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D)
          (End.of (hopfLink (e x).repr ((e a).repr ⊗ (e b).repr))) =
        (soOddSMatrix r k a x : ℂ) * (soOddSMatrix r k b x : ℂ) / (soOddQDim r k x : ℂ) := by
      rw [← trace_doubleBraidCentral, doubleBraidCentral_tensor, hscalar b, hscalar a,
        Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
        TauCeti.trace_smul, TauCeti.trace_id, End.of_smul, map_smul, smul_eq_mul, hqdim x]
      field_simp [hdx_ne]
    -- Step 2: evaluate the same Hopf link by decomposing `(e a).repr ⊗ (e b).repr` into simples
    obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ :=
      TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples ((e a).repr ⊗ (e b).repr)
    let _ := hι; let _ := hf; let _ := hbf
    have hRHS :
        TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D)
          (End.of (hopfLink (e x).repr ((e a).repr ⊗ (e b).repr))) =
        ∑ m : soOddAlcove r k, (fusion a b m : ℂ) * (soOddSMatrix r k m x : ℂ) := by
      rw [hopfLink_eq_of_iso (Iso.refl _) d, hopfLink_biproduct]
      have hsum :
          TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (∑ i : ι, hopfLink (e x).repr (f i))) =
          ∑ i : ι, TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (hopfLink (e x).repr (f i))) := by
        have hEndSum : End.of (∑ i : ι, hopfLink (e x).repr (f i)) =
            ∑ i : ι, End.of (hopfLink (e x).repr (f i)) :=
          map_sum (AddMonoidHom.mk' (fun g : 𝟙_ D ⟶ 𝟙_ D ↦ End.of g) fun _ _ ↦ rfl) _ _
        rw [hEndSum, map_sum]
      rw [hsum]
      have hterm (i : ι) :
          TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (hopfLink (e x).repr (f i))) =
          (soOddSMatrix r k (e.symm (TauCeti.SimpleClasses.classOf (f i))) x : ℂ) := by
        let m := e.symm (TauCeti.SimpleClasses.classOf (f i))
        have hm : f i ≅ (e m).repr := by
          simpa [m] using (TauCeti.SimpleClasses.classOfReprIso (f i)).symm
        rw [hopfLink_eq_of_iso (Iso.refl _) hm, hsMatrix x m, soOddSMatrix_symm]
      simp_rw [hterm]
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
        (t := (Finset.univ : Finset (soOddAlcove r k)))
        (g := fun i ↦ e.symm (TauCeti.SimpleClasses.classOf (f i))) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
        Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard :
          (Finset.univ.filter (fun i ↦ e.symm (TauCeti.SimpleClasses.classOf (f i)) = m)).card =
            fusion a b m := by
        classical
        simp only [fusion]
        rw [TauCeti.simpleMultiplicities_apply_eq_card f d (e m), Nat.card_eq_fintype_card,
          Fintype.card_subtype]
        congr 1; ext i; simp [Equiv.symm_apply_eq]
      exact_mod_cast hcard
    exact hLHS.symm.trans hRHS
  -- Verlinde formula from `hchar` + `hsMatrix_orthogC`
  have hverlinde (a b c : soOddAlcove r k) :
      (fusion a b c : ℂ) =
        ((∑ m : soOddAlcove r k, soOddQDim r k m ^ 2 : ℝ) : ℂ)⁻¹ *
          ∑ x : soOddAlcove r k,
            (soOddSMatrix r k a x : ℂ) * (soOddSMatrix r k b x : ℂ) *
              star (soOddSMatrix r k c x : ℂ) / (soOddQDim r k x : ℂ) := by
    have hD_pos : 0 < ∑ m : soOddAlcove r k, soOddQDim r k m ^ 2 :=
      Finset.sum_pos (fun m _ ↦ sq_pos_of_pos (soOddQDim_pos hr hk m))
        ⟨soOddUnit r k, Finset.mem_univ _⟩
    have hD_ne : ((∑ m : soOddAlcove r k, soOddQDim r k m ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hD_pos.ne'
    have hsum :
        ∑ x : soOddAlcove r k,
          (soOddSMatrix r k a x : ℂ) * (soOddSMatrix r k b x : ℂ) *
            star (soOddSMatrix r k c x : ℂ) / (soOddQDim r k x : ℂ) =
        (fusion a b c : ℂ) * ((∑ m : soOddAlcove r k, soOddQDim r k m ^ 2 : ℝ) : ℂ) := by
      calc
        ∑ x : soOddAlcove r k,
            (soOddSMatrix r k a x : ℂ) * (soOddSMatrix r k b x : ℂ) *
              star (soOddSMatrix r k c x : ℂ) / (soOddQDim r k x : ℂ)
            = ∑ x : soOddAlcove r k,
                ((soOddSMatrix r k a x : ℂ) * (soOddSMatrix r k b x : ℂ) /
                  (soOddQDim r k x : ℂ)) * star (soOddSMatrix r k c x : ℂ) := by
              refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = ∑ x : soOddAlcove r k,
              (∑ m : soOddAlcove r k, (fusion a b m : ℂ) * (soOddSMatrix r k m x : ℂ)) *
                star (soOddSMatrix r k c x : ℂ) := by
              refine Finset.sum_congr rfl fun x _ ↦ by rw [hchar a b x]
        _ = ∑ m : soOddAlcove r k, (fusion a b m : ℂ) *
              ∑ x : soOddAlcove r k,
                (soOddSMatrix r k m x : ℂ) * star (soOddSMatrix r k c x : ℂ) := by
              simp_rw [Finset.sum_mul, mul_assoc]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum ..).symm
        _ = ∑ m : soOddAlcove r k, (fusion a b m : ℂ) *
              if m = c then ((∑ y : soOddAlcove r k, soOddQDim r k y ^ 2 : ℝ) : ℂ) else 0 := by
              refine Finset.sum_congr rfl fun m _ ↦ by rw [hsMatrix_orthogC m c]
        _ = (fusion a b c : ℂ) * ((∑ m : soOddAlcove r k, soOddQDim r k m ^ 2 : ℝ) : ℂ) := by
              rw [Finset.sum_eq_single c]
              · simp
              · intro m _ hmc; simp [hmc]
              · intro h; exact (h (Finset.mem_univ c)).elim
    rw [hsum, ← mul_assoc, mul_comm _ (fusion a b c : ℂ), mul_assoc, inv_mul_cancel₀ hD_ne, mul_one]
  -- Self-duality of fusion rules from Verlinde at `c = soOddUnit r k`!
  have hfusion_dual (i j : soOddAlcove r k) :
      fusion i j (soOddUnit r k) = if j = i then 1 else 0 := by
    have hv := hverlinde i j (soOddUnit r k)
    have hD_pos : 0 < ∑ m : soOddAlcove r k, soOddQDim r k m ^ 2 :=
      Finset.sum_pos (fun m _ ↦ sq_pos_of_pos (soOddQDim_pos hr hk m))
        ⟨soOddUnit r k, Finset.mem_univ _⟩
    have hD_ne : ((∑ m : soOddAlcove r k, soOddQDim r k m ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hD_pos.ne'
    have hsum :
        (∑ x : soOddAlcove r k,
          (soOddSMatrix r k i x : ℂ) * (soOddSMatrix r k j x : ℂ) *
            star (soOddSMatrix r k (soOddUnit r k) x : ℂ) / (soOddQDim r k x : ℂ)) =
        if j = i then ((∑ m : soOddAlcove r k, soOddQDim r k m ^ 2 : ℝ) : ℂ) else 0 := by
      have hterm (x : soOddAlcove r k) :
          (soOddSMatrix r k i x : ℂ) * (soOddSMatrix r k j x : ℂ) *
            star (soOddSMatrix r k (soOddUnit r k) x : ℂ) / (soOddQDim r k x : ℂ) =
          (soOddSMatrix r k j x : ℂ) * star (soOddSMatrix r k i x : ℂ) := by
        have hdx_ne : (soOddQDim r k x : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (soOddQDim_pos hr hk x).ne'
        simp only [soOddSMatrix_unit_left, Complex.star_def, Complex.conj_ofReal]
        field_simp [hdx_ne]
      simp_rw [hterm]
      exact hsMatrix_orthogC j i
    rw [hsum] at hv
    have hC : (fusion i j (soOddUnit r k) : ℂ) = ((if j = i then (1 : ℕ) else 0 : ℕ) : ℂ) := by
      rw [hv]
      split_ifs
      · simpa only [Nat.cast_one] using inv_mul_cancel₀ hD_ne
      · simp
    exact_mod_cast hC
  -- Balancing relation from `twist_tensor` + `trace_biproduct`
  have hbalancing (i j : soOddAlcove r k) :
      (soOddSMatrix r k i j : ℂ) =
        (soOddTwist r k i)⁻¹ * (soOddTwist r k j)⁻¹ *
          ∑ m : soOddAlcove r k, (fusion i j m : ℂ) * soOddTwist r k m * (soOddQDim r k m : ℂ) := by
    have hti_ne : soOddTwist r k i ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_soOddTwist]; norm_num)
    have htj_ne : soOddTwist r k j ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_soOddTwist]; norm_num)
    have hbraid : (β_ (e i).repr (e j).repr).hom ≫ (β_ (e j).repr (e i).repr).hom =
        ((soOddTwist r k i)⁻¹ * (soOddTwist r k j)⁻¹) •
          TauCeti.BalancedCategory.twist.hom.app ((e i).repr ⊗ (e j).repr) := by
      have htwt := TauCeti.BalancedCategory.twist_tensor (e i).repr (e j).repr
      simp only [Functor.id_obj, htwist i, htwist j, tensorHom_def,
        MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
        Linear.smul_comp, id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp,
        smul_smul] at htwt
      have hmul := congrArg (((soOddTwist r k i)⁻¹ * (soOddTwist r k j)⁻¹) • ·) htwt
      rw [smul_smul] at hmul
      have hcancel :
          ((soOddTwist r k i)⁻¹ * (soOddTwist r k j)⁻¹) *
            (soOddTwist r k j * soOddTwist r k i) = 1 := by
        field_simp [hti_ne, htj_ne]
      rw [hcancel, one_smul] at hmul
      exact hmul.symm
    obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ :=
      TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples ((e i).repr ⊗ (e j).repr)
    let _ := hι; let _ := hf; let _ := hbf
    have htr_d :
        TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app ((e i).repr ⊗ (e j).repr)) =
        ∑ a : ι, TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app (f a)) := by
      have hcd :
          TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app ((e i).repr ⊗ (e j).repr)) =
          TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app (⨁ f)) := by
        rw [← twist_hom_conj d]; exact TauCeti.trace_conj d.symm _
      rw [hcd, TauCeti.trace_biproduct]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hna := TauCeti.BalancedCategory.twist.hom.naturality (biproduct.ι f a)
      dsimp only [Functor.id_map, Functor.id_obj] at hna
      rw [← Category.assoc, hna, Category.assoc, biproduct.ι_π_self, Category.comp_id]
    have htr_f (a : ι) :
        TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D)
          (End.of (TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app (f a)))) =
        soOddTwist r k (e.symm (TauCeti.SimpleClasses.classOf (f a))) *
          (soOddQDim r k (e.symm (TauCeti.SimpleClasses.classOf (f a))) : ℂ) := by
      let m := e.symm (TauCeti.SimpleClasses.classOf (f a))
      have hm : (e m).repr ≅ f a := by
        simpa [m] using TauCeti.SimpleClasses.classOfReprIso (f a)
      have htr : TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app (f a)) =
          soOddTwist r k m • TauCeti.quantumDim (e m).repr := by
        rw [← TauCeti.trace_conj hm.symm, Iso.symm_inv, Iso.symm_hom, twist_hom_conj hm,
          htwist m, TauCeti.trace_smul, TauCeti.trace_id]
      rw [htr, End.of_smul, map_smul, smul_eq_mul, hqdim m]
    have hEndSum :
        End.of (∑ a : ι, TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app (f a))) =
        ∑ a : ι, End.of (TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app (f a))) :=
      map_sum (AddMonoidHom.mk' (fun g : 𝟙_ D ⟶ 𝟙_ D ↦ End.of g) fun _ _ ↦ rfl) _ _
    rw [← hsMatrix i j, hopfLink_def, hbraid, TauCeti.trace_smul, End.of_smul, map_smul,
      smul_eq_mul, htr_d, hEndSum, map_sum]
    congr 1
    simp_rw [htr_f]
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
      (t := (Finset.univ : Finset (soOddAlcove r k)))
      (g := fun a ↦ e.symm (TauCeti.SimpleClasses.classOf (f a))) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_congr rfl (fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]),
      Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    congr 2
    have hcard :
        (Finset.univ.filter (fun a ↦ e.symm (TauCeti.SimpleClasses.classOf (f a)) = m)).card =
          fusion i j m := by
      classical
      simp only [fusion]
      rw [TauCeti.simpleMultiplicities_apply_eq_card f d (e m), Nat.card_eq_fintype_card,
        Fintype.card_subtype]
      congr 1; ext a; simp [Equiv.symm_apply_eq]
    exact_mod_cast hcard
  let M : ModularFusionRing (soOddAlcove r k) :=
    { unit := soOddUnit r k
      dual := id
      fusion := fusion
      qdim := soOddQDim r k
      twist := soOddTwist r k
      sMatrix := fun i j ↦ (soOddSMatrix r k i j : ℂ)
      dual_unit := rfl
      dual_dual := fun _ ↦ rfl
      fusion_comm := hfusion_comm
      fusion_unit_left := hfusion_unit_left
      fusion_dual := hfusion_dual
      qdim_pos := soOddQDim_pos hr hk
      qdim_unit := soOddQDim_unit hr hk
      qdim_dual := fun _ ↦ rfl
      twist_unit := soOddTwist_unit r k
      twist_dual := fun _ ↦ rfl
      norm_twist := norm_soOddTwist r k
      sMatrix_symm := fun i j ↦ congrArg Complex.ofReal (soOddSMatrix_symm r k i j)
      sMatrix_unit_left := fun i ↦ congrArg Complex.ofReal (soOddSMatrix_unit_left r k i)
      sMatrix_orthog := hsMatrix_orthogC
      balancing := hbalancing
      verlinde := hverlinde }
  refine ⟨M, ⟨rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩,
    D, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    e, hunit, fun _ _ _ ↦ rfl, hqdim, htwist, hsMatrix⟩

end CategoricalBridge

end CategoryTheory
