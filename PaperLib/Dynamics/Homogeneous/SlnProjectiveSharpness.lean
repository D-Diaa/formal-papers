module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Projective Kernel Sharpness of $\mathrm{SL}_n(\mathbb{Z})$ on $\mathbb{RP}^{n-1}$

This module characterizes projectively trivial elements of $\mathrm{SL}_n(\mathbb{Z})$ acting
on $\mathbb{R}^n \setminus \{0\}$ (`IsProjectivelyTrivial`), bounds the projective kernel
$\{\pm I_n\} \cap \mathrm{SL}_n(\mathbb{Z})$ by cardinality $2$
(`card_slnProjectiveKernel_le_two`), and proves that the quotient
$\mathrm{SL}_n(\mathbb{Z}) / \ker_{\mathbb{RP}^{n-1}}$ is infinite for every $n \ge 2$ via
upper-right elementary transvections (`infinite_quotient_slnProjectiveKernel`), strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Dynamics.BenoistQuint.IsProjectivelyTrivial`
- `PaperLib.Dynamics.BenoistQuint.slnProjectiveKernel`
- `PaperLib.Dynamics.BenoistQuint.transvectionMat`
- `PaperLib.Dynamics.BenoistQuint.elementaryTransvectionSL`

## Main results

- `PaperLib.Dynamics.BenoistQuint.isProjectivelyTrivial_iff_forall`
- `PaperLib.Dynamics.BenoistQuint.isProjectivelyTrivial_iff`
- `PaperLib.Dynamics.BenoistQuint.card_slnProjectiveKernel_le_two`
- `PaperLib.Dynamics.BenoistQuint.transvectionMat_apply`
- `PaperLib.Dynamics.BenoistQuint.transvectionMat_mul`
- `PaperLib.Dynamics.BenoistQuint.coe_elementaryTransvectionSL`
- `PaperLib.Dynamics.BenoistQuint.elementaryTransvectionSL_mem_slnProjectiveKernel_iff`
- `PaperLib.Dynamics.BenoistQuint.infinite_quotient_slnProjectiveKernel`

## References

* A. Brown, D. Fisher, and S. Hurtado,
  *Zimmer's conjecture for actions of $\mathrm{SL}(m, \mathbb{Z})$*,
  Invent. Math. 221 (2020), no. 3, 1001–1060.
-/

public section

namespace PaperLib.Dynamics.BenoistQuint

open Function Matrix

/-- Projective triviality predicate for $\gamma \in \mathrm{SL}_n(\mathbb{Z})$ acting on
$\mathbb{R}^n \setminus \{0\}$. -/
def IsProjectivelyTrivial {n : ℕ} (γ : SpecialLinearGroup (Fin n) ℤ) : Prop :=
  ∀ v : Fin n → ℝ, v ≠ 0 →
    ∃ c : ℝ, c ≠ 0 ∧ (γ.1.map (Int.cast : ℤ → ℝ)).mulVec v = c • v

/-- Unpacking characterization of `IsProjectivelyTrivial`. -/
theorem isProjectivelyTrivial_iff_forall {n : ℕ} {γ : SpecialLinearGroup (Fin n) ℤ} :
    IsProjectivelyTrivial γ ↔
      ∀ v : Fin n → ℝ, v ≠ 0 →
        ∃ c : ℝ, c ≠ 0 ∧ (γ.1.map (Int.cast : ℤ → ℝ)).mulVec v = c • v :=
  Iff.rfl

/-- Exact characterization of the projective kernel of $\mathrm{SL}_n(\mathbb{Z})$ on
$\mathbb{RP}^{n-1}$ for $n \ge 2$. -/
theorem isProjectivelyTrivial_iff {n : ℕ} (hn : 2 ≤ n) (γ : SpecialLinearGroup (Fin n) ℤ) :
    IsProjectivelyTrivial γ ↔ (γ.1 = 1 ∨ γ.1 = -1) := by
  constructor
  · intro hproj
    let i₀ : Fin n := ⟨0, by omega⟩
    have he_ne (j : Fin n) : (Pi.single j (1 : ℝ) : Fin n → ℝ) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 j; simp at this
    have hdiag : ∀ (i j : Fin n), i ≠ j → γ.1 i j = 0 := fun i j hij ↦ by
      obtain ⟨c, _, hc⟩ := hproj (Pi.single j 1) (he_ne j)
      have hi := congrFun hc i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.single_eq_of_ne hij,
        smul_zero] at hi
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)] at hi
      simpa using hi
    have heq_diag : ∀ j : Fin n, γ.1 j j = γ.1 i₀ i₀ := fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; rfl
      · let v : Fin n → ℝ := Pi.single i₀ 1 + Pi.single j 1
        have hv : v ≠ 0 := fun h0 ↦ by
          have h00 := congrFun h0 i₀
          simp [v, Pi.single_eq_of_ne (Ne.symm hj)] at h00
        obtain ⟨c, _, hc⟩ := hproj v hv
        have hc0 := congrFun hc i₀
        have hcj := congrFun hc j
        have hmul_k (k : Fin n) :
            ((γ.1.map (Int.cast : ℤ → ℝ)).mulVec v) k = (γ.1 k k : ℝ) * v k := by
          simp only [Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hdiag k m (Ne.symm hmk)])
            (fun hk ↦ absurd (Finset.mem_univ k) hk)]
          simp
        rw [hmul_k i₀] at hc0
        rw [hmul_k j] at hcj
        have hv0 : v i₀ = 1 := by simp [v, Pi.single_eq_of_ne (Ne.symm hj)]
        have hvj : v j = 1 := by simp [v, Pi.single_eq_of_ne hj]
        simp only [Pi.smul_apply, smul_eq_mul, hv0, hvj, mul_one] at hc0 hcj
        exact_mod_cast hcj.trans hc0.symm
    set d : ℤ := γ.1 i₀ i₀
    have hmat : γ.1 = d • (1 : Matrix (Fin n) (Fin n) ℤ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [d, heq_diag i]
      · simp [hdiag i j hij, Matrix.one_apply_ne hij]
    have hdet : d ^ n = 1 := by
      have h1 : γ.1.det = 1 := γ.2
      rwa [hmat, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at h1
    have habs : d.natAbs = 1 := by
      have hpow : d.natAbs ^ n = 1 := by rw [← Int.natAbs_pow, hdet]; rfl
      exact (Nat.pow_eq_one.mp hpow).resolve_right (by omega)
    rcases Int.natAbs_eq_iff.mp habs with hd1 | hd_neg1
    · left; rw [hmat, show (d : ℤ) = 1 from hd1, one_smul]
    · right; rw [hmat, show (d : ℤ) = -1 from hd_neg1, neg_one_smul]
  · rintro (h1 | hneg1) v _
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [h1, one_smul]; ext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    · refine ⟨-1, by norm_num, ?_⟩
      rw [hneg1, neg_one_smul]; ext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- Normal subgroup of projectively trivial matrices
$\{\pm I_n\} \cap \mathrm{SL}_n(\mathbb{Z})$. -/
def slnProjectiveKernel (n : ℕ) : Subgroup (SpecialLinearGroup (Fin n) ℤ) where
  carrier := {γ | γ.1 = 1 ∨ γ.1 = -1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (ha | ha) (hb | hb)
    · left; change a.1 * b.1 = 1; rw [ha, hb, mul_one]
    · right; change a.1 * b.1 = -1; rw [ha, hb, one_mul]
    · right; change a.1 * b.1 = -1; rw [ha, hb, mul_one]
    · left; change a.1 * b.1 = 1; rw [ha, hb, neg_mul_neg, mul_one]
  inv_mem' := by
    rintro a (ha | ha)
    · left; have h : a = 1 := Subtype.ext ha; rw [h, inv_one]; rfl
    · right
      have hmul : a.1 * (-1 : Matrix (Fin n) (Fin n) ℤ) = 1 := by rw [ha, neg_mul_neg, mul_one]
      have hinv : (a⁻¹ : SpecialLinearGroup (Fin n) ℤ).1 * a.1 = 1 := by
        change ((a⁻¹ * a : SpecialLinearGroup (Fin n) ℤ)).1 = 1; simp
      calc (a⁻¹ : SpecialLinearGroup (Fin n) ℤ).1
          = (a⁻¹ : SpecialLinearGroup (Fin n) ℤ).1 * (a.1 * (-1)) := by rw [hmul, mul_one]
        _ = ((a⁻¹ : SpecialLinearGroup (Fin n) ℤ).1 * a.1) * (-1) := by rw [Matrix.mul_assoc]
        _ = -1 := by rw [hinv, one_mul]

/-- Membership characterization for `slnProjectiveKernel`. -/
@[simp]
theorem mem_slnProjectiveKernel_iff {n : ℕ} {γ : SpecialLinearGroup (Fin n) ℤ} :
    γ ∈ slnProjectiveKernel n ↔ γ.1 = 1 ∨ γ.1 = -1 := by rfl

/-- Projective triviality on $\mathbb{RP}^{n-1}$ ($n \ge 2$) coincides with membership in
`slnProjectiveKernel`. -/
theorem isProjectivelyTrivial_iff_mem_slnProjectiveKernel {n : ℕ} (hn : 2 ≤ n)
    (γ : SpecialLinearGroup (Fin n) ℤ) :
    IsProjectivelyTrivial γ ↔ γ ∈ slnProjectiveKernel n := by
  rw [isProjectivelyTrivial_iff hn, mem_slnProjectiveKernel_iff]

/-- Normality of `slnProjectiveKernel n` inside $\mathrm{SL}_n(\mathbb{Z})$. -/
instance normal_slnProjectiveKernel (n : ℕ) : (slnProjectiveKernel n).Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  rcases hx with hx1 | hx_neg1
  · left
    have hx' : x = 1 := Subtype.ext hx1
    rw [hx', mul_one, mul_inv_cancel]; rfl
  · right
    change g.1 * x.1 * (g⁻¹ : SpecialLinearGroup (Fin n) ℤ).1 = -1
    have hginv : g.1 * (g⁻¹ : SpecialLinearGroup (Fin n) ℤ).1 = 1 := by
      change ((g * g⁻¹ : SpecialLinearGroup (Fin n) ℤ)).1 = 1; simp
    rw [hx_neg1, mul_neg, mul_one, neg_mul, hginv]

/-- The projective kernel of $\mathrm{SL}_n(\mathbb{Z})$ on $\mathbb{RP}^{n-1}$ has cardinality at
most $2$. -/
theorem card_slnProjectiveKernel_le_two (n : ℕ) :
    Nat.card (slnProjectiveKernel n) ≤ 2 := by
  classical
  by_cases hn : n = 0
  · subst hn
    have _ : Unique (slnProjectiveKernel 0) :=
      ⟨⟨1⟩, fun a ↦ Subtype.ext (Subtype.ext (by ext i; exact Fin.elim0 i))⟩
    calc Nat.card (slnProjectiveKernel 0) = 1 := Nat.card_unique
      _ ≤ 2 := by decide
  · let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let f : slnProjectiveKernel n → Bool := fun γ ↦ decide (γ.1.1 = 1)
    have hinj : Function.Injective f := by
      intro γ₁ γ₂ hEq
      apply Subtype.ext; apply Subtype.ext
      rcases γ₁.2 with h1 | h1 <;> rcases γ₂.2 with h2 | h2
      · rw [h1, h2]
      · exfalso
        simp only [f, h1, decide_true] at hEq
        have h2' : γ₂.1.1 = 1 := of_decide_eq_true hEq.symm
        have := congrFun (congrFun (h2'.symm.trans h2) i₀) i₀; simp at this
      · exfalso
        simp only [f, h2, decide_true] at hEq
        have h1' : γ₁.1.1 = 1 := of_decide_eq_true hEq
        have := congrFun (congrFun (h1'.symm.trans h1) i₀) i₀; simp at this
      · rw [h1, h2]
    have _ : Finite (slnProjectiveKernel n) := Finite.of_injective f hinj
    calc Nat.card (slnProjectiveKernel n)
        ≤ Nat.card Bool := Nat.card_le_card_of_injective f hinj
      _ = 2 := by simp

/-- Underlying integer matrix $I_n + k E_{0, 1}$ of an elementary transvection. -/
def transvectionMat (n : ℕ) (k : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i.1 = 0 ∧ j.1 = 1 then k else 0

/-- Entrywise characterization of `transvectionMat`. -/
theorem transvectionMat_apply (n : ℕ) (k : ℤ) (i j : Fin n) :
    transvectionMat n k i j = if i = j then 1 else if i.1 = 0 ∧ j.1 = 1 then k else 0 := by rfl

/-- The parameter-zero transvection matrix is the identity matrix. -/
@[simp]
theorem transvectionMat_zero (n : ℕ) : transvectionMat n 0 = 1 := by
  ext a b
  by_cases hab : a = b
  · subst hab; simp [transvectionMat_apply]
  · simp [transvectionMat_apply, hab]

/-- Multiplication law for upper-right transvection matrices when $n \ge 2$. -/
theorem transvectionMat_mul {n : ℕ} (hn : 2 ≤ n) (k₁ k₂ : ℤ) :
    transvectionMat n k₁ * transvectionMat n k₂ = transvectionMat n (k₁ + k₂) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  ext a b
  rw [Matrix.mul_apply]
  by_cases ha0 : a = i₀
  · subst ha0
    by_cases hb1 : b = i₁
    · subst hb1
      rw [Finset.sum_eq_add i₀ i₁ h01
        (fun c _ hc ↦ by
          rcases hc with ⟨hc0, hc1⟩
          have hc1_val : c.1 ≠ 1 := fun h ↦ hc1 (Fin.ext h)
          simp [transvectionMat_apply, i₀, i₁, Ne.symm hc0, hc1_val, hc1])
        (fun h ↦ absurd (Finset.mem_univ _) h)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [transvectionMat_apply, i₀, i₁, h01]
      ring
    · rw [Finset.sum_eq_single i₀
        (fun c _ hc0 ↦ by
          by_cases hc1 : c = i₁
          · subst hc1
            have h1b : i₁ ≠ b := Ne.symm hb1
            simp [transvectionMat_apply, i₁, h1b]
          · have hc1_val : c.1 ≠ 1 := fun h ↦ hc1 (Fin.ext h)
            simp [transvectionMat_apply, i₀, Ne.symm hc0, hc1_val])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hb1_val : b.1 ≠ 1 := fun h ↦ hb1 (Fin.ext h)
      simp [transvectionMat_apply, i₀, hb1_val]
  · have ha0_val : a.1 ≠ 0 := fun h ↦ ha0 (Fin.ext h)
    rw [Finset.sum_eq_single a
      (fun c _ hca ↦ by simp [transvectionMat_apply, Ne.symm hca, ha0_val])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [transvectionMat_apply, ha0_val]

/-- Elementary upper-right transvection $I_n + k E_{0, 1} \in \mathrm{SL}_n(\mathbb{Z})$ for
$n \ge 2$. -/
def elementaryTransvectionSL (n : ℕ) (_hn : 2 ≤ n) (k : ℤ) : SpecialLinearGroup (Fin n) ℤ :=
  ⟨transvectionMat n k, by
    have htri : Matrix.BlockTriangular (transvectionMat n k) id := by
      intro i j hij
      change j < i at hij
      have hij_ne : j ≠ i := ne_of_lt hij
      have hi0 : i.1 ≠ 0 := by
        have : j.1 < i.1 := hij
        omega
      simp [transvectionMat_apply, hij_ne.symm, hi0]
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_eq_one fun i _ ↦ by simp [transvectionMat_apply]⟩

/-- Underlying matrix of `elementaryTransvectionSL`. -/
@[simp]
theorem coe_elementaryTransvectionSL (n : ℕ) (hn : 2 ≤ n) (k : ℤ) :
    (elementaryTransvectionSL n hn k : Matrix (Fin n) (Fin n) ℤ) = transvectionMat n k := by rfl

/-- Entrywise characterization of `elementaryTransvectionSL`. -/
theorem elementaryTransvectionSL_apply (n : ℕ) (hn : 2 ≤ n) (k : ℤ) (i j : Fin n) :
    (elementaryTransvectionSL n hn k : Matrix (Fin n) (Fin n) ℤ) i j =
      if i = j then 1 else if i.1 = 0 ∧ j.1 = 1 then k else 0 := by
  rw [coe_elementaryTransvectionSL, transvectionMat_apply]

/-- The parameter-zero elementary transvection is the identity element of
$\mathrm{SL}_n(\mathbb{Z})$. -/
@[simp]
theorem elementaryTransvectionSL_zero (n : ℕ) (hn : 2 ≤ n) :
    elementaryTransvectionSL n hn 0 = 1 := by
  apply Subtype.ext
  simp

/-- Multiplication law for elementary transvections in $\mathrm{SL}_n(\mathbb{Z})$. -/
theorem elementaryTransvectionSL_mul {n : ℕ} (hn : 2 ≤ n) (k₁ k₂ : ℤ) :
    elementaryTransvectionSL n hn k₁ * elementaryTransvectionSL n hn k₂ =
      elementaryTransvectionSL n hn (k₁ + k₂) := by
  apply Subtype.ext
  simp [SpecialLinearGroup.coe_mul, transvectionMat_mul hn]

/-- Inverse of an elementary transvection in $\mathrm{SL}_n(\mathbb{Z})$. -/
theorem elementaryTransvectionSL_inv {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    (elementaryTransvectionSL n hn k)⁻¹ = elementaryTransvectionSL n hn (-k) := by
  apply inv_eq_of_mul_eq_one_left
  rw [elementaryTransvectionSL_mul hn, neg_add_cancel, elementaryTransvectionSL_zero]

/-- An elementary transvection lies in `slnProjectiveKernel n` if and only if $k = 0$. -/
theorem elementaryTransvectionSL_mem_slnProjectiveKernel_iff {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    elementaryTransvectionSL n hn k ∈ slnProjectiveKernel n ↔ k = 0 := by
  constructor
  · intro hk
    rw [mem_slnProjectiveKernel_iff] at hk
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := fun h ↦ by have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
    rcases hk with h1 | hneg1
    · have hval := congrFun (congrFun h1 i₀) i₁
      simpa [transvectionMat_apply, i₀, i₁, h01] using hval
    · have hval := congrFun (congrFun hneg1 i₀) i₀
      simp [transvectionMat_apply] at hval
  · rintro rfl
    rw [elementaryTransvectionSL_zero]
    exact (slnProjectiveKernel n).one_mem

/-- For every $n \ge 2$, the projective quotient
$\mathrm{SL}_n(\mathbb{Z}) / \ker_{\mathbb{RP}^{n-1}}$ is infinite, demonstrating sharpness of the
Zimmer general dimension cutoff $n - 1$. -/
theorem infinite_quotient_slnProjectiveKernel {n : ℕ} (hn : 2 ≤ n) :
    Infinite (SpecialLinearGroup (Fin n) ℤ ⧸ slnProjectiveKernel n) := by
  refine Infinite.of_injective
    (fun k : ℤ ↦ QuotientGroup.mk (elementaryTransvectionSL n hn k)) ?_
  intro k₁ k₂ hEq
  rw [QuotientGroup.eq, elementaryTransvectionSL_inv hn, elementaryTransvectionSL_mul hn,
    elementaryTransvectionSL_mem_slnProjectiveKernel_iff hn] at hEq
  omega

end PaperLib.Dynamics.BenoistQuint
