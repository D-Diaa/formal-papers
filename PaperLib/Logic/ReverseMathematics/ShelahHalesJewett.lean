module

public import PaperLib.Logic.ReverseMathematics.WeakArithmetic

import Mathlib.Tactic.Ring

/-!
# Shelah's Hales--Jewett and Finite van der Waerden Theorems in $\mathsf{RCA}_0$

This module formalizes Shelah's single-induction proof of the Hales--Jewett theorem inside any
second-order arithmetic model $(M, \mathcal{S})$ satisfying $\mathsf{I}\Sigma^0_0 +
\mathsf{I}\Sigma^0_1$ (and in particular every model of $\mathsf{RCA}_0$), and derives the
internal finite van der Waerden theorem for all internal parameters $r, \ell \in M$ ($r > 0$):
- base-$2^{k+1}$ word coding, combinatorial-line substitution (`IsLineSubst`), and the
  $\Sigma^0_0$-definable Hales--Jewett dimension predicate `IsHJDim`;
- Shelah's backwards block-length construction via $\Sigma^0_1$-induction and sequential
  $\Sigma^0_0$-pigeonhole color-profile collapsing to prove `ModelsISigma.exists_isHJDim`;
- coordinate-sum projection from combinatorial lines to internal monochromatic arithmetic
  progressions (`HasInternalMonoAP`), establishing `ModelsISigma.exists_internal_vdw_seqAt` and
  `ModelsRCA0.exists_internal_vdw`, together with positive and negative witnesses on $\mathbb{N}$.

## Main declarations

- `IsLineSubst`, `IsHJDim`, `ModelsISigma.exists_isHJDim`: internal combinatorial lines,
  Hales--Jewett dimensions, and Shelah's Hales--Jewett theorem in
  $\mathsf{I}\Sigma^0_0 + \mathsf{I}\Sigma^0_1$.
- `HasInternalMonoAP`, `ModelsISigma.exists_internal_vdw_seqAt`,
  `ModelsRCA0.exists_internal_vdw`: internal monochromatic arithmetic progressions and the finite
  van der Waerden theorem in $\mathsf{I}\Sigma^0_0 + \mathsf{I}\Sigma^0_1$ and $\mathsf{RCA}_0$.
- `exists_isLineSubst_nat`, `exists_not_isLineSubst_nat`, `exists_isHJDim_nat`,
  `exists_not_isHJDim_nat`, `exists_hasInternalMonoAP`, `exists_not_hasInternalMonoAP`:
  positive and negative witnesses on $\mathbb{N}$.
-/

open ExpArith
open L2Formula (bdExLt bdAllLt bdExLe bdAllLe holds_imp holds_le holds_lt holds_eq holds_and
  holds_or holds_not holds_ex holds_mem holds_bdExLt holds_bdAllLt holds_bdExLe holds_bdAllLe
  holds_substVars)
open L2Term (eval_exp2 eval_mul eval_add eval_one eval_zero eval_lift)

section ArithHelpers

private def fv {n : ℕ} (i : ℕ) (h : i < n := by omega) : L2Term n := .var ⟨i, h⟩

private theorem eval_fv {M : Type*} [ExpArith M] {n : ℕ} (i : ℕ) (h : i < n) (v : Fin n → M) :
    (fv i h).eval v = v ⟨i, h⟩ := rfl

private theorem snoc_mk_lt {α : Type*} {m : ℕ} (v : Fin m → α) (x : α) {i : ℕ} {h : i < m + 1}
    (hi : i < m) : Fin.snoc (α := fun _ ↦ α) v x ⟨i, h⟩ = v ⟨i, hi⟩ := by
  have heq : (⟨i, h⟩ : Fin (m + 1)) = Fin.castSucc ⟨i, hi⟩ := rfl
  rw [heq, Fin.snoc_castSucc]

private theorem snoc_mk_last {α : Type*} {m : ℕ} (v : Fin m → α) (x : α) {h : m < m + 1} :
    Fin.snoc (α := fun _ ↦ α) v x ⟨m, h⟩ = x := by
  have heq : (⟨m, h⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [heq, Fin.snoc_last]

private def vec11 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) : Fin 11 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3 | ⟨4, _⟩ => a4
  | ⟨5, _⟩ => a5 | ⟨6, _⟩ => a6 | ⟨7, _⟩ => a7 | ⟨8, _⟩ => a8 | ⟨9, _⟩ => a9 | ⟨10, _⟩ => a10

private def vec12 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) : Fin 12 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3 | ⟨4, _⟩ => a4 | ⟨5, _⟩ => a5
  | ⟨6, _⟩ => a6 | ⟨7, _⟩ => a7 | ⟨8, _⟩ => a8 | ⟨9, _⟩ => a9 | ⟨10, _⟩ => a10 | ⟨11, _⟩ => a11

private theorem modM_eq_self_of_lt {M : Type*} [ExpArith M] {a b : M} (h : a < b) :
    modM a b = a := (divM_eq_and_modM_eq (q := 0) (r := a) (by simp) h).2

private def modEqFormula {m k : ℕ} (ta tb tr : L2Term m) : L2Formula m k :=
  bdExLe ta (.and (.lt tr.lift tb.lift) (.eq ta.lift (.add (.mul tb.lift (fv m)) tr.lift)))

private theorem isSigma0_modEqFormula {m k : ℕ} (ta tb tr : L2Term m) :
    (modEqFormula (k := k) ta tb tr).IsSigma0 := .bdExLe _ (.and (.lt _ _) (.eq _ _))

private theorem holds_modEqFormula_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ} (ta tb tr : L2Term m) (v : Fin m → M)
    (S : Fin k → Set M) (hb : 0 < tb.eval v) :
    (modEqFormula ta tb tr).Holds v S ↔ modM (ta.eval v) (tb.eval v) = tr.eval v := by
  simp only [modEqFormula, holds_bdExLe, holds_and, holds_lt, holds_eq, eval_fv, eval_add,
    eval_mul, eval_lift]
  simp (discharger := omega) only [snoc_mk_last]
  refine ⟨fun ⟨_, _, hlt, heq⟩ ↦ (divM_eq_and_modM_eq heq hlt).2, fun h ↦
    ⟨divM (ta.eval v) (tb.eval v), divM_le hI0 hb, h ▸ modM_lt hI0 hb,
      by rw [← h, mul_divM_add_modM hI0 hb]⟩⟩

private def colorEqFormula {m k : ℕ} (tr tC tw tc : L2Term m) : L2Formula m k :=
  .and (.lt .zero tr) (bdExLt (.exp2 tr)
    (.and (seqAtEqFormula tr.lift tC.lift tw.lift (fv m)) (modEqFormula (fv m) tr.lift tc.lift)))

private theorem isSigma0_colorEqFormula {m k : ℕ} (tr tC tw tc : L2Term m) :
    (colorEqFormula (k := k) tr tC tw tc).IsSigma0 :=
  .and (.lt _ _) (.bdExLt _ (.and (isSigma0_seqAtEqFormula _ _ _ _) (isSigma0_modEqFormula _ _ _)))

private theorem holds_colorEqFormula_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ} (tr tC tw tc : L2Term m) (v : Fin m → M)
    (S : Fin k → Set M) :
    (colorEqFormula tr tC tw tc).Holds v S ↔
      0 < tr.eval v ∧ modM (seqAt (tr.eval v) (tC.eval v) (tw.eval v)) (tr.eval v) = tc.eval v := by
  simp only [colorEqFormula, holds_and, holds_lt, holds_bdExLt, holds_seqAtEqFormula_iff hI0,
    eval_fv, eval_zero, eval_exp2, eval_lift]
  simp (discharger := omega) only [snoc_mk_last]
  refine and_congr_right fun hr ↦ ⟨fun ⟨u, _, hu, hm⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [holds_modEqFormula_iff hI0 _ _ _ _ _ (by simpa using hr)] at hm
    simp only [eval_fv, eval_lift, snoc_mk_last] at hm; rwa [hu]
  · refine ⟨seqAt (tr.eval v) (tC.eval v) (tw.eval v), seqAt_lt hI0 _ _ _, rfl, ?_⟩
    rw [holds_modEqFormula_iff hI0 _ _ _ _ _ (by simpa using hr)]
    simp only [eval_fv, eval_lift, snoc_mk_last]; exact h

private theorem modM_exp2_mul_succ {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (K w t : M) :
    modM w (exp2 (K * (t + 1))) = modM w (exp2 (K * t)) + exp2 (K * t) * seqAt K w t := by
  set q := divM w (exp2 (K * t)); set r := modM w (exp2 (K * t))
  set q' := divM q (exp2 K); set d := modM q (exp2 K)
  have hw := mul_divM_add_modM hI0 (a := w) (exp2_pos (K * t))
  have hr := modM_lt hI0 (a := w) (exp2_pos (K * t))
  have hq := mul_divM_add_modM hI0 (a := q) (exp2_pos K)
  have hd := modM_lt hI0 (a := q) (exp2_pos K)
  rw [seqAt_def]
  refine (divM_eq_and_modM_eq (q := q') ?_ (seqAt_append hI0 hr hd).1).2
  have hexp : exp2 (K * (t + 1)) = exp2 (K * t) * exp2 K := by rw [mul_add, mul_one, exp2_add]
  calc w = exp2 (K * t) * q + r := hw.symm
    _ = exp2 (K * t) * (exp2 K * q' + d) + r := by rw [hq]
    _ = exp2 (K * (t + 1)) * q' + (r + exp2 (K * t) * d) := by rw [hexp]; ring

private theorem eq_of_seqAt_eq {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {K n w₁ w₂ : M}
    (h₁ : w₁ < exp2 (K * n)) (h₂ : w₂ < exp2 (K * n))
    (hseq : ∀ i < n, seqAt K w₁ i = seqAt K w₂ i) : w₁ = w₂ := by
  let φ : L2Formula 5 0 :=
    .imp (.le (fv 4) (fv 1)) (bdExLt (.exp2 (.mul (fv 0) (fv 4)))
      (.and (bdExLe (fv 2) (.eq (fv 2) (.add (.mul (.exp2 (.mul (fv 0) (fv 4))) (fv 6)) (fv 5))))
        (bdExLe (fv 3) (.eq (fv 3) (.add (.mul (.exp2 (.mul (fv 0) (fv 4))) (fv 6)) (fv 5))))))
  have hφ : φ.IsSigma 0 := L2Formula.IsSigma0.imp (.le _ _)
    (.bdExLt _ (.and (.bdExLe _ (.eq _ _)) (.bdExLe _ (.eq _ _))))
  let v0 : Fin 4 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 K) n) w₁) w₂
  have hev : ∀ t : M, φ.Holds (Fin.snoc v0 t) Fin.elim0 ↔
      (t ≤ n → modM w₁ (exp2 (K * t)) = modM w₂ (exp2 (K * t))) := fun t ↦ by
    simp only [φ, holds_imp, holds_le, holds_bdExLt, holds_bdExLe, holds_and, holds_eq, eval_fv,
      eval_exp2, eval_mul, eval_add, v0]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    refine imp_congr_right fun _ ↦ ⟨fun ⟨r, hr, ⟨_, _, hq₁⟩, ⟨_, _, hq₂⟩⟩ ↦ by
      rw [(divM_eq_and_modM_eq hq₁ hr).2, (divM_eq_and_modM_eq hq₂ hr).2], fun hm ↦
      ⟨modM w₁ (exp2 (K * t)), modM_lt hI0 (exp2_pos _),
        ⟨divM w₁ (exp2 (K * t)), divM_le hI0 (exp2_pos _),
          (mul_divM_add_modM hI0 (exp2_pos _)).symm⟩,
        ⟨divM w₂ (exp2 (K * t)), divM_le hI0 (exp2_pos _),
          by rw [hm]; exact (mul_divM_add_modM hI0 (exp2_pos _)).symm⟩⟩⟩
  have hfin := (hev n).mp (hI0 φ hφ v0 Fin.elim0 (fun j ↦ Fin.elim0 j)
    ((hev 0).mpr fun _ ↦ by
      rw [mul_zero, exp2_zero, (divM_eq_and_modM_eq (q := w₁) (r := 0) (by simp) zero_lt_one).2,
        (divM_eq_and_modM_eq (q := w₂) (r := 0) (by simp) zero_lt_one).2])
    (fun t ht ↦ (hev (t + 1)).mpr fun ht1 ↦ by
      have htn : t < n := add_one_le_iff.mp ht1
      rw [modM_exp2_mul_succ hI0, modM_exp2_mul_succ hI0,
        (hev t).mp ht (le_of_lt htn), hseq t htn]) n) le_rfl
  rwa [modM_eq_self_of_lt h₁, modM_eq_self_of_lt h₂] at hfin

private theorem seqAt_mono_of_step {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {m K B : M}
    (hstep : ∀ t < m, seqAt K B t ≤ seqAt K B (t + 1)) :
    ∀ {i j : M}, i ≤ j → j ≤ m → seqAt K B i ≤ seqAt K B j := by
  let φ : L2Formula 5 0 :=
    .imp (.le (.add (fv 3) (fv 4)) (fv 0)) (bdExLt (.exp2 (fv 1)) (bdExLt (.exp2 (fv 1))
      (.and (seqAtEqFormula (fv 1) (fv 2) (fv 3) (fv 5))
        (.and (seqAtEqFormula (fv 1) (fv 2) (.add (fv 3) (fv 4)) (fv 6)) (.le (fv 5) (fv 6))))))
  have hφ : φ.IsSigma 0 := L2Formula.IsSigma0.imp (.le _ _) (.bdExLt _ (.bdExLt _
    (.and (isSigma0_seqAtEqFormula _ _ _ _) (.and (isSigma0_seqAtEqFormula _ _ _ _) (.le _ _)))))
  intro i j hij hjm; obtain ⟨d, rfl⟩ := exists_add_of_le hij
  let v0 : Fin 4 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 m) K) B) i
  have hev : ∀ t : M, φ.Holds (Fin.snoc v0 t) Fin.elim0 ↔
      (i + t ≤ m → seqAt K B i ≤ seqAt K B (i + t)) := fun t ↦ by
    simp only [φ, holds_imp, holds_le, holds_bdExLt, holds_and, holds_seqAtEqFormula_iff hI0,
      eval_fv, eval_exp2, eval_add, v0]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    refine imp_congr_right fun _ ↦ ⟨fun ⟨_, _, _, _, h1, h2, hle⟩ ↦ by rwa [h1, h2], fun hle ↦
      ⟨_, seqAt_lt hI0 _ _ _, _, seqAt_lt hI0 _ _ _, rfl, rfl, hle⟩⟩
  exact (hev d).mp (hI0 φ hφ v0 Fin.elim0 (fun j ↦ Fin.elim0 j)
    ((hev 0).mpr fun _ ↦ by rw [add_zero])
    (fun t ht ↦ (hev (t + 1)).mpr fun ht1 ↦ by
      have hlt : i + t < m := add_one_le_iff.mp (by rwa [← add_assoc] at ht1)
      rw [← add_assoc]; exact le_trans ((hev t).mp ht (le_of_lt hlt)) (hstep (i + t) hlt)) d) hjm

end ArithHelpers

section HalesJewettDefs

/-- Substitution predicate for combinatorial lines in $\{0, \dots, k\}^N$: `w < 2^{(k+1) N}` is
the base-$2^{k+1}$ word obtained by replacing every wildcard (`k + 1`) coordinate of the
base-$2^{k+2}$ line code `ℓ` by `a`, leaving fixed coordinates ($\le k$) unchanged. -/
@[expose] public def IsLineSubst {M : Type*} [ExpArith M] (k N ℓ a w : M) : Prop :=
  w < exp2 ((k + 1) * N) ∧
  ∀ i < N, (seqAt (k + 2) ℓ i ≤ k → seqAt (k + 1) w i = seqAt (k + 2) ℓ i) ∧
    (seqAt (k + 2) ℓ i = k + 1 → seqAt (k + 1) w i = a)

/-- Definitional equality for `IsLineSubst`. -/
public theorem isLineSubst_def {M : Type*} [ExpArith M] (k N ℓ a w : M) :
    IsLineSubst k N ℓ a w = (w < exp2 ((k + 1) * N) ∧
      ∀ i < N, (seqAt (k + 2) ℓ i ≤ k → seqAt (k + 1) w i = seqAt (k + 2) ℓ i) ∧
        (seqAt (k + 2) ℓ i = k + 1 → seqAt (k + 1) w i = a)) := rfl

/-- Characterization of `IsLineSubst`. -/
public theorem isLineSubst_iff {M : Type*} [ExpArith M] {k N ℓ a w : M} :
    IsLineSubst k N ℓ a w ↔ w < exp2 ((k + 1) * N) ∧
      ∀ i < N, (seqAt (k + 2) ℓ i ≤ k → seqAt (k + 1) w i = seqAt (k + 2) ℓ i) ∧
        (seqAt (k + 2) ℓ i = k + 1 → seqAt (k + 1) w i = a) := Iff.rfl

/-- `IsHJDim k r N` asserts that every coded $r$-coloring $C < 2^{r \cdot 2^{(k+1) N}}$ of
$\{0, \dots, k\}^N$ (with color `modM (seqAt r C w) r`) admits a monochromatic proper
combinatorial line $\ell < 2^{(k+2) N}$. -/
@[expose] public def IsHJDim {M : Type*} [ExpArith M] (k r N : M) : Prop :=
  ∀ C < exp2 (r * exp2 ((k + 1) * N)), ∃ ℓ < exp2 ((k + 2) * N),
    (∀ i < N, seqAt (k + 2) ℓ i ≤ k + 1) ∧ (∃ i < N, seqAt (k + 2) ℓ i = k + 1) ∧
    ∃ c < r, ∀ a ≤ k, ∃ w : M, IsLineSubst k N ℓ a w ∧ modM (seqAt r C w) r = c

/-- Definitional equality for `IsHJDim`. -/
public theorem isHJDim_def {M : Type*} [ExpArith M] (k r N : M) :
    IsHJDim k r N = (∀ C < exp2 (r * exp2 ((k + 1) * N)), ∃ ℓ < exp2 ((k + 2) * N),
      (∀ i < N, seqAt (k + 2) ℓ i ≤ k + 1) ∧ (∃ i < N, seqAt (k + 2) ℓ i = k + 1) ∧
      ∃ c < r, ∀ a ≤ k, ∃ w : M, IsLineSubst k N ℓ a w ∧ modM (seqAt r C w) r = c) := rfl

/-- Characterization of `IsHJDim`. -/
public theorem isHJDim_iff {M : Type*} [ExpArith M] {k r N : M} :
    IsHJDim k r N ↔ ∀ C < exp2 (r * exp2 ((k + 1) * N)), ∃ ℓ < exp2 ((k + 2) * N),
      (∀ i < N, seqAt (k + 2) ℓ i ≤ k + 1) ∧ (∃ i < N, seqAt (k + 2) ℓ i = k + 1) ∧
      ∃ c < r, ∀ a ≤ k, ∃ w : M, IsLineSubst k N ℓ a w ∧ modM (seqAt r C w) r = c := Iff.rfl

private def isLineSubstFormula {m p : ℕ} (tk tN tℓ ta tw : L2Term m) : L2Formula m p :=
  let tk1 : L2Term m := .add tk .one; let tk2 : L2Term m := .add tk (.add .one .one)
  .and (.lt tw (.exp2 (.mul tk1 tN))) (bdAllLt tN (bdExLt (.exp2 tk2.lift)
    (.and (seqAtEqFormula tk2.lift.lift tℓ.lift.lift (fv m) (fv (m + 1)))
      (.and (.imp (.le (fv (m + 1)) tk.lift.lift)
          (seqAtEqFormula tk1.lift.lift tw.lift.lift (fv m) (fv (m + 1))))
        (.imp (.eq (fv (m + 1)) tk1.lift.lift)
          (seqAtEqFormula tk1.lift.lift tw.lift.lift (fv m) ta.lift.lift))))))

private theorem isSigma0_isLineSubstFormula {m p : ℕ} (tk tN tℓ ta tw : L2Term m) :
    (isLineSubstFormula (p := p) tk tN tℓ ta tw).IsSigma0 :=
  .and (.lt _ _) (.bdAllLt _ (.bdExLt _ (.and (isSigma0_seqAtEqFormula _ _ _ _)
    (.and (.imp (.le _ _) (isSigma0_seqAtEqFormula _ _ _ _))
      (.imp (.eq _ _) (isSigma0_seqAtEqFormula _ _ _ _))))))

private theorem holds_isLineSubstFormula_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {m p : ℕ} (tk tN tℓ ta tw : L2Term m) (v : Fin m → M)
    (S : Fin p → Set M) :
    (isLineSubstFormula tk tN tℓ ta tw).Holds v S ↔
      IsLineSubst (tk.eval v) (tN.eval v) (tℓ.eval v) (ta.eval v) (tw.eval v) := by
  simp only [isLineSubstFormula, isLineSubst_iff, holds_and, holds_lt, holds_bdAllLt, holds_bdExLt,
    holds_imp, holds_le, holds_eq, holds_seqAtEqFormula_iff hI0, eval_fv, eval_exp2, eval_mul,
    eval_add, eval_one, eval_lift, one_add_one_eq_two]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ imp_congr_right fun _ ↦
    ⟨fun ⟨_, _, hd, h1, h2⟩ ↦ by rw [hd]; exact ⟨h1, h2⟩,
     fun ⟨h1, h2⟩ ↦ ⟨_, seqAt_lt hI0 _ _ _, rfl, h1, h2⟩⟩

private def isHJDimFormula : L2Formula 3 0 :=
  bdAllLt (.exp2 (.mul (fv 0) (.exp2 (.mul (.add (fv 1) .one) (fv 2)))))
    (bdExLt (.exp2 (.mul (.add (fv 1) (.add .one .one)) (fv 2)))
      (.and (bdAllLt (fv 2) (bdExLe (.add (fv 1) .one)
          (seqAtEqFormula (.add (fv 1) (.add .one .one)) (fv 4) (fv 5) (fv 6))))
        (.and (bdExLt (fv 2)
            (seqAtEqFormula (.add (fv 1) (.add .one .one)) (fv 4) (fv 5) (.add (fv 1) .one)))
          (bdExLt (fv 0) (bdAllLe (fv 1) (bdExLt (.exp2 (.mul (.add (fv 1) .one) (fv 2)))
            (.and (isLineSubstFormula (fv 1) (fv 2) (fv 4) (fv 6) (fv 7))
              (colorEqFormula (fv 0) (fv 3) (fv 7) (fv 5)))))))))

private theorem isSigma0_isHJDimFormula : isHJDimFormula.IsSigma0 :=
  .bdAllLt _ (.bdExLt _ (.and (.bdAllLt _ (.bdExLe _ (isSigma0_seqAtEqFormula _ _ _ _)))
    (.and (.bdExLt _ (isSigma0_seqAtEqFormula _ _ _ _))
      (.bdExLt _ (.bdAllLe _ (.bdExLt _ (.and (isSigma0_isLineSubstFormula _ _ _ _ _)
        (isSigma0_colorEqFormula _ _ _ _))))))))

private theorem holds_isHJDimFormula_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {r k N : M} (hr : 0 < r) :
    isHJDimFormula.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 r) k) N) Fin.elim0 ↔
      IsHJDim k r N := by
  simp only [isHJDimFormula, isHJDim_iff, holds_bdAllLt, holds_bdExLt, holds_bdAllLe, holds_bdExLe,
    holds_and, holds_seqAtEqFormula_iff hI0, holds_isLineSubstFormula_iff hI0,
    holds_colorEqFormula_iff hI0, eval_fv, eval_exp2, eval_mul, eval_add, eval_one,
    one_add_one_eq_two]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last, hr, true_and]
  refine forall_congr' fun C ↦ imp_congr_right fun _ ↦ exists_congr fun ℓ ↦ and_congr_right fun _ ↦
    and_congr (forall_congr' fun i ↦ imp_congr_right fun _ ↦
      ⟨fun ⟨_, hd, heq⟩ ↦ heq ▸ hd, fun hle ↦ ⟨_, hle, rfl⟩⟩)
      (and_congr_right fun _ ↦ exists_congr fun c ↦ and_congr_right fun _ ↦
        forall_congr' fun a ↦ imp_congr_right fun _ ↦
          ⟨fun ⟨w, _, hsub, hc⟩ ↦ ⟨w, hsub, hc⟩, fun ⟨w, hsub, hc⟩ ↦ ⟨w, hsub.1, hsub, hc⟩⟩)

private theorem isHJDim_pos_dim {M : Type*} [ExpArith M] {k r N : M} (h : IsHJDim k r N) :
    0 < N := by obtain ⟨_, _, _, ⟨i, hi, _⟩, _⟩ := h 0 (exp2_pos _); exact lt_of_le_of_lt zero_le hi

private theorem isHJDim_zero_one {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {r : M} (hr : 0 < r) : IsHJDim 0 r 1 := fun C _ ↦ by
  have h1lt4 : (1 : M) < exp2 ((0 + 2) * 1) := by
    rw [zero_add, mul_one, ← one_add_one_eq_two]
    exact lt_trans (ExpArith.lt_add_one 1) (lt_exp2 _)
  have hseq1 : seqAt (0 + 2) (1 : M) 0 = 1 := by
    rw [seqAt_def, mul_zero, exp2_zero,
      (divM_eq_and_modM_eq (q := 1) (r := 0) (by simp) zero_lt_one).1]
    exact modM_eq_self_of_lt (by simpa [mul_one] using h1lt4)
  have hlt1 : ∀ {i : M}, i < 1 → i = 0 := fun hi ↦
    le_antisymm (lt_add_one_iff.mp (by simpa using hi)) zero_le
  refine ⟨1, h1lt4, fun i hi ↦ by rw [hlt1 hi, hseq1, zero_add],
    ⟨0, zero_lt_one, by simpa using hseq1⟩, modM (seqAt r C 0) r, modM_lt hI0 hr, fun a ha ↦ ?_⟩
  rw [le_antisymm ha zero_le]
  refine ⟨0, ⟨exp2_pos _, fun i hi ↦ ?_⟩, rfl⟩
  rw [hlt1 hi, hseq1, seqAt_zero]
  exact ⟨fun h ↦ absurd h (not_le_of_gt zero_lt_one), fun _ ↦ rfl⟩

end HalesJewettDefs

section ShelahPrefixAndWords

private def IsShelahPref {M : Type*} [ExpArith M] (k r m N P : M) : Prop :=
  0 < N ∧ P < exp2 (N * (m + 1)) ∧ seqAt N P 0 = 0 ∧ seqAt N P m = N ∧
  ∀ j < m, ∃ n S : M, seqAt N P j + n = seqAt N P (j + 1) ∧ seqAt N P (j + 1) + S = N ∧
    n = exp2 (r * exp2 ((k + 2) * (j + S)))

private theorem shelahPref_mono {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {k r m N P : M} (hP : IsShelahPref k r m N P) :
    ∀ {i j : M}, i ≤ j → j ≤ m → seqAt N P i ≤ seqAt N P j :=
  seqAt_mono_of_step hI0 fun t ht ↦ by
    obtain ⟨_, _, hst, _, _⟩ := hP.2.2.2.2 t ht; rw [← hst]; exact le_self_add

private theorem shelahPref_le_N {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {k r m N P : M} (hP : IsShelahPref k r m N P)
    {j : M} (hj : j ≤ m) : seqAt N P j ≤ N :=
  le_of_le_of_eq (shelahPref_mono hI0 hP hj le_rfl) hP.2.2.2.1

private theorem shelahPref_partition {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {k r m N P : M} (hP : IsShelahPref k r m N P) (hm : 0 < m)
    {pos : M} (hpos : pos < N) :
    ∃ j < m, seqAt N P j ≤ pos ∧ pos < seqAt N P (j + 1) := by
  let φ : L2Formula 4 0 :=
    bdExLt (.exp2 (fv 0)) (.and (seqAtEqFormula (fv 0) (fv 1) (fv 3) (fv 4)) (.le (fv 4) (fv 2)))
  let v0 : Fin 3 → M := Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) P) pos
  have hev : ∀ j : M, φ.Holds (Fin.snoc v0 j) Fin.elim0 ↔ seqAt N P j ≤ pos := fun j ↦ by
    simp only [φ, holds_bdExLt, holds_and, holds_seqAtEqFormula_iff hI0, holds_le, eval_fv,
      eval_exp2, v0]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    exact ⟨fun ⟨_, _, h1, hle⟩ ↦ h1 ▸ hle, fun hle ↦ ⟨_, seqAt_lt hI0 _ _ _, rfl, hle⟩⟩
  obtain ⟨j, hjm, hle, hmax⟩ := exists_greatest_sigma0 hI0 φ
    (.bdExLt _ (.and (isSigma0_seqAtEqFormula _ _ _ _) (.le _ _))) v0 Fin.elim0
    (fun j ↦ Fin.elim0 j) m ⟨0, hm, (hev 0).mpr (by rw [hP.2.2.1]; exact zero_le)⟩
  refine ⟨j, hjm, (hev j).mp hle, ?_⟩
  rcases lt_or_eq_of_le (add_one_le_iff.mpr hjm) with hj1 | hj1
  · exact not_le.mp fun hle1 ↦ hmax (j + 1) hj1 (ExpArith.lt_add_one j) ((hev (j + 1)).mpr hle1)
  · rwa [hj1, hP.2.2.2.1]

private theorem shelahPref_unique_block {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {k r m N P : M} (hP : IsShelahPref k r m N P)
    {j₁ j₂ pos : M} (hj₁ : j₁ < m) (hj₂ : j₂ < m) (h1 : seqAt N P j₁ ≤ pos)
    (h1' : pos < seqAt N P (j₁ + 1)) (h2 : seqAt N P j₂ ≤ pos) (h2' : pos < seqAt N P (j₂ + 1)) :
    j₁ = j₂ := by
  have hlt : ∀ {a b : M}, a < b → b < m → pos < seqAt N P (a + 1) → seqAt N P b ≤ pos → False :=
    fun hab hbm ha hb ↦ not_lt_of_ge hb
      (lt_of_lt_of_le ha (shelahPref_mono hI0 hP (add_one_le_iff.mpr hab) (le_of_lt hbm)))
  rcases lt_trichotomy j₁ j₂ with h | rfl | h
  · exact (hlt h hj₂ h1' h2).elim
  · rfl
  · exact (hlt h hj₁ h2' h1).elim

private theorem exists_shelah_prefix_sums {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (hI1 : ModelsISigma 1 M 𝒮) {k r m : M} (hm : 0 < m) :
    ∃ N P : M, IsShelahPref k r m N P := by
  let θ : L2Formula 6 0 :=
    .and (.lt (fv 5) (.exp2 (.mul (fv 4) (.add (fv 3) .one))))
      (.and (seqAtEqFormula (fv 4) (fv 5) .zero .zero)
        (bdAllLt (fv 3) (.imp (.lt (fv 6) (fv 2)) (bdExLt (fv 2)
          (.and (.eq (.add (.add (fv 7) (fv 6)) .one) (fv 2)) (bdExLt (.exp2 (fv 4))
            (.and (seqAtEqFormula (fv 4) (fv 5) (fv 6) (fv 8))
              (seqAtEqFormula (fv 4) (fv 5) (.add (fv 6) .one) (.add (fv 8)
                (.exp2 (.mul (fv 1) (.exp2 (.mul (.add (fv 0) (.add .one .one))
                  (.add (fv 7) (fv 8)))))))))))))))
  have hθ : θ.IsSigma0 := .and (.lt _ _) (.and (isSigma0_seqAtEqFormula _ _ _ _)
    (.bdAllLt _ (.imp (.lt _ _) (.bdExLt _ (.and (.eq _ _) (.bdExLt _
      (.and (isSigma0_seqAtEqFormula _ _ _ _) (isSigma0_seqAtEqFormula _ _ _ _))))))))
  let v0 : Fin 3 → M := Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 k) r) m
  have hev : ∀ s : M, θ.ex.ex.Holds (Fin.snoc v0 s) Fin.elim0 ↔
      ∃ K B : M, B < exp2 (K * (s + 1)) ∧ seqAt K B 0 = 0 ∧
        ∀ t < s, t < m → ∃ j < m, j + t + 1 = m ∧
          seqAt K B (t + 1) = seqAt K B t + exp2 (r * exp2 ((k + 2) * (j + seqAt K B t))) := by
    intro s
    simp only [θ, holds_ex, holds_and, holds_lt, holds_bdAllLt, holds_imp, holds_bdExLt, holds_eq,
      holds_seqAtEqFormula_iff hI0, eval_fv, eval_exp2, eval_mul, eval_add, eval_one, eval_zero,
      one_add_one_eq_two, v0]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    refine exists_congr fun K ↦ exists_congr fun B ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ forall_congr' fun t ↦ imp_congr_right fun _ ↦
        imp_congr_right fun _ ↦ exists_congr fun j ↦ and_congr_right fun _ ↦
          and_congr_right fun _ ↦ ⟨fun ⟨_, _, hu, hnext⟩ ↦ by rwa [← hu] at hnext,
            fun hnext ↦ ⟨_, seqAt_lt hI0 _ _ _, rfl, hnext⟩⟩
  have hstep : ∀ s : M, θ.ex.ex.Holds (Fin.snoc v0 s) Fin.elim0 →
      θ.ex.ex.Holds (Fin.snoc v0 (s + 1)) Fin.elim0 := fun s hs ↦ by
    obtain ⟨K, B, hB, hB0, hBstep⟩ := (hev s).mp hs; rw [hev]
    by_cases hsm : s < m
    · set j₀ := subM m (s + 1)
      have hj₀_eq : j₀ + s + 1 = m := by
        rw [add_assoc, add_comm j₀, add_subM_cancel (add_one_le_iff.mpr hsm)]
      have hj₀_lt : j₀ < m := by
        rw [← hj₀_eq, add_assoc]
        exact lt_add_of_pos_right j₀ (lt_of_le_of_lt zero_le (ExpArith.lt_add_one s))
      set vnext := seqAt K B s + exp2 (r * exp2 ((k + 2) * (j₀ + seqAt K B s)))
      set K' := K + vnext
      let ψ : L2Formula 6 0 :=
        (L2Formula.and (.le (fv 4) (fv 2)) (seqAtEqFormula (fv 0) (fv 1) (fv 4) (fv 5))).or
          (.and (.eq (fv 4) (.add (fv 2) .one)) (.eq (fv 5) (fv 3)))
      let wv : Fin 4 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 K) B) s) vnext
      have hψev : ∀ i val : M, ψ.Holds (Fin.snoc (Fin.snoc wv i) val) Fin.elim0 ↔
          (i ≤ s ∧ seqAt K B i = val) ∨ (i = s + 1 ∧ val = vnext) := fun i val ↦ by
        simp only [ψ, holds_or, holds_and, holds_le, holds_eq, holds_seqAtEqFormula_iff hI0,
          eval_fv, eval_add, eval_one, wv]
        simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
      obtain ⟨B', hB', hB'sat⟩ := exists_seq_code_of_isigma0 hI0 ψ
        ((L2Formula.IsSigma0.and (.le _ _) (isSigma0_seqAtEqFormula _ _ _ _)).or
          (.and (.eq _ _) (.eq _ _))) wv Fin.elim0 (fun j ↦ Fin.elim0 j) K' (s + 1 + 1)
          fun i hi ↦ by
          rcases lt_or_eq_of_le (lt_add_one_iff.mp hi) with hilt | rfl
          · exact ⟨seqAt K B i, lt_of_lt_of_le (seqAt_lt hI0 K B i) (exp2_mono le_self_add),
              (hψev i _).mpr (Or.inl ⟨lt_add_one_iff.mp hilt, rfl⟩)⟩
          · exact ⟨vnext, lt_of_le_of_lt le_add_self (lt_exp2 K'),
              (hψev _ _).mpr (Or.inr ⟨rfl, rfl⟩)⟩
      have hagree : ∀ i ≤ s, seqAt K' B' i = seqAt K B i := fun i hi ↦
        ((hψev i _).mp (hB'sat i (lt_trans (lt_add_one_iff.mpr hi) (ExpArith.lt_add_one _)))).elim
          (·.2.symm) fun h ↦ absurd (h.1 ▸ hi) (not_le_of_gt (ExpArith.lt_add_one s))
      have hlast : seqAt K' B' (s + 1) = vnext :=
        ((hψev (s + 1) _).mp (hB'sat (s + 1) (ExpArith.lt_add_one _))).elim
          (fun h ↦ absurd h.1 (not_le_of_gt (ExpArith.lt_add_one s))) (·.2)
      refine ⟨K', B', hB', by rw [hagree 0 zero_le, hB0], fun t ht htm ↦ ?_⟩
      rcases lt_or_eq_of_le (lt_add_one_iff.mp ht) with hts | rfl
      · rw [hagree (t + 1) (add_one_le_iff.mpr hts), hagree t (le_of_lt hts)]
        exact hBstep t hts htm
      · exact ⟨j₀, hj₀_lt, hj₀_eq, by rw [hlast, hagree t le_rfl]⟩
    · obtain ⟨hB', _, hold⟩ := seqAt_append hI0 hB (exp2_pos K)
      refine ⟨K, B + exp2 (K * (s + 1)) * 0, hB',
        by rw [hold 0 (lt_of_le_of_lt zero_le (ExpArith.lt_add_one s)), hB0], fun t _ htm ↦ ?_⟩
      have hts : t < s := lt_of_lt_of_le htm (not_lt.mp hsm)
      rw [hold (t + 1) (add_lt_add_left hts 1), hold t (lt_trans hts (ExpArith.lt_add_one s))]
      exact hBstep t hts htm
  obtain ⟨K, B, _, hB0, hBstep⟩ :=
    (hev m).mp (hI1 θ.ex.ex (L2Formula.IsSigma.ex (.ex_isSigma0 hθ)) v0 Fin.elim0
      (fun j ↦ Fin.elim0 j) ((hev 0).mpr ⟨1, 0, exp2_pos _, seqAt_zero _ _,
        fun t ht ↦ absurd ht (not_lt_of_ge zero_le)⟩) hstep m)
  set N := seqAt K B m
  have hBmono : ∀ {i j : M}, i ≤ j → j ≤ m → seqAt K B i ≤ seqAt K B j :=
    seqAt_mono_of_step hI0 fun t ht ↦ by
      obtain ⟨_, _, _, hst⟩ := hBstep t ht ht; rw [hst]; exact le_self_add
  have hNpos : 0 < N := by
    obtain ⟨m', hm'⟩ := exists_add_of_le (show (1 : M) ≤ m by simpa using add_one_le_iff.mpr hm)
    have hm'_lt : m' < m := by rw [hm', add_comm]; exact ExpArith.lt_add_one m'
    obtain ⟨_, _, _, hst⟩ := hBstep m' hm'_lt hm'_lt
    rw [show N = seqAt K B (m' + 1) by rw [add_comm, ← hm'], hst]
    exact lt_of_le_of_lt zero_le (lt_add_of_pos_right _ (exp2_pos _))
  let γ : L2Formula 6 0 :=
    bdExLe (fv 0) (.and (.eq (.add (fv 4) (fv 6)) (fv 0))
      (bdExLe (fv 3) (.and (seqAtEqFormula (fv 1) (fv 2) (fv 6) (fv 7))
        (.eq (.add (fv 5) (fv 7)) (fv 3)))))
  let u0 : Fin 4 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 m) K) B) N
  have hγev : ∀ i val : M, γ.Holds (Fin.snoc (Fin.snoc u0 i) val) Fin.elim0 ↔
      ∃ t ≤ m, i + t = m ∧ ∃ s ≤ N, seqAt K B t = s ∧ val + s = N := fun i val ↦ by
    simp only [γ, holds_bdExLe, holds_and, holds_eq, holds_seqAtEqFormula_iff hI0, eval_fv,
      eval_add, u0]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  obtain ⟨P, hP, hPsat⟩ := exists_seq_code_of_isigma0 hI0 γ
    (.bdExLe _ (.and (.eq _ _) (.bdExLe _ (.and (isSigma0_seqAtEqFormula _ _ _ _) (.eq _ _)))))
    u0 Fin.elim0 (fun j ↦ Fin.elim0 j) N (m + 1) fun i hi ↦ by
      have him : i ≤ m := lt_add_one_iff.mp hi; set t := subM m i
      have hit : i + t = m := add_subM_cancel him
      have htm : t ≤ m := by rw [← hit]; exact le_add_self
      have hBt : seqAt K B t ≤ N := hBmono htm le_rfl
      exact ⟨subM N (seqAt K B t), lt_of_le_of_lt (subM_le N _) (lt_exp2 N),
        (hγev i _).mpr ⟨t, htm, hit, seqAt K B t, hBt, rfl, by rw [add_comm, add_subM_cancel hBt]⟩⟩
  have hPsum : ∀ i ≤ m, ∀ t : M, i + t = m → seqAt N P i + seqAt K B t = N := fun i hi t hit ↦ by
    obtain ⟨t', _, hit', s, _, hs, hval⟩ := (hγev i _).mp (hPsat i (lt_add_one_iff.mpr hi))
    rw [← add_left_cancel' (hit'.trans hit.symm), hs]; exact hval
  refine ⟨N, P, hNpos, hP,
    add_right_cancel' ((hPsum 0 zero_le m (zero_add m)).trans (zero_add N).symm),
    by have h := hPsum m le_rfl 0 (add_zero m); rwa [hB0, add_zero] at h, fun j hj ↦ ?_⟩
  set t := subM m (j + 1); have hjt : j + 1 + t = m := add_subM_cancel (add_one_le_iff.mpr hj)
  have htm : t < m := by
    rw [← hjt]; exact lt_of_lt_of_le (lt_add_of_pos_left t zero_lt_one)
      (by rw [add_assoc, add_comm 1 t]; exact le_add_self)
  obtain ⟨j', _, hj'eq, hst⟩ := hBstep t htm htm
  rw [add_right_cancel' (add_right_cancel' (hj'eq.trans (by rw [← hjt]; ring)))] at hst
  refine ⟨exp2 (r * exp2 ((k + 2) * (j + seqAt K B t))), seqAt K B t, ?_,
    hPsum (j + 1) (add_one_le_iff.mpr hj) t hjt, rfl⟩
  have h1 := hPsum j (le_of_lt hj) (t + 1) (by rw [← hjt]; ring)
  have h2 := hPsum (j + 1) (add_one_le_iff.mpr hj) t hjt; rw [hst] at h1
  exact add_right_cancel' (calc
    seqAt N P j + exp2 (r * exp2 ((k + 2) * (j + seqAt K B t))) + seqAt K B t
      = seqAt N P j + (seqAt K B t + exp2 (r * exp2 ((k + 2) * (j + seqAt K B t)))) := by ring
    _ = N := h1
    _ = seqAt N P (j + 1) + seqAt K B t := h2.symm)

private def ShelahDigit {M : Type*} [ExpArith M] (k W m N P j A D q t pos val : M) : Prop :=
  (∃ i < j, seqAt N P i ≤ pos ∧ pos < seqAt N P (i + 1) ∧
    ((pos < seqAt N A i ∧ val = 0) ∨
      (seqAt N A i ≤ pos ∧ pos < seqAt N D i ∧ seqAt W q i = val) ∨
      (seqAt N D i ≤ pos ∧ val = k + 1))) ∨
  (j < m ∧ seqAt N P j ≤ pos ∧ pos < seqAt N P (j + 1) ∧
    ((pos < t ∧ val = 0) ∨ (t ≤ pos ∧ val = k + 1))) ∨
  (j < m ∧ ∃ s < N, seqAt N P (j + 1) + s = pos ∧ seqAt W q (j + s) = val)

private def IsShelahWord {M : Type*} [ExpArith M] (k W m N P j A D q t w : M) : Prop :=
  w < exp2 (W * N) ∧ ∀ pos < N, ShelahDigit k W m N P j A D q t pos (seqAt W w pos)

private def shelahDigitFormula : L2Formula 12 0 :=
  L2Formula.or
    (bdExLt (fv 5) (bdExLt (.exp2 (fv 3)) (bdExLt (.exp2 (fv 3)) (bdExLt (.exp2 (fv 3))
      (bdExLt (.exp2 (fv 3)) (.and (seqAtEqFormula (fv 3) (fv 4) (fv 12) (fv 13))
        (.and (seqAtEqFormula (fv 3) (fv 4) (.add (fv 12) .one) (fv 14))
          (.and (seqAtEqFormula (fv 3) (fv 6) (fv 12) (fv 15))
            (.and (seqAtEqFormula (fv 3) (fv 7) (fv 12) (fv 16))
              (.and (.and (.le (fv 13) (fv 10)) (.lt (fv 10) (fv 14)))
                (.or (.and (.lt (fv 10) (fv 15)) (.eq (fv 11) .zero))
                  (.or (.and (.and (.le (fv 15) (fv 10)) (.lt (fv 10) (fv 16)))
                      (seqAtEqFormula (fv 1) (fv 8) (fv 12) (fv 11)))
                    (.and (.le (fv 16) (fv 10)) (.eq (fv 11) (.add (fv 0) .one)))))))))))))))
    (.or (.and (.lt (fv 5) (fv 2)) (bdExLt (.exp2 (fv 3)) (bdExLt (.exp2 (fv 3))
        (.and (seqAtEqFormula (fv 3) (fv 4) (fv 5) (fv 12))
          (.and (seqAtEqFormula (fv 3) (fv 4) (.add (fv 5) .one) (fv 13))
            (.and (.and (.le (fv 12) (fv 10)) (.lt (fv 10) (fv 13)))
              (.or (.and (.lt (fv 10) (fv 9)) (.eq (fv 11) .zero))
                (.and (.le (fv 9) (fv 10)) (.eq (fv 11) (.add (fv 0) .one))))))))))
      (.and (.lt (fv 5) (fv 2)) (bdExLt (.exp2 (fv 3)) (bdExLt (fv 3)
        (.and (seqAtEqFormula (fv 3) (fv 4) (.add (fv 5) .one) (fv 12))
          (.and (.eq (.add (fv 12) (fv 13)) (fv 10))
            (seqAtEqFormula (fv 1) (fv 8) (.add (fv 5) (fv 13)) (fv 11))))))))

private theorem isSigma0_shelahDigitFormula : shelahDigitFormula.IsSigma0 := by
  have hs := @isSigma0_seqAtEqFormula
  exact L2Formula.IsSigma0.or
    (.bdExLt _ (.bdExLt _ (.bdExLt _ (.bdExLt _ (.bdExLt _ (.and (hs _ _ _ _) (.and (hs _ _ _ _)
      (.and (hs _ _ _ _) (.and (hs _ _ _ _) (.and (.and (.le _ _) (.lt _ _))
        (.or (.and (.lt _ _) (.eq _ _)) (.or (.and (.and (.le _ _) (.lt _ _)) (hs _ _ _ _))
          (.and (.le _ _) (.eq _ _))))))))))))))
    (.or (.and (.lt _ _) (.bdExLt _ (.bdExLt _ (.and (hs _ _ _ _) (.and (hs _ _ _ _)
        (.and (.and (.le _ _) (.lt _ _))
          (.or (.and (.lt _ _) (.eq _ _)) (.and (.le _ _) (.eq _ _)))))))))
      (.and (.lt _ _) (.bdExLt _ (.bdExLt _ (.and (hs _ _ _ _) (.and (.eq _ _) (hs _ _ _ _)))))))

private theorem holds_shelahDigitFormula_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (v : Fin 12 → M) :
    shelahDigitFormula.Holds v Fin.elim0 ↔
      ShelahDigit (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) (v ⟨3, by omega⟩)
        (v ⟨4, by omega⟩) (v ⟨5, by omega⟩) (v ⟨6, by omega⟩) (v ⟨7, by omega⟩)
        (v ⟨8, by omega⟩) (v ⟨9, by omega⟩) (v ⟨10, by omega⟩) (v ⟨11, by omega⟩) := by
  simp only [shelahDigitFormula, ShelahDigit, holds_or, holds_and, holds_bdExLt, holds_le,
    holds_lt, holds_eq, holds_seqAtEqFormula_iff hI0, eval_fv, eval_exp2, eval_add, eval_one,
    eval_zero]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  refine or_congr (exists_congr fun i ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩)
    (or_congr (and_congr_right fun _ ↦ ⟨?_, ?_⟩) (and_congr_right fun _ ↦ ⟨?_, ?_⟩))
  · rintro ⟨_, _, _, _, _, _, _, _, hp1, hp2, ha, hd, ⟨hle, hlt⟩, hcases⟩
    rw [← hp1] at hle; rw [← hp2] at hlt; rw [← ha, ← hd] at hcases
    exact ⟨hle, hlt, hcases.imp id (fun h ↦ h.imp (fun ⟨⟨a, b⟩, c⟩ ↦ ⟨a, b, c⟩) id)⟩
  · rintro ⟨hle, hlt, hcases⟩
    exact ⟨_, seqAt_lt hI0 _ _ _, _, seqAt_lt hI0 _ _ _, _, seqAt_lt hI0 _ _ _,
      _, seqAt_lt hI0 _ _ _, rfl, rfl, rfl, rfl, ⟨hle, hlt⟩,
      hcases.imp id (fun h ↦ h.imp (fun ⟨a, b, c⟩ ↦ ⟨⟨a, b⟩, c⟩) id)⟩
  · rintro ⟨_, _, _, _, hp1, hp2, ⟨hle, hlt⟩, hcases⟩
    rw [← hp1] at hle; rw [← hp2] at hlt; exact ⟨hle, hlt, hcases⟩
  · rintro ⟨hle, hlt, hcases⟩
    exact ⟨_, seqAt_lt hI0 _ _ _, _, seqAt_lt hI0 _ _ _, rfl, rfl, ⟨hle, hlt⟩, hcases⟩
  · rintro ⟨_, _, s, hs, hp, hsum, hq⟩; rw [← hp] at hsum; exact ⟨s, hs, hsum, hq⟩
  · rintro ⟨s, hs, hsum, hq⟩; exact ⟨_, seqAt_lt hI0 _ _ _, s, hs, rfl, hsum, hq⟩

private def shelahWordFormula : L2Formula 11 0 :=
  .and (.lt (fv 10) (.exp2 (.mul (fv 1) (fv 3)))) (bdAllLt (fv 3) (bdExLt (.exp2 (fv 1))
    (.and (seqAtEqFormula (fv 1) (fv 10) (fv 11) (fv 12)) (shelahDigitFormula.substVars
      (vec12 (fv 0) (fv 1) (fv 2) (fv 3) (fv 4) (fv 5) (fv 6) (fv 7) (fv 8) (fv 9)
        (fv 11) (fv 12))))))

private theorem isSigma0_shelahWordFormula : shelahWordFormula.IsSigma0 :=
  .and (.lt _ _) (.bdAllLt _ (.bdExLt _
    (.and (isSigma0_seqAtEqFormula _ _ _ _) (isSigma0_shelahDigitFormula.substVars _))))

private theorem holds_shelahWordFormula_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (v : Fin 11 → M) :
    shelahWordFormula.Holds v Fin.elim0 ↔
      IsShelahWord (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) (v ⟨3, by omega⟩)
        (v ⟨4, by omega⟩) (v ⟨5, by omega⟩) (v ⟨6, by omega⟩) (v ⟨7, by omega⟩)
        (v ⟨8, by omega⟩) (v ⟨9, by omega⟩) (v ⟨10, by omega⟩) := by
  simp only [shelahWordFormula, IsShelahWord, holds_and, holds_lt, holds_bdAllLt, holds_bdExLt,
    holds_seqAtEqFormula_iff hI0, holds_substVars, holds_shelahDigitFormula_iff hI0, eval_fv,
    eval_exp2, eval_mul, vec12]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  refine and_congr_right fun _ ↦ forall_congr' fun pos ↦ imp_congr_right fun _ ↦
    ⟨fun ⟨_, _, hd, hdig⟩ ↦ by rwa [hd], fun hdig ↦ ⟨_, seqAt_lt hI0 _ _ _, rfl, hdig⟩⟩

private theorem shelahDigit_unique {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {k r W m N P j A D q t pos v₁ v₂ : M}
    (hP : IsShelahPref k r m N P) (hj : j ≤ m) (hAD : ∀ i < j, seqAt N A i ≤ seqAt N D i)
    (h₁ : ShelahDigit k W m N P j A D q t pos v₁)
    (h₂ : ShelahDigit k W m N P j A D q t pos v₂) : v₁ = v₂ := by
  have hdisj : ∀ {i : M}, i < j → pos < seqAt N P (i + 1) →
      (j < m → seqAt N P j ≤ pos → False) ∧ (j < m → ∀ s, seqAt N P (j + 1) + s = pos → False) :=
    fun hij hlt ↦ ⟨fun hjm hpj ↦ not_lt_of_ge hpj (lt_of_lt_of_le hlt
        (shelahPref_mono hI0 hP (add_one_le_iff.mpr hij) (le_of_lt hjm))),
      fun hjm s hsum ↦ not_lt_of_ge (by rw [← hsum]; exact le_self_add)
        (lt_of_lt_of_le hlt (shelahPref_mono hI0 hP (add_le_add_left (le_of_lt hij) 1)
          (add_one_le_iff.mpr hjm)))⟩
  rcases h₁ with ⟨i₁, hi₁, hp1, hp1', hc₁⟩ | ⟨hjm, hp1, hp1', hc₁⟩ | ⟨hjm, s₁, _, hs₁, hv₁⟩
  · rcases h₂ with ⟨i₂, hi₂, hp2, hp2', hc₂⟩ | ⟨hjm, hp2, _, _⟩ | ⟨hjm, s₂, _, hs₂, _⟩
    · have heq := shelahPref_unique_block hI0 hP (lt_of_lt_of_le hi₁ hj)
        (lt_of_lt_of_le hi₂ hj) hp1 hp1' hp2 hp2'
      subst heq
      rcases hc₁ with ⟨a1, rfl⟩ | ⟨a1, d1, hq1⟩ | ⟨d1, rfl⟩ <;>
        rcases hc₂ with ⟨a2, rfl⟩ | ⟨a2, d2, hq2⟩ | ⟨d2, rfl⟩ <;> first
        | rfl | exact hq1.symm.trans hq2 | exact absurd a1 (not_lt_of_ge a2)
        | exact absurd a2 (not_lt_of_ge a1) | exact absurd d1 (not_lt_of_ge d2)
        | exact absurd d2 (not_lt_of_ge d1)
        | exact absurd (lt_of_lt_of_le a1 (hAD i₁ hi₁)) (not_lt_of_ge d2)
        | exact absurd (lt_of_lt_of_le a2 (hAD i₁ hi₁)) (not_lt_of_ge d1)
    · exact ((hdisj hi₁ hp1').1 hjm hp2).elim
    · exact ((hdisj hi₁ hp1').2 hjm s₂ hs₂).elim
  · rcases h₂ with ⟨i₂, hi₂, _, hp2', _⟩ | ⟨_, _, _, hc₂⟩ | ⟨_, s₂, _, hs₂, _⟩
    · exact ((hdisj hi₂ hp2').1 hjm hp1).elim
    · rcases hc₁ with ⟨a1, rfl⟩ | ⟨a1, rfl⟩ <;> rcases hc₂ with ⟨a2, rfl⟩ | ⟨a2, rfl⟩ <;>
        first | rfl | exact absurd a1 (not_lt_of_ge a2) | exact absurd a2 (not_lt_of_ge a1)
    · exact absurd hp1' (not_lt_of_ge (by rw [← hs₂]; exact le_self_add))
  · rcases h₂ with ⟨i₂, hi₂, _, hp2', _⟩ | ⟨_, _, hp2', _⟩ | ⟨_, s₂, _, hs₂, hv₂⟩
    · exact ((hdisj hi₂ hp2').2 hjm s₁ hs₁).elim
    · exact absurd hp2' (not_lt_of_ge (by rw [← hs₁]; exact le_self_add))
    · have hss : s₁ = s₂ := add_left_cancel' (hs₁.trans hs₂.symm)
      subst s₂; exact hv₁.symm.trans hv₂

private theorem exists_isShelahWord {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {k r W m N P j A D q t : M}
    (hP : IsShelahPref k r m N P) (hm : 0 < m) (hkW : k + 1 < exp2 W) :
    ∃ w : M, IsShelahWord k W m N P j A D q t w := by
  let v0 : Fin 10 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
    (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 k) W) m) N) P) j) A) D) q) t
  have hev : ∀ pos val : M, shelahDigitFormula.Holds (Fin.snoc (Fin.snoc v0 pos) val) Fin.elim0 ↔
      ShelahDigit k W m N P j A D q t pos val := fun pos val ↦ by
    rw [holds_shelahDigitFormula_iff hI0]
    simp only [v0]; simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  obtain ⟨w, hw, hwsat⟩ := exists_seq_code_of_isigma0 hI0 shelahDigitFormula
    isSigma0_shelahDigitFormula v0 Fin.elim0 (fun j ↦ Fin.elim0 j) W N fun pos hpos ↦ by
      obtain ⟨i, him, hpi, hpi1⟩ := shelahPref_partition hI0 hP hm hpos
      rcases lt_trichotomy i j with hij | rfl | hij
      · by_cases h1 : pos < seqAt N A i
        · exact ⟨0, exp2_pos _, (hev pos 0).mpr (Or.inl ⟨i, hij, hpi, hpi1, Or.inl ⟨h1, rfl⟩⟩)⟩
        · by_cases h2 : pos < seqAt N D i
          · exact ⟨seqAt W q i, seqAt_lt hI0 _ _ _, (hev pos _).mpr
              (Or.inl ⟨i, hij, hpi, hpi1, Or.inr (Or.inl ⟨not_lt.mp h1, h2, rfl⟩)⟩)⟩
          · exact ⟨k + 1, hkW, (hev pos _).mpr
              (Or.inl ⟨i, hij, hpi, hpi1, Or.inr (Or.inr ⟨not_lt.mp h2, rfl⟩)⟩)⟩
      · by_cases h1 : pos < t
        · exact ⟨0, exp2_pos _,
            (hev pos 0).mpr (Or.inr (Or.inl ⟨him, hpi, hpi1, Or.inl ⟨h1, rfl⟩⟩))⟩
        · exact ⟨k + 1, hkW,
            (hev pos _).mpr (Or.inr (Or.inl ⟨him, hpi, hpi1, Or.inr ⟨not_lt.mp h1, rfl⟩⟩))⟩
      · obtain ⟨s, hs⟩ := exists_add_of_le
          (le_trans (shelahPref_mono hI0 hP (add_one_le_iff.mpr hij) (le_of_lt him)) hpi)
        have hsN : s < N := lt_of_le_of_lt (by rw [hs]; exact le_add_self) hpos
        exact ⟨seqAt W q (j + s), seqAt_lt hI0 _ _ _,
          (hev pos _).mpr (Or.inr (Or.inr ⟨lt_trans hij him, s, hsN, hs.symm, rfl⟩))⟩
  exact ⟨w, hw, fun pos hpos ↦ (hev pos _).mp (hwsat pos hpos)⟩

private theorem isShelahWord_unique {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {k r W m N P j A D q t w₁ w₂ : M}
    (hP : IsShelahPref k r m N P) (hj : j ≤ m) (hAD : ∀ i < j, seqAt N A i ≤ seqAt N D i)
    (h₁ : IsShelahWord k W m N P j A D q t w₁) (h₂ : IsShelahWord k W m N P j A D q t w₂) :
    w₁ = w₂ :=
  eq_of_seqAt_eq hI0 h₁.1 h₂.1 fun pos hpos ↦
    shelahDigit_unique hI0 hP hj hAD (h₁.2 pos hpos) (h₂.2 pos hpos)

end ShelahPrefixAndWords

@[expose] public section

section ShelahInduction

private theorem shelahWord_block_cases {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {k r W m N P A D vals w j pos : M}
    (hP : IsShelahPref k r m N P) (hAD : ∀ i < m, seqAt N A i ≤ seqAt N D i)
    (hw : IsShelahWord k W m N P m A D vals 0 w) (hj : j < m) (hpos : pos < N)
    (hpj : seqAt N P j ≤ pos) (hpj1 : pos < seqAt N P (j + 1)) :
    (pos < seqAt N A j → seqAt W w pos = 0) ∧
    (seqAt N A j ≤ pos → pos < seqAt N D j → seqAt W w pos = seqAt W vals j) ∧
    (seqAt N D j ≤ pos → seqAt W w pos = k + 1) :=
  ⟨fun h ↦ shelahDigit_unique hI0 hP le_rfl hAD (hw.2 pos hpos)
      (Or.inl ⟨j, hj, hpj, hpj1, Or.inl ⟨h, rfl⟩⟩),
   fun h1 h2 ↦ shelahDigit_unique hI0 hP le_rfl hAD (hw.2 pos hpos)
      (Or.inl ⟨j, hj, hpj, hpj1, Or.inr (Or.inl ⟨h1, h2, rfl⟩)⟩),
   fun h ↦ shelahDigit_unique hI0 hP le_rfl hAD (hw.2 pos hpos)
      (Or.inl ⟨j, hj, hpj, hpj1, Or.inr (Or.inr ⟨h, rfl⟩)⟩)⟩

private theorem exists_shelah_intervals {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {k r m N P C : M} (hr : 0 < r) (hm : 0 < m)
    (hP : IsShelahPref k r m N P) :
    ∃ A D : M, A < exp2 (N * m) ∧ D < exp2 (N * m) ∧
      ∀ j < m, seqAt N P j ≤ seqAt N A j ∧ seqAt N A j < seqAt N D j ∧
        seqAt N D j ≤ seqAt N P (j + 1) ∧
        ∀ S : M, seqAt N P (j + 1) + S = N → ∀ q < exp2 ((k + 2) * (j + S)), ∀ w₁ w₂ : M,
          IsShelahWord k (k + 2) m N P j A D q (seqAt N A j) w₁ →
          IsShelahWord k (k + 2) m N P j A D q (seqAt N D j) w₂ →
          modM (seqAt r C w₁) r = modM (seqAt r C w₂) r := by
  let tk2 : L2Term 18 := .add (fv 0) (.add .one .one)
  let σ1 := vec11 (fv 0) tk2 (fv 2) (fv 3) (fv 4) (fv 9) (fv 7) (fv 8) (fv 15) (fv 12) (fv 16)
  let σ2 := vec11 (fv 0) tk2 (fv 2) (fv 3) (fv 4) (fv 9) (fv 7) (fv 8) (fv 15) (fv 13) (fv 17)
  let φ : L2Formula 7 0 :=
    .imp (.le (fv 6) (fv 2)) (bdExLt (.exp2 (.mul (fv 3) (fv 6)))
      (bdExLt (.exp2 (.mul (fv 3) (fv 6))) (bdAllLt (fv 6) (bdExLt (.exp2 (fv 3))
        (bdExLt (.exp2 (fv 3)) (bdExLt (.exp2 (fv 3)) (bdExLt (.exp2 (fv 3))
          (.and (seqAtEqFormula (fv 3) (fv 4) (fv 9) (fv 10))
            (.and (seqAtEqFormula (fv 3) (fv 4) (.add (fv 9) .one) (fv 11))
              (.and (seqAtEqFormula (fv 3) (fv 7) (fv 9) (fv 12))
                (.and (seqAtEqFormula (fv 3) (fv 8) (fv 9) (fv 13))
                  (.and (.le (fv 10) (fv 12)) (.and (.lt (fv 12) (fv 13))
                    (.and (.le (fv 13) (fv 11)) (bdAllLe (fv 3)
                      (.imp (.eq (.add (fv 11) (fv 14)) (fv 3))
                        (bdAllLt (.exp2 (.mul (.add (fv 0) (.add .one .one)) (.add (fv 9) (fv 14))))
                          (bdAllLt (.exp2 (.mul (.add (fv 0) (.add .one .one)) (fv 3)))
                            (bdAllLt (.exp2 (.mul (.add (fv 0) (.add .one .one)) (fv 3)))
                              (.imp (.and (shelahWordFormula.substVars σ1)
                                  (shelahWordFormula.substVars σ2))
                                (bdExLt (fv 1) (.and (colorEqFormula (fv 1) (fv 5) (fv 16) (fv 18))
                                  (colorEqFormula (fv 1) (fv 5) (fv 17)
                                    (fv 18))))))))))))))))))))))))
  have hφ : φ.IsSigma 0 := by
    have hs := @isSigma0_seqAtEqFormula; have hc := @isSigma0_colorEqFormula
    have hw := isSigma0_shelahWordFormula
    exact L2Formula.IsSigma0.imp (.le _ _) (.bdExLt _ (.bdExLt _ (.bdAllLt _ (.bdExLt _ (.bdExLt _
      (.bdExLt _ (.bdExLt _ (.and (hs _ _ _ _) (.and (hs _ _ _ _) (.and (hs _ _ _ _)
        (.and (hs _ _ _ _) (.and (.le _ _) (.and (.lt _ _) (.and (.le _ _) (.bdAllLe _
          (.imp (.eq _ _) (.bdAllLt _ (.bdAllLt _ (.bdAllLt _
            (.imp (.and (hw.substVars _) (hw.substVars _))
              (.bdExLt _ (.and (hc _ _ _ _) (hc _ _ _ _)))))))))))))))))))))))
  let v0 : Fin 6 → M :=
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 k) r) m) N) P) C
  have hev : ∀ s : M, φ.Holds (Fin.snoc v0 s) Fin.elim0 ↔
      (s ≤ m → ∃ A < exp2 (N * s), ∃ D < exp2 (N * s), ∀ j < s,
        seqAt N P j ≤ seqAt N A j ∧ seqAt N A j < seqAt N D j ∧
        seqAt N D j ≤ seqAt N P (j + 1) ∧
        ∀ S : M, seqAt N P (j + 1) + S = N → ∀ q < exp2 ((k + 2) * (j + S)), ∀ w₁ w₂ : M,
          IsShelahWord k (k + 2) m N P j A D q (seqAt N A j) w₁ →
          IsShelahWord k (k + 2) m N P j A D q (seqAt N D j) w₂ →
          modM (seqAt r C w₁) r = modM (seqAt r C w₂) r) := fun s ↦ by
    simp only [φ, holds_imp, holds_le, holds_lt, holds_eq, holds_and, holds_bdExLt, holds_bdAllLt,
      holds_bdAllLe, holds_seqAtEqFormula_iff hI0, holds_substVars, holds_shelahWordFormula_iff hI0,
      holds_colorEqFormula_iff hI0, eval_fv, eval_exp2, eval_mul, eval_add, eval_one,
      one_add_one_eq_two, σ1, σ2, tk2, vec11, v0]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last, hr, true_and]
    refine imp_congr_right fun _ ↦ exists_congr fun A ↦ and_congr_right fun _ ↦
      exists_congr fun D ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦
        imp_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨_, _, _, _, _, _, _, _, hp1, hp2, ha, hd, hle1, hlt, hle2, hall⟩
      rw [← hp1] at hle1; rw [← hp2] at hle2 hall; rw [← ha] at hle1 hlt hall
      rw [← hd] at hlt hle2 hall
      refine ⟨hle1, hlt, hle2, fun S hS q hq w₁ w₂ hw₁ hw₂ ↦ ?_⟩
      obtain ⟨_, _, hc1, hc2⟩ :=
        hall S (by rw [← hS]; exact le_add_self) hS q hq w₁ hw₁.1 w₂ hw₂.1 ⟨hw₁, hw₂⟩
      exact hc1.trans hc2.symm
    · rintro ⟨hle1, hlt, hle2, hall⟩
      exact ⟨_, seqAt_lt hI0 _ _ _, _, seqAt_lt hI0 _ _ _, _, seqAt_lt hI0 _ _ _,
        _, seqAt_lt hI0 _ _ _, rfl, rfl, rfl, rfl, hle1, hlt, hle2,
        fun S _ hS q hq w₁ _ w₂ _ ⟨hw₁, hw₂⟩ ↦
          ⟨modM (seqAt r C w₁) r, modM_lt hI0 hr, rfl, (hall S hS q hq w₁ w₂ hw₁ hw₂).symm⟩⟩
  have hk1lt2 : k + 1 < exp2 (k + 2) :=
    lt_trans (by rw [← one_add_one_eq_two, ← add_assoc]; exact ExpArith.lt_add_one _) (lt_exp2 _)
  have hstep : ∀ s : M, φ.Holds (Fin.snoc v0 s) Fin.elim0 →
      φ.Holds (Fin.snoc v0 (s + 1)) Fin.elim0 := fun s hs ↦ (hev (s + 1)).mpr fun hs1 ↦ by
    have hsm : s < m := add_one_le_iff.mp hs1
    obtain ⟨A, hA, D, hD, hinv⟩ := (hev s).mp hs (le_of_lt hsm)
    have hADs : ∀ i < s, seqAt N A i ≤ seqAt N D i := fun i hi ↦ le_of_lt (hinv i hi).2.1
    obtain ⟨ns, Ss, hns_eq, hSs_eq, hns_def⟩ := hP.2.2.2.2 s hsm
    set U := exp2 ((k + 2) * (s + Ss))
    let σp : Fin 11 → L2Term 15 := vec11 (fv 0) (.add (fv 0) (.add .one .one)) (fv 2) (fv 3)
      (fv 4) (fv 6) (fv 7) (fv 8) (fv 13) (.add (fv 10) (fv 11)) (fv 14)
    let ρp : L2Formula 13 0 :=
      bdAllLt (fv 9) (bdExLt (.exp2 (.mul (.add (fv 0) (.add .one .one)) (fv 3)))
        (.and (shelahWordFormula.substVars σp) (bdExLt (fv 1)
          (.and (colorEqFormula (fv 1) (fv 5) (fv 14) (fv 15))
            (seqAtEqFormula (fv 1) (fv 12) (fv 13) (fv 15))))))
    let vp : Fin 11 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 k) r) m) N) P) C) s) A) D) U) (seqAt N P s)
    have hρev : ∀ t' prof : M, ρp.Holds (Fin.snoc (Fin.snoc vp t') prof) Fin.elim0 ↔
        ∀ q < U, ∃ w : M, IsShelahWord k (k + 2) m N P s A D q (seqAt N P s + t') w ∧
          seqAt r prof q = modM (seqAt r C w) r := fun t' prof ↦ by
      simp only [ρp, holds_bdAllLt, holds_bdExLt, holds_and, holds_substVars,
        holds_shelahWordFormula_iff hI0, holds_seqAtEqFormula_iff hI0, holds_colorEqFormula_iff hI0,
        eval_fv, eval_exp2, eval_mul, eval_add, eval_one, one_add_one_eq_two, σp, vec11, vp]
      simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last, hr, true_and]
      exact forall_congr' fun q ↦ imp_congr_right fun _ ↦
        ⟨fun ⟨w, _, hw, _, _, hcol, hseq⟩ ↦ ⟨w, hw, hseq.trans hcol.symm⟩,
         fun ⟨w, hw, hseq⟩ ↦ ⟨w, hw.1, hw, modM (seqAt r C w) r, modM_lt hI0 hr, rfl, hseq⟩⟩
    have htot : ∀ t' < ns + 1, ∃ prof < ns,
        ρp.Holds (Fin.snoc (Fin.snoc vp t') prof) Fin.elim0 := fun t' _ ↦ by
      let σq : Fin 11 → L2Term 13 := vec11 (fv 0) (.add (fv 0) (.add .one .one)) (fv 2) (fv 3)
        (fv 4) (fv 6) (fv 7) (fv 8) (fv 10) (fv 9) (fv 12)
      let φq : L2Formula 12 0 := bdExLt (.exp2 (.mul (.add (fv 0) (.add .one .one)) (fv 3)))
        (.and (shelahWordFormula.substVars σq) (colorEqFormula (fv 1) (fv 5) (fv 12) (fv 11)))
      let vq : Fin 10 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 k) r) m) N) P) C) s) A) D) (seqAt N P s + t')
      have hqev : ∀ q c : M, φq.Holds (Fin.snoc (Fin.snoc vq q) c) Fin.elim0 ↔
          ∃ w : M, IsShelahWord k (k + 2) m N P s A D q (seqAt N P s + t') w ∧
            modM (seqAt r C w) r = c := fun q c ↦ by
        simp only [φq, holds_bdExLt, holds_and, holds_substVars, holds_shelahWordFormula_iff hI0,
          holds_colorEqFormula_iff hI0, eval_fv, eval_exp2, eval_mul, eval_add, eval_one,
          one_add_one_eq_two, σq, vec11, vq]
        simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last, hr, true_and]
        exact ⟨fun ⟨w, _, hw, h⟩ ↦ ⟨w, hw, h⟩, fun ⟨w, hw, h⟩ ↦ ⟨w, hw.1, hw, h⟩⟩
      obtain ⟨prof, hprof, hpsat⟩ := exists_seq_code_of_isigma0 hI0 φq
        (.bdExLt _ (.and (isSigma0_shelahWordFormula.substVars _)
          (isSigma0_colorEqFormula _ _ _ _))) vq Fin.elim0 (fun j ↦ Fin.elim0 j) r U fun q _ ↦ by
          obtain ⟨w, hw⟩ := exists_isShelahWord hI0 hP hm hk1lt2 (j := s) (A := A) (D := D)
            (q := q) (t := seqAt N P s + t')
          exact ⟨modM (seqAt r C w) r, lt_trans (modM_lt hI0 hr) (lt_exp2 r),
            (hqev q _).mpr ⟨w, hw, rfl⟩⟩
      refine ⟨prof, hns_def.symm ▸ hprof, (hρev t' prof).mpr fun q hq ↦ ?_⟩
      obtain ⟨w, hw, hcol⟩ := (hqev q _).mp (hpsat q hq); exact ⟨w, hw, hcol.symm⟩
    obtain ⟨t₁, t₂, prof, ht₁₂, ht₂, _, hprof₁, hprof₂⟩ :=
      pigeonhole_sigma0_of_isigma0 hI0 ρp
        (.bdAllLt _ (.bdExLt _ (.and (isSigma0_shelahWordFormula.substVars _)
          (.bdExLt _ (.and (isSigma0_colorEqFormula _ _ _ _) (isSigma0_seqAtEqFormula _ _ _ _))))))
        vp Fin.elim0 (fun j ↦ Fin.elim0 j) ns htot
    set as := seqAt N P s + t₁; set ds := seqAt N P s + t₂
    have has_lt_ds : as < ds := add_lt_add_right ht₁₂ _
    have hds_le : ds ≤ seqAt N P (s + 1) := hns_eq ▸ add_le_add_right (lt_add_one_iff.mp ht₂) _
    have hds_ltN : ds < exp2 N :=
      lt_of_le_of_lt (le_trans hds_le (shelahPref_le_N hI0 hP hs1)) (lt_exp2 N)
    obtain ⟨hA', hA'_at, hA'_old⟩ := seqAt_append hI0 hA (lt_trans has_lt_ds hds_ltN)
    obtain ⟨hD', hD'_at, hD'_old⟩ := seqAt_append hI0 hD hds_ltN
    set A' := A + exp2 (N * s) * as; set D' := D + exp2 (N * s) * ds
    have hSW_congr : ∀ {j q t w}, j ≤ s →
        (IsShelahWord k (k + 2) m N P j A' D' q t w ↔
          IsShelahWord k (k + 2) m N P j A D q t w) := fun hjs ↦
      and_congr_right fun _ ↦ forall_congr' fun pos ↦ imp_congr_right fun _ ↦
        or_congr (exists_congr fun i ↦ and_congr_right fun hij ↦ by
          rw [hA'_old i (lt_of_lt_of_le hij hjs), hD'_old i (lt_of_lt_of_le hij hjs)]) Iff.rfl
    refine ⟨A', hA', D', hD', fun j hj ↦ ?_⟩
    rcases lt_or_eq_of_le (lt_add_one_iff.mp hj) with hjs | rfl
    · rw [hA'_old j hjs, hD'_old j hjs]
      obtain ⟨h1, h2, h3, hcol⟩ := hinv j hjs
      exact ⟨h1, h2, h3, fun S hS q hq w₁ w₂ hw₁ hw₂ ↦ hcol S hS q hq w₁ w₂
        ((hSW_congr (le_of_lt hjs)).mp hw₁) ((hSW_congr (le_of_lt hjs)).mp hw₂)⟩
    · rw [hA'_at, hD'_at]
      refine ⟨le_self_add, has_lt_ds, hds_le, fun S hS q hq w₁ w₂ hw₁ hw₂ ↦ ?_⟩
      have hSeq : S = Ss := add_left_cancel' (hS.trans hSs_eq.symm); subst hSeq
      obtain ⟨w₁', hw₁', hq₁⟩ := (hρev t₁ prof).mp hprof₁ q hq
      obtain ⟨w₂', hw₂', hq₂⟩ := (hρev t₂ prof).mp hprof₂ q hq
      rw [isShelahWord_unique hI0 hP (le_of_lt hsm) hADs ((hSW_congr le_rfl).mp hw₁) hw₁',
        isShelahWord_unique hI0 hP (le_of_lt hsm) hADs ((hSW_congr le_rfl).mp hw₂) hw₂',
        ← hq₁, ← hq₂]
  obtain ⟨A, hA, D, hD, hinv⟩ := (hev m).mp (hI0 φ hφ v0 Fin.elim0 (fun j ↦ Fin.elim0 j)
    ((hev 0).mpr fun _ ↦ ⟨0, exp2_pos _, 0, exp2_pos _, fun _ h ↦ absurd h (not_lt_of_ge zero_le)⟩)
    hstep m) le_rfl
  exact ⟨A, D, hA, hD, hinv⟩

private theorem isHJDim_succ_of_isHJDim {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (hI1 : ModelsISigma 1 M 𝒮) {k r m : M}
    (hr : 0 < r) (hmHJ : IsHJDim k r m) : ∃ N : M, IsHJDim (k + 1) r N := by
  have hm : 0 < m := isHJDim_pos_dim hmHJ
  obtain ⟨N, P, hP⟩ := exists_shelah_prefix_sums hI0 hI1 (k := k) (r := r) hm
  refine ⟨N, fun C _ ↦ ?_⟩
  obtain ⟨A, D, _, _, hAD_prop⟩ := exists_shelah_intervals hI0 hr hm hP
  have hAD_le : ∀ j < m, seqAt N A j ≤ seqAt N D j := fun j hj ↦ le_of_lt (hAD_prop j hj).2.1
  have hk12 : k + 1 < k + 2 := by rw [show k + 2 = k + 1 + 1 by ring]; exact ExpArith.lt_add_one _
  have hk23 : k + 2 < k + 3 := by rw [show k + 3 = k + 2 + 1 by ring]; exact ExpArith.lt_add_one _
  have hk1lt2 : k + 1 < exp2 (k + 2) := lt_trans hk12 (lt_exp2 _)
  have hk1lt3 : k + 1 < exp2 (k + 3) := lt_trans hk12 (lt_trans hk23 (lt_exp2 _))
  have hex_shift : ∀ {K₁ K₂ src : M}, K₁ < K₂ →
      ∃ dst < exp2 (K₂ * m), ∀ j < m, seqAt K₂ dst j = seqAt K₁ src j + 1 :=
    fun {K₁ K₂ src} hK12 ↦ by
      let ψ : L2Formula 4 0 := bdExLt (.exp2 (fv 0))
        (.and (seqAtEqFormula (fv 0) (fv 1) (fv 2) (fv 4)) (.eq (fv 3) (.add (fv 4) .one)))
      let wv : Fin 2 → M := Fin.snoc (Fin.snoc Fin.elim0 K₁) src
      have hψev : ∀ j val : M, ψ.Holds (Fin.snoc (Fin.snoc wv j) val) Fin.elim0 ↔
          val = seqAt K₁ src j + 1 := fun j val ↦ by
        simp only [ψ, holds_bdExLt, holds_and, holds_seqAtEqFormula_iff hI0, holds_eq, eval_fv,
          eval_exp2, eval_add, eval_one, wv]
        simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
        exact ⟨fun ⟨_, _, hu, h⟩ ↦ by rwa [← hu] at h, fun h ↦ ⟨_, seqAt_lt hI0 _ _ _, rfl, h⟩⟩
      obtain ⟨dst, hdst, hsat⟩ := exists_seq_code_of_isigma0 hI0 ψ
        (.bdExLt _ (.and (isSigma0_seqAtEqFormula _ _ _ _) (.eq _ _))) wv Fin.elim0
        (fun j ↦ Fin.elim0 j) K₂ m fun j _ ↦ ⟨seqAt K₁ src j + 1,
          lt_of_le_of_lt (add_one_le_iff.mpr (seqAt_lt hI0 K₁ src j)) (exp2_strictMono hK12),
          (hψev j _).mpr rfl⟩
      exact ⟨dst, hdst, fun j hj ↦ (hψev j _).mp (hsat j hj)⟩
  let σb : Fin 11 → L2Term 12 := vec11 (fv 0) (.add (fv 0) (.add .one .one)) (fv 4) (fv 2)
    (fv 3) (fv 4) (fv 5) (fv 6) (fv 10) .zero (fv 11)
  let φC : L2Formula 10 0 := bdExLt (.exp2 (.mul (.add (fv 0) (.add .one .one)) (fv 4)))
    (.and (bdAllLt (fv 4) (bdExLt (.exp2 (.add (fv 0) .one))
        (.and (seqAtEqFormula (.add (fv 0) .one) (fv 8) (fv 11) (fv 12))
          (seqAtEqFormula (.add (fv 0) (.add .one .one)) (fv 10) (fv 11) (.add (fv 12) .one)))))
      (bdExLt (.exp2 (.mul (.add (fv 0) (.add .one .one)) (fv 2)))
        (.and (shelahWordFormula.substVars σb) (colorEqFormula (fv 1) (fv 7) (fv 11) (fv 9)))))
  let vC : Fin 8 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
    (Fin.snoc (Fin.snoc Fin.elim0 k) r) N) P) m) A) D) C
  have hCev : ∀ y c : M, φC.Holds (Fin.snoc (Fin.snoc vC y) c) Fin.elim0 ↔
      ∃ vals < exp2 ((k + 2) * m), (∀ j < m, seqAt (k + 2) vals j = seqAt (k + 1) y j + 1) ∧
        ∃ w : M, IsShelahWord k (k + 2) m N P m A D vals 0 w ∧
          modM (seqAt r C w) r = c := fun y c ↦ by
    simp only [φC, holds_bdExLt, holds_bdAllLt, holds_and, holds_seqAtEqFormula_iff hI0,
      holds_substVars, holds_shelahWordFormula_iff hI0, holds_colorEqFormula_iff hI0, eval_fv,
      eval_exp2, eval_mul, eval_add, eval_one, eval_zero, one_add_one_eq_two, σb, vec11, vC]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last, hr, true_and]
    exact exists_congr fun vals ↦ and_congr_right fun _ ↦ and_congr
      (forall_congr' fun j ↦ imp_congr_right fun _ ↦
        ⟨fun ⟨_, _, hu, hnext⟩ ↦ by rwa [← hu] at hnext,
         fun hnext ↦ ⟨_, seqAt_lt hI0 _ _ _, rfl, hnext⟩⟩)
      ⟨fun ⟨w, _, hw, h⟩ ↦ ⟨w, hw, h⟩, fun ⟨w, hw, h⟩ ↦ ⟨w, hw.1, hw, h⟩⟩
  obtain ⟨C', hC', hC'sat⟩ := exists_seq_code_of_isigma0 hI0 φC
    (.bdExLt _ (.and (.bdAllLt _ (.bdExLt _
      (.and (isSigma0_seqAtEqFormula _ _ _ _) (isSigma0_seqAtEqFormula _ _ _ _))))
      (.bdExLt _ (.and (isSigma0_shelahWordFormula.substVars _)
        (isSigma0_colorEqFormula _ _ _ _)))))
    vC Fin.elim0 (fun j ↦ Fin.elim0 j) r (exp2 ((k + 1) * m)) fun y _ ↦ by
      obtain ⟨vals, hvals, hvsat⟩ := hex_shift (src := y) hk12
      obtain ⟨w, hw⟩ := exists_isShelahWord hI0 hP hm hk1lt2 (j := m) (A := A) (D := D)
        (q := vals) (t := 0)
      exact ⟨modM (seqAt r C w) r, lt_trans (modM_lt hI0 hr) (lt_exp2 r),
        (hCev y _).mpr ⟨vals, hvals, hvsat, w, hw, rfl⟩⟩
  obtain ⟨ℓ', _, hℓ'_le, ⟨j₀, hj₀, hℓ'_wild⟩, c, hcr, hℓ'_mono⟩ := hmHJ C' hC'
  obtain ⟨valsℓ, _, hvalsℓ⟩ := hex_shift (src := ℓ') hk23
  obtain ⟨ℓ, hℓ⟩ := exists_isShelahWord hI0 hP hm hk1lt3 (j := m) (A := A) (D := D)
    (q := valsℓ) (t := 0)
  have hlift_subst : ∀ {a vals w : M}, IsShelahWord k (k + 2) m N P m A D vals 0 w →
      (∀ j < m, (seqAt (k + 2) ℓ' j ≤ k → seqAt (k + 2) vals j = seqAt (k + 2) ℓ' j + 1) ∧
        (seqAt (k + 2) ℓ' j = k + 1 → seqAt (k + 2) vals j = a)) →
      IsLineSubst (k + 1) N ℓ a w := fun {a vals w} hw hvs ↦ by
    refine ⟨by simpa [show (k + 1 + 1 : M) = k + 2 by ring] using hw.1, fun pos hpos ↦ ?_⟩
    obtain ⟨j, hj, hpj, hpj1⟩ := shelahPref_partition hI0 hP hm hpos
    obtain ⟨hl1, hl2, hl3⟩ := shelahWord_block_cases hI0 hP hAD_le hℓ hj hpos hpj hpj1
    obtain ⟨hw1, hw2, hw3⟩ := shelahWord_block_cases hI0 hP hAD_le hw hj hpos hpj hpj1
    rw [show (k + 1 + 2 : M) = k + 3 by ring, show (k + 1 + 1 : M) = k + 2 by ring]
    by_cases hA : pos < seqAt N A j
    · rw [hl1 hA, hw1 hA]
      exact ⟨fun _ ↦ rfl, fun h ↦ absurd h (ne_of_lt (lt_of_le_of_lt zero_le hk12))⟩
    · by_cases hD : pos < seqAt N D j
      · rw [hl2 (not_lt.mp hA) hD, hw2 (not_lt.mp hA) hD, hvalsℓ j hj]
        rcases lt_or_eq_of_le (hℓ'_le j hj) with hlt | heq
        · exact ⟨fun _ ↦ (hvs j hj).1 (lt_add_one_iff.mp hlt),
            fun h ↦ absurd (add_right_cancel' (h.trans (by ring))) (ne_of_lt hlt)⟩
        · rw [heq]; exact ⟨fun h ↦ absurd h (not_le_of_gt
            (by rw [show k + 1 + 1 = k + 2 by ring]; exact hk12)), fun _ ↦ (hvs j hj).2 heq⟩
      · rw [hl3 (not_lt.mp hD), hw3 (not_lt.mp hD)]
        exact ⟨fun _ ↦ rfl, fun h ↦ absurd h (ne_of_lt hk12)⟩
  let σh : Fin 11 → L2Term 13 := vec11 (fv 0) (.add (fv 0) (.add .one .one)) (fv 4) (fv 2)
    (fv 3) (fv 4) (fv 5) (fv 6) (fv 11) .zero (fv 12)
  let φH : L2Formula 11 0 :=
    .imp (.le (fv 10) (fv 4)) (bdExLt (.exp2 (.mul (.add (fv 0) (.add .one .one)) (fv 4)))
      (.and (bdAllLt (fv 4) (bdExLt (.exp2 (.add (fv 0) (.add .one .one)))
          (.and (seqAtEqFormula (.add (fv 0) (.add .one .one)) (fv 8) (fv 12) (fv 13))
            (.and (.imp (.le (fv 13) (fv 0))
                (seqAtEqFormula (.add (fv 0) (.add .one .one)) (fv 11) (fv 12) (.add (fv 13) .one)))
              (.imp (.eq (fv 13) (.add (fv 0) .one))
                (.and (.imp (.lt (fv 12) (fv 10))
                    (seqAtEqFormula (.add (fv 0) (.add .one .one)) (fv 11) (fv 12) .zero))
                  (.imp (.le (fv 10) (fv 12)) (seqAtEqFormula (.add (fv 0) (.add .one .one))
                    (fv 11) (fv 12) (.add (fv 0) .one)))))))))
        (bdExLt (.exp2 (.mul (.add (fv 0) (.add .one .one)) (fv 2)))
          (.and (shelahWordFormula.substVars σh) (colorEqFormula (fv 1) (fv 7) (fv 12) (fv 9))))))
  have hφH : φH.IsSigma 0 := by
    have hs := @isSigma0_seqAtEqFormula; have hc := @isSigma0_colorEqFormula
    exact L2Formula.IsSigma0.imp (.le _ _) (.bdExLt _ (.and (.bdAllLt _ (.bdExLt _
      (.and (hs _ _ _ _) (.and (.imp (.le _ _) (hs _ _ _ _)) (.imp (.eq _ _)
        (.and (.imp (.lt _ _) (hs _ _ _ _)) (.imp (.le _ _) (hs _ _ _ _))))))))
      (.bdExLt _ (.and (isSigma0_shelahWordFormula.substVars _) (hc _ _ _ _)))))
  let vH : Fin 10 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
    (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 k) r) N) P) m) A) D) C) ℓ') c
  have hHev : ∀ t : M, φH.Holds (Fin.snoc vH t) Fin.elim0 ↔
      (t ≤ m → ∃ vals < exp2 ((k + 2) * m),
        (∀ j < m, (seqAt (k + 2) ℓ' j ≤ k → seqAt (k + 2) vals j = seqAt (k + 2) ℓ' j + 1) ∧
          (seqAt (k + 2) ℓ' j = k + 1 →
            (j < t → seqAt (k + 2) vals j = 0) ∧ (t ≤ j → seqAt (k + 2) vals j = k + 1))) ∧
        ∃ w : M, IsShelahWord k (k + 2) m N P m A D vals 0 w ∧
          modM (seqAt r C w) r = c) := fun t ↦ by
    simp only [φH, holds_imp, holds_le, holds_lt, holds_eq, holds_and, holds_bdExLt, holds_bdAllLt,
      holds_seqAtEqFormula_iff hI0, holds_substVars, holds_shelahWordFormula_iff hI0,
      holds_colorEqFormula_iff hI0, eval_fv, eval_exp2, eval_mul, eval_add, eval_one, eval_zero,
      one_add_one_eq_two, σh, vec11, vH]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last, hr, true_and]
    exact imp_congr_right fun _ ↦ exists_congr fun vals ↦ and_congr_right fun _ ↦ and_congr
      (forall_congr' fun j ↦ imp_congr_right fun _ ↦
        ⟨fun ⟨_, _, hd, h1, h2⟩ ↦ by rw [← hd] at h1 h2; exact ⟨h1, h2⟩,
         fun ⟨h1, h2⟩ ↦ ⟨_, seqAt_lt hI0 _ _ _, rfl, h1, h2⟩⟩)
      ⟨fun ⟨w, _, hw, h⟩ ↦ ⟨w, hw, h⟩, fun ⟨w, hw, h⟩ ↦ ⟨w, hw.1, hw, h⟩⟩
  have hpos_word : ∀ a' ≤ k, ∃ vals < exp2 ((k + 2) * m),
      (∀ j < m, (seqAt (k + 2) ℓ' j ≤ k → seqAt (k + 2) vals j = seqAt (k + 2) ℓ' j + 1) ∧
        (seqAt (k + 2) ℓ' j = k + 1 → seqAt (k + 2) vals j = a' + 1)) ∧
      ∃ w : M, IsShelahWord k (k + 2) m N P m A D vals 0 w ∧ modM (seqAt r C w) r = c :=
    fun a' ha' ↦ by
      obtain ⟨y, hy_sub, hy_col⟩ := hℓ'_mono a' ha'
      obtain ⟨vals, hvals, hvsat, w, hw, hwcol⟩ := (hCev y _).mp (hC'sat y hy_sub.1)
      have hlt : seqAt r C' y < r := hwcol ▸ modM_lt hI0 hr
      refine ⟨vals, hvals, fun j hj ↦ by rw [hvsat j hj]; exact
        ⟨fun h ↦ by rw [(hy_sub.2 j hj).1 h], fun h ↦ by rw [(hy_sub.2 j hj).2 h]⟩,
        w, hw, by rw [hwcol, ← modM_eq_self_of_lt hlt]; exact hy_col⟩
  have hHbase : φH.Holds (Fin.snoc vH 0) Fin.elim0 := (hHev 0).mpr fun _ ↦ by
    obtain ⟨vals, hvals, hv, w, hw, hcol⟩ := hpos_word k le_rfl
    exact ⟨vals, hvals, fun j hj ↦ ⟨(hv j hj).1, fun h ↦
      ⟨fun hj0 ↦ absurd hj0 (not_lt_of_ge zero_le), fun _ ↦ (hv j hj).2 h⟩⟩, w, hw, hcol⟩
  have hHstep : ∀ t : M, φH.Holds (Fin.snoc vH t) Fin.elim0 →
      φH.Holds (Fin.snoc vH (t + 1)) Fin.elim0 := fun t ht ↦ (hHev (t + 1)).mpr fun ht1 ↦ by
    have htm : t < m := add_one_le_iff.mp ht1
    obtain ⟨vals, hvals, hvs, w, hw, hwcol⟩ := (hHev t).mp ht (le_of_lt htm)
    rcases lt_or_eq_of_le (hℓ'_le t htm) with hlt | heq
    · refine ⟨vals, hvals, fun j hj ↦ ⟨(hvs j hj).1, fun hwild ↦ ?_⟩, w, hw, hwcol⟩
      have hjt : j ≠ t := fun h ↦ ne_of_lt hlt (h ▸ hwild)
      exact ⟨fun h1 ↦ ((hvs j hj).2 hwild).1 (lt_of_le_of_ne (lt_add_one_iff.mp h1) hjt),
        fun h2 ↦ ((hvs j hj).2 hwild).2 (le_of_lt (add_one_le_iff.mp h2))⟩
    · let ψv : L2Formula 5 0 := (L2Formula.and (.eq (fv 3) (fv 2)) (.eq (fv 4) .zero)).or
        (.and (.not (.eq (fv 3) (fv 2)))
          (seqAtEqFormula (.add (fv 0) (.add .one .one)) (fv 1) (fv 3) (fv 4)))
      let vv : Fin 3 → M := Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 k) vals) t
      have hvev : ∀ j d : M, ψv.Holds (Fin.snoc (Fin.snoc vv j) d) Fin.elim0 ↔
          (j = t ∧ d = 0) ∨ (j ≠ t ∧ seqAt (k + 2) vals j = d) := fun j d ↦ by
        simp only [ψv, holds_or, holds_and, holds_eq, holds_not, holds_seqAtEqFormula_iff hI0,
          eval_fv, eval_add, eval_one, eval_zero, one_add_one_eq_two, vv]
        simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
      obtain ⟨vals', hvals', hv'sat⟩ := exists_seq_code_of_isigma0 hI0 ψv
        ((L2Formula.IsSigma0.and (.eq _ _) (.eq _ _)).or
          (.and (.not (.eq _ _)) (isSigma0_seqAtEqFormula _ _ _ _)))
        vv Fin.elim0 (fun j ↦ Fin.elim0 j) (k + 2) m fun j _ ↦ by
          by_cases hjt : j = t
          · exact ⟨0, exp2_pos _, (hvev j 0).mpr (Or.inl ⟨hjt, rfl⟩)⟩
          · exact ⟨seqAt (k + 2) vals j, seqAt_lt hI0 _ _ _, (hvev j _).mpr (Or.inr ⟨hjt, rfl⟩)⟩
      have hv'_at : seqAt (k + 2) vals' t = 0 :=
        ((hvev t _).mp (hv'sat t htm)).elim (·.2) fun h ↦ absurd rfl h.1
      have hv'_ne : ∀ j < m, j ≠ t → seqAt (k + 2) vals' j = seqAt (k + 2) vals j :=
        fun j hj hne ↦ ((hvev j _).mp (hv'sat j hj)).elim (fun h ↦ absurd h.1 hne) (·.2.symm)
      obtain ⟨w', hw'⟩ := exists_isShelahWord hI0 hP hm hk1lt2 (j := m) (A := A) (D := D)
        (q := vals') (t := 0)
      obtain ⟨_, St, _, hSt, _⟩ := hP.2.2.2.2 t htm
      let ψq : L2Formula 7 0 :=
        (L2Formula.and (.lt (fv 5) (fv 3))
          (seqAtEqFormula (.add (fv 0) (.add .one .one)) (fv 1) (fv 5) (fv 6))).or
        (.and (.le (fv 3) (fv 5)) (bdExLe (fv 5) (.and (.eq (.add (fv 3) (fv 7)) (fv 5))
          (seqAtEqFormula (.add (fv 0) (.add .one .one)) (fv 2) (.add (fv 4) (fv 7)) (fv 6)))))
      let vq : Fin 5 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 k) vals) w)
        t) (seqAt N P (t + 1))
      have hqev : ∀ i d : M, ψq.Holds (Fin.snoc (Fin.snoc vq i) d) Fin.elim0 ↔
          (i < t ∧ seqAt (k + 2) vals i = d) ∨
          (t ≤ i ∧ ∃ s ≤ i, t + s = i ∧ seqAt (k + 2) w (seqAt N P (t + 1) + s) = d) :=
        fun i d ↦ by
          simp only [ψq, holds_or, holds_and, holds_lt, holds_le, holds_bdExLe, holds_eq,
            holds_seqAtEqFormula_iff hI0, eval_fv, eval_add, eval_one, one_add_one_eq_two, vq]
          simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
      obtain ⟨q, hq_lt, hqsat⟩ := exists_seq_code_of_isigma0 hI0 ψq
        ((L2Formula.IsSigma0.and (.lt _ _) (isSigma0_seqAtEqFormula _ _ _ _)).or
          (.and (.le _ _) (.bdExLe _ (.and (.eq _ _) (isSigma0_seqAtEqFormula _ _ _ _)))))
        vq Fin.elim0 (fun j ↦ Fin.elim0 j) (k + 2) (t + St) fun i _ ↦ by
          by_cases hit : i < t
          · exact ⟨seqAt (k + 2) vals i, seqAt_lt hI0 _ _ _, (hqev i _).mpr (Or.inl ⟨hit, rfl⟩)⟩
          · obtain ⟨s, hs⟩ := exists_add_of_le (not_lt.mp hit)
            exact ⟨seqAt (k + 2) w (seqAt N P (t + 1) + s), seqAt_lt hI0 _ _ _, (hqev i _).mpr
              (Or.inr ⟨not_lt.mp hit, s, by rw [hs]; exact le_add_self, hs.symm, rfl⟩)⟩
      have hq_pre : ∀ i < t, seqAt (k + 2) q i = seqAt (k + 2) vals i := fun i hit ↦
        ((hqev i _).mp (hqsat i (lt_of_lt_of_le hit le_self_add))).elim
          (·.2.symm) fun h ↦ absurd hit (not_lt_of_ge h.1)
      have hq_suf : ∀ s < St, seqAt (k + 2) q (t + s) = seqAt (k + 2) w (seqAt N P (t + 1) + s) :=
        fun s hs ↦ ((hqev (t + s) _).mp (hqsat (t + s) (add_lt_add_right hs t))).elim
          (fun h ↦ absurd h.1 (not_lt_of_ge le_self_add))
          fun ⟨_, _, _, hsum, hd⟩ ↦ by rw [add_left_cancel' hsum] at hd; exact hd.symm
      have hsw_build : ∀ {vs u cut : M}, IsShelahWord k (k + 2) m N P m A D vs 0 u →
          (∀ j < t, seqAt (k + 2) vs j = seqAt (k + 2) vals j) →
          (∀ j < m, t < j → seqAt (k + 2) vs j = seqAt (k + 2) vals j) →
          (∀ pos < N, seqAt N P t ≤ pos → pos < seqAt N P (t + 1) →
            (pos < cut ∧ seqAt (k + 2) u pos = 0) ∨ (cut ≤ pos ∧ seqAt (k + 2) u pos = k + 1)) →
          IsShelahWord k (k + 2) m N P t A D q cut u := fun {vs u cut} hu hpre hsuf hact ↦ by
        refine ⟨hu.1, fun pos hpos ↦ ?_⟩
        obtain ⟨j, hj, hpj, hpj1⟩ := shelahPref_partition hI0 hP hm hpos
        obtain ⟨h1, h2, h3⟩ := shelahWord_block_cases hI0 hP hAD_le hu hj hpos hpj hpj1
        rcases lt_trichotomy j t with hjt | rfl | hjt
        · by_cases hA : pos < seqAt N A j
          · exact Or.inl ⟨j, hjt, hpj, hpj1, Or.inl ⟨hA, h1 hA⟩⟩
          · by_cases hD : pos < seqAt N D j
            · exact Or.inl ⟨j, hjt, hpj, hpj1, Or.inr (Or.inl ⟨not_lt.mp hA, hD,
                by rw [hq_pre j hjt, ← hpre j hjt, h2 (not_lt.mp hA) hD]⟩)⟩
            · exact Or.inl ⟨j, hjt, hpj, hpj1, Or.inr (Or.inr ⟨not_lt.mp hD, h3 (not_lt.mp hD)⟩)⟩
        · exact Or.inr (Or.inl ⟨htm, hpj, hpj1, hact pos hpos hpj hpj1⟩)
        · obtain ⟨s, hs⟩ := exists_add_of_le
            (le_trans (shelahPref_mono hI0 hP (add_one_le_iff.mpr hjt) (le_of_lt hj)) hpj)
          have hsSt : s < St := not_le.mp fun hge ↦
            not_lt_of_ge (by rw [← hSt, hs]; exact add_le_add_right hge _) hpos
          have heq_w : seqAt (k + 2) u pos = seqAt (k + 2) w pos := by
            obtain ⟨a2, b2, c2⟩ := shelahWord_block_cases hI0 hP hAD_le hw hj hpos hpj hpj1
            by_cases hA : pos < seqAt N A j
            · rw [h1 hA, a2 hA]
            · by_cases hD : pos < seqAt N D j
              · rw [h2 (not_lt.mp hA) hD, b2 (not_lt.mp hA) hD, hsuf j hj hjt]
              · rw [h3 (not_lt.mp hD), c2 (not_lt.mp hD)]
          exact Or.inr (Or.inr ⟨htm, s, lt_of_le_of_lt (by rw [hs]; exact le_add_self) hpos,
            hs.symm, (hq_suf s hsSt).trans (by rw [← hs, heq_w])⟩)
      have hw_sw := hsw_build hw (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) fun pos hpos hp1 hp2 ↦ by
        obtain ⟨h1, h2, h3⟩ := shelahWord_block_cases hI0 hP hAD_le hw htm hpos hp1 hp2
        by_cases hA : pos < seqAt N A t
        · exact Or.inl ⟨hA, h1 hA⟩
        · by_cases hD : pos < seqAt N D t
          · exact Or.inr ⟨not_lt.mp hA, (h2 (not_lt.mp hA) hD).trans (((hvs t htm).2 heq).2 le_rfl)⟩
          · exact Or.inr ⟨not_lt.mp hA, h3 (not_lt.mp hD)⟩
      have hw'_sw := hsw_build hw' (fun j hj ↦ hv'_ne j (lt_trans hj htm) (ne_of_lt hj))
        (fun j hj htj ↦ hv'_ne j hj (ne_of_gt htj)) fun pos hpos hp1 hp2 ↦ by
        obtain ⟨h1, h2, h3⟩ := shelahWord_block_cases hI0 hP hAD_le hw' htm hpos hp1 hp2
        by_cases hD : pos < seqAt N D t
        · by_cases hA : pos < seqAt N A t
          · exact Or.inl ⟨hD, h1 hA⟩
          · exact Or.inl ⟨hD, (h2 (not_lt.mp hA) hD).trans hv'_at⟩
        · exact Or.inr ⟨not_lt.mp hD, h3 (not_lt.mp hD)⟩
      have hcol' : modM (seqAt r C w') r = c :=
        ((hAD_prop t htm).2.2.2 St hSt q hq_lt w w' hw_sw hw'_sw).symm.trans hwcol
      refine ⟨vals', hvals', fun j hj ↦ ?_, w', hw', hcol'⟩
      by_cases hjt : j = t
      · subst j; exact ⟨fun hle ↦ absurd (heq ▸ hle) (not_le_of_gt (ExpArith.lt_add_one k)),
          fun _ ↦ ⟨fun _ ↦ hv'_at, fun h ↦ absurd h (not_le_of_gt (ExpArith.lt_add_one t))⟩⟩
      · rw [hv'_ne j hj hjt]
        exact ⟨(hvs j hj).1, fun hwild ↦
          ⟨fun h1 ↦ ((hvs j hj).2 hwild).1 (lt_of_le_of_ne (lt_add_one_iff.mp h1) hjt),
           fun h2 ↦ ((hvs j hj).2 hwild).2 (le_of_lt (add_one_le_iff.mp h2))⟩⟩
  obtain ⟨vals0, _, hvals0, w0, hw0, hw0_col⟩ :=
    (hHev m).mp (hI0 φH hφH vH Fin.elim0 (fun j ↦ Fin.elim0 j) hHbase hHstep m) le_rfl
  have hk12eq : (k + 1 + 1 : M) = k + 2 := by ring
  have hk13eq : (k + 1 + 2 : M) = k + 3 := by ring
  refine ⟨ℓ, hk13eq.symm ▸ hℓ.1, fun pos hpos ↦ ?_, ?_, c, hcr, fun a ha ↦ ?_⟩
  · rw [hk13eq, hk12eq]
    obtain ⟨j, hj, hpj, hpj1⟩ := shelahPref_partition hI0 hP hm hpos
    obtain ⟨h1, h2, h3⟩ := shelahWord_block_cases hI0 hP hAD_le hℓ hj hpos hpj hpj1
    by_cases hA : pos < seqAt N A j
    · rw [h1 hA]; exact zero_le
    · by_cases hD : pos < seqAt N D j
      · rw [h2 (not_lt.mp hA) hD, hvalsℓ j hj]
        simpa [add_assoc, one_add_one_eq_two] using add_le_add_left (hℓ'_le j hj) 1
      · rw [h3 (not_lt.mp hD)]; exact le_of_lt hk12
  · obtain ⟨hp1, had, hd2, _⟩ := hAD_prop j₀ hj₀
    have hlt2 : seqAt N A j₀ < seqAt N P (j₀ + 1) := lt_of_lt_of_le had hd2
    have haN : seqAt N A j₀ < N :=
      lt_of_lt_of_le hlt2 (shelahPref_le_N hI0 hP (add_one_le_iff.mpr hj₀))
    refine ⟨seqAt N A j₀, haN, ?_⟩
    rw [hk13eq, hk12eq, (shelahWord_block_cases hI0 hP hAD_le hℓ hj₀ haN hp1 hlt2).2.1 le_rfl had,
      hvalsℓ j₀ hj₀, hℓ'_wild]; ring
  · rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with ha0 | hapos
    · subst ha0; exact ⟨w0,
        hlift_subst hw0 fun j hj ↦ ⟨(hvals0 j hj).1, fun h ↦ ((hvals0 j hj).2 h).1 hj⟩, hw0_col⟩
    · obtain ⟨a', ha'eq⟩ :=
        exists_add_of_le (show (1 : M) ≤ a by simpa using add_one_le_iff.mpr hapos)
      have ha_eq : a' + 1 = a := by rw [add_comm, ← ha'eq]
      have ha' : a' ≤ k := lt_add_one_iff.mp (add_one_le_iff.mp (by rwa [ha_eq]))
      obtain ⟨vals, _, hv, w, hw, hcol⟩ := hpos_word a' ha'
      exact ⟨w, ha_eq ▸ hlift_subst hw hv, hcol⟩

/-- Shelah's single-induction Hales--Jewett theorem inside any model $(M, \mathcal{S})$ of
$\mathsf{I}\Sigma^0_0 + \mathsf{I}\Sigma^0_1$: for every positive internal color count $r > 0$ and
every internal alphabet parameter $k \in M$, there exists an internal dimension $N \in M$
satisfying `IsHJDim k r N`. -/
theorem ModelsISigma.exists_isHJDim {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (hI1 : ModelsISigma 1 M 𝒮) {r : M} (hr : 0 < r) :
    ∀ k : M, ∃ N : M, IsHJDim k r N := fun k ↦ by
  let φ : L2Formula 2 0 := isHJDimFormula.ex
  let v0 : Fin 1 → M := Fin.snoc Fin.elim0 r
  have hev : ∀ k : M, φ.Holds (Fin.snoc v0 k) Fin.elim0 ↔ ∃ N : M, IsHJDim k r N := fun k ↦ by
    simp only [φ, holds_ex, v0, holds_isHJDimFormula_iff hI0 hr]
  exact (hev k).mp (hI1 φ (L2Formula.IsSigma.ex_isSigma0 isSigma0_isHJDimFormula) v0 Fin.elim0
    (fun j ↦ Fin.elim0 j) ((hev 0).mpr ⟨1, isHJDim_zero_one hI0 hr⟩)
    (fun t ht ↦ (hev (t + 1)).mpr (by
      obtain ⟨m, hm⟩ := (hev t).mp ht; exact isHJDim_succ_of_isHJDim hI0 hI1 hr hm)) k)

end ShelahInduction

section VanDerWaerden

private def IsCoordSum {M : Type*} [ExpArith M] (K N w s : M) : Prop :=
  ∃ c < exp2 ((N + K) * (N + 1)), seqAt (N + K) c 0 = 0 ∧ seqAt (N + K) c N = s ∧
    ∀ i < N, seqAt (N + K) c (i + 1) = seqAt (N + K) c i + seqAt K w i

private def coordSumFormula {m p : ℕ} (tK tN tw ts : L2Term m) : L2Formula m p :=
  let tB : L2Term m := .add tN tK
  bdExLt (.exp2 (.mul tB (.add tN .one)))
    (.and (seqAtEqFormula tB.lift (fv m) .zero .zero)
      (.and (seqAtEqFormula tB.lift (fv m) tN.lift ts.lift)
        (bdAllLt tN.lift (bdExLt (.exp2 tB.lift.lift) (bdExLt (.exp2 tK.lift.lift.lift)
          (.and (seqAtEqFormula tB.lift.lift.lift.lift (fv m) (fv (m + 1)) (fv (m + 2)))
            (.and (seqAtEqFormula tK.lift.lift.lift.lift tw.lift.lift.lift.lift
                (fv (m + 1)) (fv (m + 3)))
              (seqAtEqFormula tB.lift.lift.lift.lift (fv m) (.add (fv (m + 1)) .one)
                (.add (fv (m + 2)) (fv (m + 3)))))))))))

private theorem isSigma0_coordSumFormula {m p : ℕ} (tK tN tw ts : L2Term m) :
    (coordSumFormula (p := p) tK tN tw ts).IsSigma0 := by
  have hs := @isSigma0_seqAtEqFormula
  exact .bdExLt _ (.and (hs _ _ _ _) (.and (hs _ _ _ _) (.bdAllLt _ (.bdExLt _ (.bdExLt _
    (.and (hs _ _ _ _) (.and (hs _ _ _ _) (hs _ _ _ _))))))))

private theorem holds_coordSumFormula_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {m p : ℕ} (tK tN tw ts : L2Term m) (v : Fin m → M)
    (S : Fin p → Set M) :
    (coordSumFormula tK tN tw ts).Holds v S ↔
      IsCoordSum (tK.eval v) (tN.eval v) (tw.eval v) (ts.eval v) := by
  simp only [coordSumFormula, IsCoordSum, holds_bdExLt, holds_bdAllLt, holds_and,
    holds_seqAtEqFormula_iff hI0, eval_fv, eval_exp2, eval_mul, eval_add, eval_one, eval_zero,
    eval_lift]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun i ↦ imp_congr_right fun _ ↦
      ⟨fun ⟨_, _, _, _, h1, h2, h3⟩ ↦ by rwa [← h1, ← h2] at h3,
       fun h3 ↦ ⟨_, seqAt_lt hI0 _ _ _, _, seqAt_lt hI0 _ _ _, rfl, rfl, h3⟩⟩

private theorem exists_isCoordSum {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (K N w : M) : ∃ s < exp2 (N + K), IsCoordSum K N w s := by
  let tB : L2Term 4 := .add (fv 1) (fv 0)
  let φ : L2Formula 4 0 := .imp (.le (fv 3) (fv 1)) (bdExLt (.exp2 (.mul tB (.add (fv 3) .one)))
    (.and (seqAtEqFormula tB.lift (fv 4) .zero .zero)
      (.and (bdExLt (.exp2 tB.lift) (.and (seqAtEqFormula tB.lift.lift (fv 4) (fv 3) (fv 5))
          (.le (fv 5) (.mul (fv 3) (.exp2 (fv 0))))))
        (bdAllLt (fv 3) (bdExLt (.exp2 tB.lift.lift) (bdExLt (.exp2 (fv 0))
          (.and (seqAtEqFormula tB.lift.lift.lift.lift (fv 4) (fv 5) (fv 6))
            (.and (seqAtEqFormula (fv 0) (fv 2) (fv 5) (fv 7))
              (seqAtEqFormula tB.lift.lift.lift.lift (fv 4) (.add (fv 5) .one)
                (.add (fv 6) (fv 7)))))))))))
  have hφ : φ.IsSigma 0 := by
    have hs := @isSigma0_seqAtEqFormula
    exact L2Formula.IsSigma0.imp (.le _ _) (.bdExLt _ (.and (hs _ _ _ _) (.and (.bdExLt _
      (.and (hs _ _ _ _) (.le _ _))) (.bdAllLt _ (.bdExLt _ (.bdExLt _ (.and (hs _ _ _ _)
        (.and (hs _ _ _ _) (hs _ _ _ _)))))))))
  let v0 : Fin 3 → M := Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 K) N) w
  have hev : ∀ t : M, φ.Holds (Fin.snoc v0 t) Fin.elim0 ↔
      (t ≤ N → ∃ c < exp2 ((N + K) * (t + 1)), seqAt (N + K) c 0 = 0 ∧
        seqAt (N + K) c t ≤ t * exp2 K ∧
        ∀ i < t, seqAt (N + K) c (i + 1) = seqAt (N + K) c i + seqAt K w i) := fun t ↦ by
    simp only [φ, tB, holds_imp, holds_le, holds_bdExLt, holds_bdAllLt, holds_and,
      holds_seqAtEqFormula_iff hI0, eval_fv, eval_exp2, eval_mul, eval_add, eval_one, eval_zero,
      eval_lift, v0]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    refine imp_congr_right fun _ ↦ exists_congr fun c ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr
        ⟨fun ⟨_, _, h1, hle⟩ ↦ h1 ▸ hle, fun hle ↦ ⟨_, seqAt_lt hI0 _ _ _, rfl, hle⟩⟩
        (forall_congr' fun i ↦ imp_congr_right fun _ ↦
          ⟨fun ⟨_, _, _, _, h1, h2, h3⟩ ↦ by rwa [← h1, ← h2] at h3,
           fun h3 ↦ ⟨_, seqAt_lt hI0 _ _ _, _, seqAt_lt hI0 _ _ _, rfl, rfl, h3⟩⟩)
  obtain ⟨c, hc, hc0, _, hcs⟩ := (hev N).mp (hI0 φ hφ v0 Fin.elim0 (fun j ↦ Fin.elim0 j)
    ((hev 0).mpr fun _ ↦ ⟨0, exp2_pos _, seqAt_zero _ _, by rw [seqAt_zero, zero_mul],
      fun i hi ↦ absurd hi (not_lt_of_ge zero_le)⟩)
    (fun t ht ↦ (hev (t + 1)).mpr fun ht1 ↦ by
      have htN : t < N := add_one_le_iff.mp ht1
      obtain ⟨c, hc, hc0, hct, hcs⟩ := (hev t).mp ht (le_of_lt htN)
      set snext := seqAt (N + K) c t + seqAt K w t
      have hsn_le : snext ≤ (t + 1) * exp2 K := by
        rw [add_mul, one_mul]; exact add_le_add hct (le_of_lt (seqAt_lt hI0 K w t))
      have hsn_lt : snext < exp2 (N + K) := by
        rw [exp2_add]; exact lt_of_le_of_lt
          (le_trans hsn_le (mul_le_mul_of_nonneg_right ht1 zero_le))
          (mul_lt_mul_of_pos_right (lt_exp2 N) (exp2_pos K))
      obtain ⟨hc', hc'_at, hc'_old⟩ := seqAt_append hI0 hc hsn_lt
      refine ⟨c + exp2 ((N + K) * (t + 1)) * snext, hc',
        by rw [hc'_old 0 (lt_of_le_of_lt zero_le (ExpArith.lt_add_one t)), hc0],
        by rwa [hc'_at], fun i hi ↦ ?_⟩
      rcases lt_or_eq_of_le (lt_add_one_iff.mp hi) with hit | rfl
      · rw [hc'_old (i + 1) (add_lt_add_left hit 1),
          hc'_old i (lt_trans hit (ExpArith.lt_add_one t)), hcs i hit]
      · rw [hc'_at, hc'_old i (ExpArith.lt_add_one i)]) N) le_rfl
  exact ⟨seqAt (N + K) c N, seqAt_lt hI0 _ _ _, c, hc, hc0, rfl, hcs⟩

private theorem isCoordSum_lincomb {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {K N B c c₀ c₁ w w₀ w₁ u b : M}
    (hc0 : seqAt B c 0 = 0) (hc₀0 : seqAt B c₀ 0 = 0) (hc₁0 : seqAt B c₁ 0 = 0)
    (hcs : ∀ i < N, seqAt B c (i + 1) = seqAt B c i + seqAt K w i)
    (hc₀s : ∀ i < N, seqAt B c₀ (i + 1) = seqAt B c₀ i + seqAt K w₀ i)
    (hc₁s : ∀ i < N, seqAt B c₁ (i + 1) = seqAt B c₁ i + seqAt K w₁ i)
    (hw : ∀ i < N, seqAt K w i = seqAt K w₀ i + u * seqAt K w₁ i)
    (hb : ∀ i < N, seqAt K w i ≤ b) :
    seqAt B c N = seqAt B c₀ N + u * seqAt B c₁ N ∧ seqAt B c N ≤ b * N := by
  let φ : L2Formula 8 0 := .imp (.le (fv 7) (fv 0)) (bdExLt (.exp2 (fv 1)) (bdExLt (.exp2 (fv 1))
    (bdExLt (.exp2 (fv 1)) (.and (seqAtEqFormula (fv 1) (fv 2) (fv 7) (fv 8))
      (.and (seqAtEqFormula (fv 1) (fv 3) (fv 7) (fv 9))
        (.and (seqAtEqFormula (fv 1) (fv 4) (fv 7) (fv 10))
          (.and (.eq (fv 8) (.add (fv 9) (.mul (fv 5) (fv 10))))
            (.le (fv 8) (.mul (fv 6) (fv 7))))))))))
  have hφ : φ.IsSigma 0 := by
    have hs := @isSigma0_seqAtEqFormula
    exact L2Formula.IsSigma0.imp (.le _ _) (.bdExLt _ (.bdExLt _ (.bdExLt _
      (.and (hs _ _ _ _) (.and (hs _ _ _ _) (.and (hs _ _ _ _) (.and (.eq _ _) (.le _ _))))))))
  let v0 : Fin 7 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
    (Fin.snoc Fin.elim0 N) B) c) c₀) c₁) u) b
  have hev : ∀ t : M, φ.Holds (Fin.snoc v0 t) Fin.elim0 ↔
      (t ≤ N → seqAt B c t = seqAt B c₀ t + u * seqAt B c₁ t ∧ seqAt B c t ≤ b * t) := fun t ↦ by
    simp only [φ, holds_imp, holds_le, holds_bdExLt, holds_and, holds_eq,
      holds_seqAtEqFormula_iff hI0, eval_fv, eval_exp2, eval_add, eval_mul, v0]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    refine imp_congr_right fun _ ↦ ⟨fun ⟨_, _, _, _, _, _, h1, h2, h3, heq, hle⟩ ↦ by
      rw [← h1] at heq hle; rw [← h2, ← h3] at heq; exact ⟨heq, hle⟩,
      fun ⟨heq, hle⟩ ↦ ⟨_, seqAt_lt hI0 _ _ _, _, seqAt_lt hI0 _ _ _, _, seqAt_lt hI0 _ _ _,
        rfl, rfl, rfl, heq, hle⟩⟩
  exact (hev N).mp (hI0 φ hφ v0 Fin.elim0 (fun j ↦ Fin.elim0 j)
    ((hev 0).mpr fun _ ↦ by rw [hc0, hc₀0, hc₁0, mul_zero, add_zero, mul_zero]; exact ⟨rfl, le_rfl⟩)
    (fun t ht ↦ (hev (t + 1)).mpr fun ht1 ↦ by
      have htN : t < N := add_one_le_iff.mp ht1
      obtain ⟨heq, hle⟩ := (hev t).mp ht (le_of_lt htN)
      rw [hcs t htN, hc₀s t htN, hc₁s t htN]
      exact ⟨by rw [heq, hw t htN]; ring,
        by rw [mul_add, mul_one]; exact add_le_add hle (hb t htN)⟩) N) le_rfl

/-- `HasInternalMonoAP r l n C` asserts that the coloring `C : M → M` admits a monochromatic
arithmetic progression of internal length `l` and positive common difference `d > 0` contained
inside `{0, ..., n - 1}` with color `< r`. -/
def HasInternalMonoAP {M : Type*} [ExpArith M] (r l n : M) (C : M → M) : Prop :=
  ∃ c < r, ∃ a d : M, 0 < d ∧ ∀ u < l, a + u * d < n ∧ C (a + u * d) = c

/-- Definitional equality for `HasInternalMonoAP`. -/
theorem hasInternalMonoAP_def {M : Type*} [ExpArith M] (r l n : M) (C : M → M) :
    HasInternalMonoAP r l n C =
      (∃ c < r, ∃ a d : M, 0 < d ∧ ∀ u < l, a + u * d < n ∧ C (a + u * d) = c) := rfl

@[simp, grind =] theorem hasInternalMonoAP_iff {M : Type*} [ExpArith M] {r l n : M} {C : M → M} :
    HasInternalMonoAP r l n C ↔
      ∃ c < r, ∃ a d : M, 0 < d ∧ ∀ u < l, a + u * d < n ∧ C (a + u * d) = c := Iff.rfl

/-- Internal finite van der Waerden theorem for base-$2^K$ coded colorings inside any model
$(M, \mathcal{S})$ of $\mathsf{I}\Sigma^0_0 + \mathsf{I}\Sigma^0_1$. -/
theorem ModelsISigma.exists_internal_vdw_seqAt {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (hI1 : ModelsISigma 1 M 𝒮) {r : M} (hr : 0 < r) :
    ∀ l : M, ∃ n : M, ∀ K code : M, (∀ x < n, seqAt K code x < r) →
      HasInternalMonoAP r l n (seqAt K code) := fun l ↦ by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ l) with rfl | hlpos
  · exact ⟨1, fun _ _ _ ↦ ⟨0, hr, 0, 1, zero_lt_one, fun u hu ↦ absurd hu (not_lt_of_ge zero_le)⟩⟩
  obtain ⟨k, hk_eq⟩ := exists_add_of_le (show (1 : M) ≤ l by simpa using add_one_le_iff.mpr hlpos)
  have hkl : k + 1 = l := by rw [add_comm, ← hk_eq]
  obtain ⟨N, hHJ⟩ := ModelsISigma.exists_isHJDim hI0 hI1 hr k
  refine ⟨k * N + 1, fun K code hcode ↦ ?_⟩
  set n := k * N + 1
  let φC : L2Formula 7 0 := bdExLt (.exp2 (.add (fv 1) (.add (fv 0) .one)))
    (.and (coordSumFormula (.add (fv 0) .one) (fv 1) (fv 5) (fv 7))
      (.or (.and (.lt (fv 7) (fv 2)) (seqAtEqFormula (fv 3) (fv 4) (fv 7) (fv 6)))
        (.and (.le (fv 2) (fv 7)) (.eq (fv 6) .zero))))
  let vC : Fin 5 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 k) N) n) K) code
  have hCev : ∀ w col : M, φC.Holds (Fin.snoc (Fin.snoc vC w) col) Fin.elim0 ↔
      ∃ s < exp2 (N + (k + 1)), IsCoordSum (k + 1) N w s ∧
        ((s < n ∧ seqAt K code s = col) ∨ (n ≤ s ∧ col = 0)) := fun w col ↦ by
    simp only [φC, holds_bdExLt, holds_and, holds_or, holds_lt, holds_le, holds_eq,
      holds_coordSumFormula_iff hI0, holds_seqAtEqFormula_iff hI0, eval_fv, eval_exp2, eval_add,
      eval_one, eval_zero, vC]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  obtain ⟨C, hC, hCsat⟩ := exists_seq_code_of_isigma0 hI0 φC
    (.bdExLt _ (.and (isSigma0_coordSumFormula _ _ _ _)
      (.or (.and (.lt _ _) (isSigma0_seqAtEqFormula _ _ _ _)) (.and (.le _ _) (.eq _ _)))))
    vC Fin.elim0 (fun j ↦ Fin.elim0 j) r (exp2 ((k + 1) * N)) fun w _ ↦ by
      obtain ⟨s, hs_lt, hs⟩ := exists_isCoordSum hI0 (k + 1) N w
      by_cases hsn : s < n
      · exact ⟨seqAt K code s, lt_trans (hcode s hsn) (lt_exp2 r),
          (hCev w _).mpr ⟨s, hs_lt, hs, Or.inl ⟨hsn, rfl⟩⟩⟩
      · exact ⟨0, exp2_pos r, (hCev w 0).mpr ⟨s, hs_lt, hs, Or.inr ⟨not_lt.mp hsn, rfl⟩⟩⟩
  obtain ⟨ℓ, _, hℓ_le, ⟨i₀, hi₀, hℓ_wild⟩, c, hcr, hℓ_mono⟩ := hHJ C hC
  obtain ⟨w₀, hw₀_sub, _⟩ := hℓ_mono 0 zero_le
  have h1lt : (1 : M) < exp2 (k + 1) := lt_of_lt_of_le
    (by rw [exp2_one, ← one_add_one_eq_two]; exact ExpArith.lt_add_one 1) (exp2_mono le_add_self)
  let φw : L2Formula 4 0 := (L2Formula.and
      (seqAtEqFormula (.add (fv 0) (.add .one .one)) (fv 1) (fv 2) (.add (fv 0) .one))
      (.eq (fv 3) .one)).or (.and (.not (seqAtEqFormula (.add (fv 0) (.add .one .one)) (fv 1)
      (fv 2) (.add (fv 0) .one))) (.eq (fv 3) .zero))
  let vw : Fin 2 → M := Fin.snoc (Fin.snoc Fin.elim0 k) ℓ
  have hwev : ∀ i d : M, φw.Holds (Fin.snoc (Fin.snoc vw i) d) Fin.elim0 ↔
      (seqAt (k + 2) ℓ i = k + 1 ∧ d = 1) ∨ (seqAt (k + 2) ℓ i ≠ k + 1 ∧ d = 0) := fun i d ↦ by
    simp only [φw, holds_or, holds_and, holds_not, holds_eq, holds_seqAtEqFormula_iff hI0, eval_fv,
      eval_add, eval_one, eval_zero, one_add_one_eq_two, vw]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  obtain ⟨w_wild, _, hwsat⟩ := exists_seq_code_of_isigma0 hI0 φw
    ((L2Formula.IsSigma0.and (isSigma0_seqAtEqFormula _ _ _ _) (.eq _ _)).or
      (.and (.not (isSigma0_seqAtEqFormula _ _ _ _)) (.eq _ _)))
    vw Fin.elim0 (fun j ↦ Fin.elim0 j) (k + 1) N fun i _ ↦ by
      by_cases h : seqAt (k + 2) ℓ i = k + 1
      · exact ⟨1, h1lt, (hwev i 1).mpr (Or.inl ⟨h, rfl⟩)⟩
      · exact ⟨0, exp2_pos _, (hwev i 0).mpr (Or.inr ⟨h, rfl⟩)⟩
  have hww_eq : ∀ i < N, (seqAt (k + 2) ℓ i = k + 1 → seqAt (k + 1) w_wild i = 1) ∧
      (seqAt (k + 2) ℓ i ≠ k + 1 → seqAt (k + 1) w_wild i = 0) := fun i hi ↦
    ⟨fun h ↦ ((hwev i _).mp (hwsat i hi)).elim (·.2) fun h' ↦ absurd h h'.1,
     fun h ↦ ((hwev i _).mp (hwsat i hi)).elim (fun h' ↦ absurd h'.1 h) (·.2)⟩
  obtain ⟨a, _, ca, _, hca0, hcaN, hcas⟩ := exists_isCoordSum hI0 (k + 1) N w₀
  obtain ⟨d, _, cd, _, hcd0, hcdN, hcds⟩ := exists_isCoordSum hI0 (k + 1) N w_wild
  have hdpos : 0 < d := by
    have hcd_mono : ∀ {i j : M}, i ≤ j → j ≤ N →
        seqAt (N + (k + 1)) cd i ≤ seqAt (N + (k + 1)) cd j :=
      seqAt_mono_of_step hI0 fun t ht ↦ by rw [hcds t ht]; exact le_self_add
    exact lt_of_lt_of_le zero_lt_one (le_trans
      (by rw [hcds i₀ hi₀, (hww_eq i₀ hi₀).1 hℓ_wild]; exact le_add_self)
      (hcdN ▸ hcd_mono (add_one_le_iff.mpr hi₀) le_rfl))
  refine ⟨c, hcr, a, d, hdpos, fun u hu ↦ ?_⟩
  have huk : u ≤ k := lt_add_one_iff.mp (hkl.symm ▸ hu)
  obtain ⟨w, hw_sub, hw_col⟩ := hℓ_mono u huk
  obtain ⟨s, _, cw, _, hcw0, hcwN, hcws⟩ := exists_isCoordSum hI0 (k + 1) N w
  obtain ⟨hseq_s, hs_le⟩ := isCoordSum_lincomb hI0 hcw0 hca0 hcd0 hcws hcas hcds
    (fun i hi ↦ by
      rcases lt_or_eq_of_le (hℓ_le i hi) with hlt | heq
      · rw [(hw_sub.2 i hi).1 (lt_add_one_iff.mp hlt), (hw₀_sub.2 i hi).1 (lt_add_one_iff.mp hlt),
          (hww_eq i hi).2 (ne_of_lt hlt), mul_zero, add_zero]
      · rw [(hw_sub.2 i hi).2 heq, (hw₀_sub.2 i hi).2 heq, (hww_eq i hi).1 heq, zero_add, mul_one])
    (fun i hi ↦ by
      rcases lt_or_eq_of_le (hℓ_le i hi) with hlt | heq
      · rw [(hw_sub.2 i hi).1 (lt_add_one_iff.mp hlt)]; exact lt_add_one_iff.mp hlt
      · rw [(hw_sub.2 i hi).2 heq]; exact huk)
  rw [hcwN, hcaN, hcdN] at hseq_s; rw [hcwN] at hs_le
  have hlt_n : a + u * d < n := hseq_s ▸ lt_add_one_iff.mpr hs_le
  refine ⟨hlt_n, ?_⟩
  obtain ⟨s', _, ⟨cs', _, hcs'0, hcs'N, hcs's⟩, hcase⟩ := (hCev w _).mp (hCsat w hw_sub.1)
  have hs'eq : s' = a + u * d := by
    have huniq := (isCoordSum_lincomb hI0 (c₁ := 0) (w₁ := 0) (u := 0) hcs'0 hcw0 (seqAt_zero _ _)
      hcs's hcws (fun _ _ ↦ by simp [seqAt_zero]) (fun _ _ ↦ by simp)
      (fun _ _ ↦ le_of_lt (seqAt_lt hI0 _ _ _))).1
    rw [hcs'N, hcwN, seqAt_zero, mul_zero, add_zero, hseq_s] at huniq; exact huniq
  subst hs'eq
  exact hcase.elim (fun h ↦ by rw [← modM_eq_self_of_lt (hcode _ hlt_n), h.2]; exact hw_col)
    fun h ↦ absurd hlt_n (not_lt_of_ge h.1)

/-- Internal finite van der Waerden theorem inside every model $(M, \mathcal{S})$ of
$\mathsf{RCA}_0$: for every positive internal color count $r > 0$ and every internal progression
length $\ell \in M$, there exists $n \in M$ such that every coded $r$-coloring $C : M \to M$
admits a monochromatic arithmetic progression of length $\ell$ inside $\{0, \dots, n - 1\}$. -/
theorem ModelsRCA0.exists_internal_vdw {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hRCA : ModelsRCA0 M 𝒮) {r : M} (hr : 0 < r) :
    ∀ l : M, ∃ n : M, ∀ C : M → M, IsCodedFun M 𝒮 C → (∀ x < n, C x < r) →
      HasInternalMonoAP r l n C := fun l ↦ by
  have hI0 : ModelsISigma 0 M 𝒮 := hRCA.1.1
  obtain ⟨n, hn⟩ := ModelsISigma.exists_internal_vdw_seqAt hI0 hRCA.2 hr l
  refine ⟨n, fun C hC hC_lt ↦ ?_⟩
  let G : Set M := {p : M | ∃ x : M, p = mPair x (C x)}
  let φ : L2Formula 2 1 := bdExLe (.add (.mul (.add (fv 0) (fv 1)) (.add (.add (fv 0) (fv 1)) .one))
    (fv 1)) (.and (mPairEqFormula (fv 0) (fv 1) (fv 2)) (.mem ⟨0, by omega⟩ (fv 2)))
  have hev : ∀ x y : M, φ.Holds (Fin.snoc (Fin.snoc Fin.elim0 x) y) (fun _ ↦ G) ↔ C x = y :=
    fun x y ↦ by
      simp only [φ, holds_bdExLe, holds_and, holds_mPairEqFormula_iff hI0, holds_mem, eval_fv,
        eval_add, eval_mul, eval_one]
      simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
      refine ⟨fun ⟨p, _, hp, x', hx'⟩ ↦ ?_, fun hy ↦ ⟨mPair x y, ?_, rfl, x, by rw [hy]⟩⟩
      · exact ((mPair_injective hI0 (hp.trans hx')).1 ▸ (mPair_injective hI0 (hp.trans hx')).2).symm
      · rw [mPair_def]; exact add_le_add_left (divM_le hI0 ExpArith.two_pos) y
  obtain ⟨code, _, hsat⟩ := exists_seq_code_of_isigma0 hI0 φ
    (.bdExLe _ (.and (isSigma0_mPairEqFormula _ _ _) (.mem _ _)))
    Fin.elim0 (fun _ ↦ G) (fun _ ↦ hC) r n fun x hx ↦
      ⟨C x, lt_trans (hC_lt x hx) (lt_exp2 r), (hev x (C x)).mpr rfl⟩
  have hagree : ∀ x < n, seqAt r code x = C x := fun x hx ↦ ((hev x _).mp (hsat x hx)).symm
  obtain ⟨c, hcr, a, d, hd, hAP⟩ := hn r code (fun x hx ↦ by rw [hagree x hx]; exact hC_lt x hx)
  exact ⟨c, hcr, a, d, hd, fun u hu ↦
    ⟨(hAP u hu).1, by rw [← hagree _ (hAP u hu).1]; exact (hAP u hu).2⟩⟩

end VanDerWaerden

section Witnesses

/-- Positive witness for `IsLineSubst` on $\mathbb{N}$. -/
theorem exists_isLineSubst_nat : ∃ k N ℓ a w : ℕ, IsLineSubst k N ℓ a w := by
  obtain ⟨ℓ, _, _, _, _, _, h⟩ := isHJDim_zero_one (modelsISigma_nat 0 Set.univ) Nat.zero_lt_one 0
    (exp2_pos _)
  obtain ⟨w, hw, _⟩ := h 0 le_rfl; exact ⟨0, 1, ℓ, 0, w, hw⟩

/-- Negative witness for `IsLineSubst` on $\mathbb{N}$. -/
theorem exists_not_isLineSubst_nat : ∃ k N ℓ a w : ℕ, ¬ IsLineSubst k N ℓ a w :=
  ⟨0, 0, 0, 0, 1, fun h ↦ by
    have h1 := h.1; rw [mul_zero, exp2_zero] at h1; exact Nat.lt_irrefl 1 h1⟩

/-- Positive witness for `IsHJDim` on $\mathbb{N}$. -/
theorem exists_isHJDim_nat : ∃ k r N : ℕ, IsHJDim k r N :=
  ⟨0, 1, 1, isHJDim_zero_one (modelsISigma_nat 0 Set.univ) Nat.zero_lt_one⟩

/-- Negative witness for `IsHJDim` on $\mathbb{N}$. -/
theorem exists_not_isHJDim_nat : ∃ k r N : ℕ, ¬ IsHJDim k r N :=
  ⟨0, 1, 0, fun h ↦ Nat.lt_irrefl 0 (isHJDim_pos_dim h)⟩

/-- Positive witness for `HasInternalMonoAP` on $\mathbb{N}$. -/
theorem exists_hasInternalMonoAP : ∃ r l n : ℕ, ∃ C : ℕ → ℕ, HasInternalMonoAP r l n C :=
  ⟨1, 1, 1, fun _ ↦ 0, 0, Nat.zero_lt_one, 0, 1, Nat.zero_lt_one,
    fun u hu ↦ by rw [Nat.lt_one_iff.mp hu]; exact ⟨Nat.zero_lt_one, rfl⟩⟩

/-- Negative witness for `HasInternalMonoAP` on $\mathbb{N}$. -/
theorem exists_not_hasInternalMonoAP : ∃ r l n : ℕ, ∃ C : ℕ → ℕ, ¬ HasInternalMonoAP r l n C :=
  ⟨2, 2, 1, fun _ ↦ 0, fun ⟨_, _, a, d, hd, hAP⟩ ↦ by have h1 := (hAP 1 (by omega)).1; omega⟩

end Witnesses
