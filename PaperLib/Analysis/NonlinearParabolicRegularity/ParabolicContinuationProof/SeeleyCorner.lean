module

public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.SeeleyMoments

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Localized Space-Time Half-Space, Initial-Time, and Corner `C^∞` Seeley Extensions

Applies the infinite-order hyperplane Seeley extension (`SeeleyMoments`) together with an exact
multilinear Leibniz cutoff rule to construct localized `C^∞` extensions across spatial
half-spaces, the initial hyperplane `t = 0`, and space-time corners in every dimension `0 < n`.

## Main declarations

* `TauCeti.PDE.exists_contDiffAt_halfSpace_seeley_extension`,
  `TauCeti.PDE.exists_contDiffAt_halfTime_seeley_extension`,
  `TauCeti.PDE.exists_contDiffAt_corner_seeley_extension`.
* Under standard Lean axioms, witness theorems:
  `TauCeti.PDE.exists_contDiffAt_halfSpace_seeley_extension_exp_fin1`,
  `TauCeti.PDE.exists_contDiffAt_halfTime_seeley_extension_exp_fin2`,
  `TauCeti.PDE.exists_contDiffAt_corner_seeley_extension_exp_fin2`.

## Source correspondence

* R. T. Seeley, *Extension of $C^\infty$ functions defined in a half space*,
  Proc. Amer. Math. Soc. 15 (1964), 625–626.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Metric Set Topology
open scoped ContDiff NNReal

/-! ### Section 3: Smooth cutoffs and exact multilinear Leibniz rule -/

section CutoffAndLeibniz

/-- Unbundled bounded bilinear pairing `(E [×p]→L ℝ) × (E [×q]→L ℝ) → (E [×m]→L ℝ)` used to
express the exact `m`-th Fréchet derivative of a product without higher-order `→L[ℝ]`
typeclass diamonds. -/
private structure LeibnizTerm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) where
  p : ℕ
  q : ℕ
  map : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ ×
      ContinuousMultilinearMap ℝ (fun _ : Fin q ↦ E) ℝ →
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ
  isBilin : IsBoundedBilinearMap ℝ map

private def leibnizBase (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : LeibnizTerm E 0 where
  p := 0
  q := 0
  map := fun pq ↦ (continuousMultilinearCurryFin0 ℝ E ℝ).symm (pq.1 ![] * pq.2 ![])
  isBilin :=
    { add_left := fun A₁ A₂ B ↦ by ext v; simp [add_mul]
      smul_left := fun c A B ↦ by ext v; simp [smul_eq_mul]; ring
      add_right := fun A B₁ B₂ ↦ by ext v; simp [mul_add]
      smul_right := fun c A B ↦ by ext v; simp [smul_eq_mul]; ring
      bound := ⟨1, zero_lt_one, fun A B ↦ by
        change ‖(continuousMultilinearCurryFin0 ℝ E ℝ).symm (A ![] * B ![])‖ ≤ 1 * ‖A‖ * ‖B‖
        rw [one_mul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_mul]
        have hA : |A ![]| ≤ ‖A‖ := by
          simpa only [Real.norm_eq_abs, Fin.prod_univ_zero, mul_one] using A.le_opNorm ![]
        have hB : |B ![]| ≤ ‖B‖ := by
          simpa only [Real.norm_eq_abs, Fin.prod_univ_zero, mul_one] using B.le_opNorm ![]
        exact mul_le_mul hA hB (abs_nonneg _) (norm_nonneg A)⟩ }

private def leibnizTermLeft {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (T : LeibnizTerm E m) : LeibnizTerm E (m + 1) where
  p := T.p + 1
  q := T.q
  map := fun pq ↦
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) ℝ).symm
      (ContinuousLinearMap.comp
        { toFun := fun M ↦ T.map (M, pq.2)
          map_add' := fun M₁ M₂ ↦ T.isBilin.add_left M₁ M₂ pq.2
          map_smul' := fun c M ↦ T.isBilin.smul_left c M pq.2
          cont := T.isBilin.continuous_left }
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (T.p + 1) ↦ E) ℝ) pq.1))
  isBilin :=
    { add_left := fun A₁ A₂ C ↦ by rw [map_add, ContinuousLinearMap.comp_add, map_add]
      smul_left := fun c A C ↦ by rw [map_smul, ContinuousLinearMap.comp_smul, map_smul]
      add_right := fun A C₁ C₂ ↦ by
        ext v
        change T.map
            (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (T.p + 1) ↦ E) ℝ) A) (v 0),
              C₁ + C₂) (Fin.tail v) =
          T.map (_, C₁) (Fin.tail v) + T.map (_, C₂) (Fin.tail v)
        rw [T.isBilin.add_right]; rfl
      smul_right := fun c A C ↦ by
        ext v
        change T.map
            (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (T.p + 1) ↦ E) ℝ) A) (v 0),
              c • C) (Fin.tail v) =
          c * T.map (_, C) (Fin.tail v)
        rw [T.isBilin.smul_right]; rfl
      bound := by
        obtain ⟨K, hKpos, hK⟩ := T.isBilin.bound
        refine ⟨K, hKpos, fun A C ↦ ?_⟩
        rw [LinearIsometryEquiv.norm_map]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [LinearIsometryEquiv.norm_map]
        let L : ContinuousMultilinearMap ℝ (fun _ : Fin T.p ↦ E) ℝ →L[ℝ]
            ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ :=
          { toFun := fun M ↦ T.map (M, C)
            map_add' := fun M₁ M₂ ↦ T.isBilin.add_left M₁ M₂ C
            map_smul' := fun c M ↦ T.isBilin.smul_left c M C
            cont := T.isBilin.continuous_left }
        have hCLM : ‖L‖ ≤ K * ‖C‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hKpos.le (norm_nonneg C)) fun M ↦
            (hK M C).trans_eq (by ring)
        exact (mul_le_mul_of_nonneg_right hCLM (norm_nonneg A)).trans_eq (by ring) }

private def leibnizTermRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (T : LeibnizTerm E m) : LeibnizTerm E (m + 1) where
  p := T.p
  q := T.q + 1
  map := fun pq ↦
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) ℝ).symm
      (ContinuousLinearMap.comp
        { toFun := fun N ↦ T.map (pq.1, N)
          map_add' := fun N₁ N₂ ↦ T.isBilin.add_right pq.1 N₁ N₂
          map_smul' := fun c N ↦ T.isBilin.smul_right c pq.1 N
          cont := T.isBilin.continuous_right }
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (T.q + 1) ↦ E) ℝ) pq.2))
  isBilin :=
    { add_left := fun A₁ A₂ C ↦ by
        ext v
        change T.map (A₁ + A₂,
            ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (T.q + 1) ↦ E) ℝ) C) (v 0))
            (Fin.tail v) =
          T.map (A₁, _) (Fin.tail v) + T.map (A₂, _) (Fin.tail v)
        rw [T.isBilin.add_left]; rfl
      smul_left := fun c A C ↦ by
        ext v
        change T.map (c • A,
            ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (T.q + 1) ↦ E) ℝ) C) (v 0))
            (Fin.tail v) =
          c * T.map (A, _) (Fin.tail v)
        rw [T.isBilin.smul_left]; rfl
      add_right := fun A C₁ C₂ ↦ by rw [map_add, ContinuousLinearMap.comp_add, map_add]
      smul_right := fun c A C ↦ by rw [map_smul, ContinuousLinearMap.comp_smul, map_smul]
      bound := by
        obtain ⟨K, hKpos, hK⟩ := T.isBilin.bound
        refine ⟨K, hKpos, fun A C ↦ ?_⟩
        rw [LinearIsometryEquiv.norm_map]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [LinearIsometryEquiv.norm_map]
        let L : ContinuousMultilinearMap ℝ (fun _ : Fin T.q ↦ E) ℝ →L[ℝ]
            ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ :=
          { toFun := fun N ↦ T.map (A, N)
            map_add' := fun N₁ N₂ ↦ T.isBilin.add_right A N₁ N₂
            map_smul' := fun c N ↦ T.isBilin.smul_right c A N
            cont := T.isBilin.continuous_right }
        have hCLM : ‖L‖ ≤ K * ‖A‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hKpos.le (norm_nonneg A)) fun N ↦ hK A N
        exact (mul_le_mul_of_nonneg_right hCLM (norm_nonneg C)).trans_eq (by ring) }

private def leibnizData (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (m : ℕ) → List (LeibnizTerm E m)
  | 0 => [leibnizBase E]
  | m + 1 => (leibnizData E m).map leibnizTermLeft ++ (leibnizData E m).map leibnizTermRight

private def leibnizApply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ)
    (A B : ∀ k : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ :=
  ((leibnizData E m).map fun T ↦ T.map (A T.p, B T.q)).sum

private lemma leibnizApply_zero_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : ∀ k : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ) :
    leibnizApply 0 A B ![] = A 0 ![] * B 0 ![] := by
  simp [leibnizApply, leibnizData, leibnizBase]

private lemma leibnizApply_eq_zero_of_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) {A B : ∀ k : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ}
    (hA : ∀ k, A k = 0) :
    leibnizApply m A B = 0 := by
  simp only [leibnizApply]
  refine List.sum_eq_zero fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨T, _, rfl⟩
  rw [hA T.p, ← zero_smul ℝ (0 : ContinuousMultilinearMap ℝ (fun _ : Fin T.p ↦ E) ℝ),
    T.isBilin.smul_left, zero_smul]

private lemma continuousOn_leibnizApply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (m : ℕ)
    {A B : ∀ k : ℕ, E → ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ}
    (hA : ∀ k, ContinuousOn (A k) S) (hB : ∀ k, ContinuousOn (B k) S) :
    ContinuousOn (fun z ↦ leibnizApply m (fun k ↦ A k z) (fun k ↦ B k z)) S := by
  have hlist : ∀ l : List (LeibnizTerm E m),
      ContinuousOn (fun z ↦ (l.map fun T ↦ T.map (A T.p z, B T.q z)).sum) S := fun l ↦ by
    induction l with
    | nil => simp [continuousOn_const]
    | cons T l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (T.isBilin.continuous.comp_continuousOn ((hA T.p).prodMk (hB T.q))).add ih
  exact hlist (leibnizData E m)

private lemma hasFDerivAt_list_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*}
    (l : List ι) (f : ι → E → F) (f' : ι → E →L[ℝ] F) (z : E)
    (hf : ∀ a ∈ l, HasFDerivAt (f a) (f' a) z) :
    HasFDerivAt (fun w ↦ (l.map (fun a ↦ f a w)).sum) (l.map f').sum z := by
  induction l with
  | nil => simpa using hasFDerivAt_const (0 : F) z
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a List.mem_cons_self).add (ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb))

private def leibnizTermDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (T : LeibnizTerm E m) (χ u : E → ℝ) (z : E) :
    E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ :=
  (T.isBilin.deriv (iteratedFDeriv ℝ T.p χ z, iteratedFDeriv ℝ T.q u z)).comp
    (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (T.p + 1) ↦ E) ℝ)
        (iteratedFDeriv ℝ (T.p + 1) χ z)).prod
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (T.q + 1) ↦ E) ℝ)
        (iteratedFDeriv ℝ (T.q + 1) u z)))

private lemma iteratedFDeriv_mul_eq_leibnizApply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) {χ u : E → ℝ}
    (hχ : ContDiffOn ℝ ∞ χ U) (hu : ContDiffOn ℝ ∞ u U) :
    ∀ (m : ℕ), ∀ z ∈ U,
      iteratedFDeriv ℝ m (fun w ↦ χ w * u w) z =
        leibnizApply m (fun k ↦ iteratedFDeriv ℝ k χ z) (fun k ↦ iteratedFDeriv ℝ k u z) := by
  intro m
  induction m with
  | zero =>
    intro z _; ext v
    rw [show v = ![] from Subsingleton.elim _ _, iteratedFDeriv_zero_apply,
      leibnizApply_zero_eval, iteratedFDeriv_zero_apply, iteratedFDeriv_zero_apply]
  | succ m ih =>
    intro z hz
    have hev : iteratedFDeriv ℝ m (fun w ↦ χ w * u w) =ᶠ[𝓝 z]
        fun w ↦ leibnizApply m (fun k ↦ iteratedFDeriv ℝ k χ w)
          (fun k ↦ iteratedFDeriv ℝ k u w) := by
      filter_upwards [hU.mem_nhds hz] with w hw; exact ih w hw
    have hterm_d : ∀ T ∈ leibnizData E m,
        HasFDerivAt (fun w ↦ T.map (iteratedFDeriv ℝ T.p χ w, iteratedFDeriv ℝ T.q u w))
          (leibnizTermDeriv T χ u z) z := by
      intro T _
      have hdχ := ((hχ.contDiffAt (hU.mem_nhds hz)).differentiableAt_iteratedFDeriv
        (m := T.p) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top T.p))).hasFDerivAt
      have hdu := ((hu.contDiffAt (hU.mem_nhds hz)).differentiableAt_iteratedFDeriv
        (m := T.q) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top T.q))).hasFDerivAt
      rw [fderiv_iteratedFDeriv, Function.comp_apply] at hdχ hdu
      exact (T.isBilin.hasFDerivAt (iteratedFDeriv ℝ T.p χ z, iteratedFDeriv ℝ T.q u z)).comp z
        (hdχ.prodMk hdu)
    have hfd_eq := (hasFDerivAt_list_sum (leibnizData E m)
      (fun T w ↦ T.map (iteratedFDeriv ℝ T.p χ w, iteratedFDeriv ℝ T.q u w))
      (fun T ↦ leibnizTermDeriv T χ u z) z hterm_d).fderiv
    change fderiv ℝ (fun w ↦ leibnizApply m (fun k ↦ iteratedFDeriv ℝ k χ w)
        (fun k ↦ iteratedFDeriv ℝ k u w)) z =
      (List.map (fun T ↦ leibnizTermDeriv T χ u z) (leibnizData E m)).sum at hfd_eq
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hev.fderiv_eq, hfd_eq]
    let eL := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) ℝ).symm
    have hmap_sum : ∀ l : List (LeibnizTerm E m),
        eL (l.map fun T ↦ leibnizTermDeriv T χ u z).sum =
        (l.map fun T ↦ (leibnizTermLeft T).map
          (iteratedFDeriv ℝ (T.p + 1) χ z, iteratedFDeriv ℝ T.q u z)).sum +
        (l.map fun T ↦ (leibnizTermRight T).map
          (iteratedFDeriv ℝ T.p χ z, iteratedFDeriv ℝ (T.q + 1) u z)).sum := by
      intro l
      induction l with
      | nil => simp only [List.map_nil, List.sum_nil, add_zero]; exact map_zero eL
      | cons T l ihl =>
        simp only [List.map_cons, List.sum_cons, map_add, ihl]
        have hstep : eL (leibnizTermDeriv T χ u z) =
            (leibnizTermLeft T).map
              (iteratedFDeriv ℝ (T.p + 1) χ z, iteratedFDeriv ℝ T.q u z) +
            (leibnizTermRight T).map
              (iteratedFDeriv ℝ T.p χ z, iteratedFDeriv ℝ (T.q + 1) u z) := by
          ext v
          change (leibnizTermDeriv T χ u z) (v 0) (Fin.tail v) = _
          simp only [leibnizTermDeriv, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.prod_apply, IsBoundedBilinearMap.deriv_apply,
            add_apply, leibnizTermLeft, leibnizTermRight,
            continuousMultilinearCurryLeftEquiv_symm_apply]
          let cL := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (T.p + 1) ↦ E) ℝ
          let cR := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (T.q + 1) ↦ E) ℝ
          change T.map (iteratedFDeriv ℝ T.p χ z, cR (iteratedFDeriv ℝ (T.q + 1) u z) (v 0))
              (Fin.tail v) +
            T.map (cL (iteratedFDeriv ℝ (T.p + 1) χ z) (v 0), iteratedFDeriv ℝ T.q u z)
              (Fin.tail v) =
            T.map (cL (iteratedFDeriv ℝ (T.p + 1) χ z) (v 0), iteratedFDeriv ℝ T.q u z)
              (Fin.tail v) +
            T.map (iteratedFDeriv ℝ T.p χ z, cR (iteratedFDeriv ℝ (T.q + 1) u z) (v 0))
              (Fin.tail v)
          exact add_comm _ _
        rw [hstep]; abel
    rw [hmap_sum (leibnizData E m)]
    simp only [leibnizApply, leibnizData, List.map_append, List.sum_append, List.map_map]; rfl

private lemma cutoff_leibniz_halfSpace_data {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : E →L[ℝ] ℝ) {W_op W_cl O₁ S_cut : Set E} [DecidablePred (· ∈ O₁)]
    (hW_op : IsOpen W_op) (hO₁ : IsOpen O₁) (hS_cut_closed : IsClosed S_cut)
    (hS_cut_sub : S_cut ⊆ O₁) (hK_comp : IsCompact (S_cut ∩ (W_cl ∩ {z | 0 ≤ ℓ z})))
    {χ u : E → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_zero : ∀ z ∉ S_cut, χ z = 0)
    {D : ∀ m : ℕ, E → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ}
    (hD_cont : ∀ m, ContinuousOn (D m) (O₁ ∩ (W_cl ∩ {z | 0 ≤ ℓ z})))
    (hu_cd : ContDiffOn ℝ ∞ u (O₁ ∩ (W_op ∩ {z | 0 < ℓ z})))
    (hD_eq : ∀ m, ∀ z ∈ O₁ ∩ (W_op ∩ {z | 0 < ℓ z}), D m z = iteratedFDeriv ℝ m u z)
    (hD0 : ∀ z ∈ O₁ ∩ (W_cl ∩ {z | 0 ≤ ℓ z}), D 0 z ![] = u z) :
    let f : E → ℝ := fun z ↦ χ z * u z
    let F : ∀ m : ℕ, E → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ :=
      fun m z ↦ if z ∈ O₁
        then leibnizApply m (fun k ↦ iteratedFDeriv ℝ k χ z) (fun k ↦ D k z) else 0
    (∀ m, ContinuousOn (F m) (W_cl ∩ {z | 0 ≤ ℓ z})) ∧
    (∀ m, ∃ B ≥ 0, ∀ z ∈ W_cl ∩ {z | 0 ≤ ℓ z}, ‖F m z‖ ≤ B) ∧
    ContDiffOn ℝ ∞ f (W_op ∩ {z | 0 < ℓ z}) ∧
    (∀ m, ∀ z ∈ W_op ∩ {z | 0 < ℓ z}, F m z = iteratedFDeriv ℝ m f z) ∧
    (∀ z ∈ W_cl ∩ {z | 0 ≤ ℓ z}, F 0 z ![] = f z) := by
  intro f F
  have hχ_it_zero : ∀ z ∉ S_cut, ∀ k, iteratedFDeriv ℝ k χ z = 0 := fun z hz k ↦ by
    have hev : χ =ᶠ[𝓝 z] (0 : E → ℝ) := by
      filter_upwards [hS_cut_closed.isOpen_compl.mem_nhds hz] with w hw; exact hχ_zero w hw
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero]; rfl
  have hF_zero_out : ∀ m, ∀ z ∉ S_cut, F m z = 0 := fun m z hz ↦ by
    dsimp only [F]; split_ifs
    · exact leibnizApply_eq_zero_of_left m (hχ_it_zero z hz)
    · rfl
  have hF_cont : ∀ m, ContinuousOn (F m) (W_cl ∩ {z | 0 ≤ ℓ z}) := fun m z hz ↦ by
    by_cases hzO : z ∈ O₁
    · have hcont_leib := continuousOn_leibnizApply m
        (fun k ↦ (hχ_cd.continuous_iteratedFDeriv (by simp)).continuousOn) hD_cont
      have hnhds : O₁ ∩ (W_cl ∩ {w | 0 ≤ ℓ w}) ∈ 𝓝[W_cl ∩ {w | 0 ≤ ℓ w}] z := by
        rw [inter_comm O₁]; exact inter_mem_nhdsWithin _ (hO₁.mem_nhds hzO)
      refine ((hcont_leib z ⟨hzO, hz⟩).mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
        ?_ (by simp [F, hzO])
      filter_upwards [hnhds] with w hw; simp [F, hw.1]
    · have hzS : z ∉ S_cut := fun h ↦ hzO (hS_cut_sub h)
      have hnhds : S_cutᶜ ∩ (W_cl ∩ {w | 0 ≤ ℓ w}) ∈ 𝓝[W_cl ∩ {w | 0 ≤ ℓ w}] z := by
        rw [inter_comm S_cutᶜ]
        exact inter_mem_nhdsWithin _ (hS_cut_closed.isOpen_compl.mem_nhds hzS)
      refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (hF_zero_out m z hzS)
      filter_upwards [hnhds] with w hw; exact hF_zero_out m w hw.1
  have hF_bdd : ∀ m, ∃ B ≥ 0, ∀ z ∈ W_cl ∩ {z | 0 ≤ ℓ z}, ‖F m z‖ ≤ B := fun m ↦ by
    obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn ((hF_cont m).mono inter_subset_right)
    refine ⟨max C 0, le_max_right _ _, fun z hz ↦ ?_⟩
    by_cases hzS : z ∈ S_cut
    · exact (hC z ⟨hzS, hz⟩).trans (le_max_left _ _)
    · rw [hF_zero_out m z hzS, norm_zero]; exact le_max_right _ _
  have hopen_pos : IsOpen (W_op ∩ {z | 0 < ℓ z}) :=
    hW_op.inter (isOpen_lt continuous_const ℓ.continuous)
  have hf_cd : ContDiffOn ℝ ∞ f (W_op ∩ {z | 0 < ℓ z}) := fun z hz ↦ by
    by_cases hzO : z ∈ O₁
    · exact (hχ_cd.contDiffAt.mul
        (hu_cd.contDiffAt ((hO₁.inter hopen_pos).mem_nhds ⟨hzO, hz⟩))).contDiffWithinAt
    · have hzS : z ∉ S_cut := fun h ↦ hzO (hS_cut_sub h)
      have hev : f =ᶠ[𝓝 z] (0 : E → ℝ) := by
        filter_upwards [hS_cut_closed.isOpen_compl.mem_nhds hzS] with w hw; simp [f, hχ_zero w hw]
      exact (contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq hev).contDiffWithinAt
  have hF_eq : ∀ m, ∀ z ∈ W_op ∩ {z | 0 < ℓ z}, F m z = iteratedFDeriv ℝ m f z := fun m z hz ↦ by
    by_cases hzO : z ∈ O₁
    · have hmem : z ∈ O₁ ∩ (W_op ∩ {w | 0 < ℓ w}) := ⟨hzO, hz⟩
      have hleib := iteratedFDeriv_mul_eq_leibnizApply (hO₁.inter hopen_pos)
        hχ_cd.contDiffOn hu_cd m z hmem
      change (if z ∈ O₁ then leibnizApply m (fun k ↦ iteratedFDeriv ℝ k χ z) (fun k ↦ D k z)
        else 0) = iteratedFDeriv ℝ m f z
      simp only [hzO, ↓reduceIte]
      rw [hleib]; congr 1; funext k; exact hD_eq k z hmem
    · have hzS : z ∉ S_cut := fun h ↦ hzO (hS_cut_sub h)
      have hev : f =ᶠ[𝓝 z] (0 : E → ℝ) := by
        filter_upwards [hS_cut_closed.isOpen_compl.mem_nhds hzS] with w hw; simp [f, hχ_zero w hw]
      rw [hF_zero_out m z hzS, (hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero]; rfl
  have hF0_eq : ∀ z ∈ W_cl ∩ {z | 0 ≤ ℓ z}, F 0 z ![] = f z := fun z hz ↦ by
    by_cases hzO : z ∈ O₁
    · change (if z ∈ O₁ then leibnizApply 0 (fun k ↦ iteratedFDeriv ℝ k χ z) (fun k ↦ D k z)
        else 0) ![] = f z
      simp only [hzO, ↓reduceIte]
      rw [leibnizApply_zero_eval, iteratedFDeriv_zero_apply, hD0 z ⟨hzO, hz⟩]
    · have hzS : z ∉ S_cut := fun h ↦ hzO (hS_cut_sub h)
      change (if z ∈ O₁ then leibnizApply 0 (fun k ↦ iteratedFDeriv ℝ k χ z) (fun k ↦ D k z)
        else 0) ![] = f z
      simp only [hzO, ↓reduceIte, zero_apply]; simp [f, hχ_zero z hzS]
  exact ⟨hF_cont, hF_bdd, hf_cd, hF_eq, hF0_eq⟩

private def radialCutoff {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (r₁ r₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.smoothTransition ((r₂ ^ 2 - ‖x - x₀‖ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))

private lemma contDiff_radialCutoff {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (r₁ r₂ : ℝ) :
    ContDiff ℝ ∞ (radialCutoff x₀ r₁ r₂) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _)

private lemma radialCutoff_eq_one {n : ℕ} {x₀ x : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hx : x ∈ ball x₀ r₁) : radialCutoff x₀ r₁ r₂ x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div (by nlinarith)]
  have hlt : ‖x - x₀‖ < r₁ := by simpa only [mem_ball, dist_eq_norm] using hx
  nlinarith [norm_nonneg (x - x₀)]

private lemma radialCutoff_eq_zero {n : ℕ} {x₀ x : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hx : x ∉ closedBall x₀ r₂) : radialCutoff x₀ r₁ r₂ x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [div_nonpos_iff]; right
  rw [mem_closedBall, dist_eq_norm, not_le] at hx
  exact ⟨by nlinarith [norm_nonneg (x - x₀)], by nlinarith⟩

private def intervalCutoff (a₀ a' b' b₀ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a₀) / (a' - a₀)) * Real.smoothTransition ((b₀ - t) / (b₀ - b'))

private lemma contDiff_intervalCutoff (a₀ a' b' b₀ : ℝ) :
    ContDiff ℝ ∞ (intervalCutoff a₀ a' b' b₀) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

private lemma intervalCutoff_eq_one {a₀ a' b' b₀ t : ℝ} (ha : a₀ < a') (hb : b' < b₀)
    (ht : t ∈ Ioo a' b') : intervalCutoff a₀ a' b' b₀ t = 1 := by
  dsimp only [intervalCutoff]
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr ha)).mpr (by linarith [ht.1])),
    Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hb)).mpr (by linarith [ht.2])),
    mul_one]

private lemma intervalCutoff_eq_zero {a₀ a' b' b₀ t : ℝ} (ha : a₀ < a') (hb : b' < b₀)
    (ht : t ∉ Icc a₀ b₀) : intervalCutoff a₀ a' b' b₀ t = 0 := by
  dsimp only [intervalCutoff]
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with hlt | hgt
  · rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr ha).le), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hb).le), mul_zero]

private def upperTimeCutoff (δ T₀ t : ℝ) : ℝ := Real.smoothTransition ((T₀ - t) / (T₀ - δ))

private lemma contDiff_upperTimeCutoff (δ T₀ : ℝ) : ContDiff ℝ ∞ (upperTimeCutoff δ T₀) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

private lemma upperTimeCutoff_eq_one {δ T₀ t : ℝ} (hδT : δ < T₀) (ht : t ≤ δ) :
    upperTimeCutoff δ T₀ t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hδT)).mpr (by linarith))

private lemma upperTimeCutoff_eq_zero {δ T₀ t : ℝ} (hδT : δ < T₀) (ht : T₀ ≤ t) :
    upperTimeCutoff δ T₀ t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hδT).le)

end CutoffAndLeibniz

/-! ### Section 4: Half-space, initial-time, and corner `C^∞` Seeley extensions -/

section SpaceTimeExtensions

/-- **Localized half-space infinite-order Seeley extension**: if `u` is `C^∞` on the open
space-time half-cylinder `(ball 0 r ∩ {x | 0 < x (n - 1)}) × (a, b)` (`0 < n`) and its
`iteratedFDeriv`s extend continuously to `(ball 0 r ∩ {x | 0 ≤ x (n - 1)}) × (a, b)`, then `u`
admits a `C^∞` extension `v` on the full cylinder `ball 0 (r / 2) × (a', b')` for any
`a < a' < b' < b`. -/
theorem exists_contDiffAt_halfSpace_seeley_extension {n : ℕ} (hn : 0 < n)
    {r a a' b' b : ℝ} (hr : 0 < r) (haa' : a < a') (hb'b : b' < b)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {D : ∀ m : ℕ, EuclideanSpace ℝ (Fin n) × ℝ →
      ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n) × ℝ) ℝ}
    (hD_cont : ∀ m, ContinuousOn (D m)
      ((ball (0 : EuclideanSpace ℝ (Fin n)) r ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Ioo a b))
    (hu_cd : ContDiffOn ℝ ∞ (uncurry u)
      ((ball (0 : EuclideanSpace ℝ (Fin n)) r ∩
        {x | 0 < x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Ioo a b))
    (hD_eq : ∀ m, ∀ z ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) r ∩
        {x | 0 < x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Ioo a b,
      D m z = iteratedFDeriv ℝ m (uncurry u) z)
    (hD0 : ∀ z ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) r ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Ioo a b,
      D 0 z ![] = u z.1 z.2) :
    ∃ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      ContDiffOn ℝ ∞ v (ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2) ×ˢ Ioo a' b') ∧
      ∀ z ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2) ∩
          {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Ioo a' b',
        v z = u z.1 z.2 := by
  classical
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let ℓ : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] ℝ :=
    (EuclideanSpace.proj i_last).comp (ContinuousLinearMap.fst ℝ _ ℝ)
  let e : EuclideanSpace ℝ (Fin n) × ℝ := (EuclideanSpace.single i_last 1, 0)
  have hℓe : ℓ e = 1 := by simp [ℓ, e]
  let a₀ : ℝ := (a + a') / 2
  let b₀ : ℝ := (b' + b) / 2
  have ha₀ : a₀ < a' := by change (a + a') / 2 < a'; linarith
  have hb₀ : b' < b₀ := by change b' < (b' + b) / 2; linarith
  let χ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun z ↦ radialCutoff (0 : EuclideanSpace ℝ (Fin n)) (r / 2) (3 * r / 4) z.1 *
      intervalCutoff a₀ a' b' b₀ z.2
  have hχ_cd : ContDiff ℝ ∞ χ :=
    ((contDiff_radialCutoff 0 (r / 2) (3 * r / 4)).comp contDiff_fst).mul
      ((contDiff_intervalCutoff a₀ a' b' b₀).comp contDiff_snd)
  let O₁ : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    ball (0 : EuclideanSpace ℝ (Fin n)) r ×ˢ Ioo a b
  let S_cut : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * r / 4) ×ˢ Icc a₀ b₀
  have hS_cut_sub : S_cut ⊆ O₁ := fun z hz ↦
    ⟨closedBall_subset_ball (by linarith) hz.1,
      ⟨lt_of_lt_of_le (by dsimp only [a₀]; linarith) hz.2.1,
       lt_of_le_of_lt hz.2.2 (by dsimp only [b₀]; linarith)⟩⟩
  have hK_comp : IsCompact (S_cut ∩ (univ ∩ {z | 0 ≤ ℓ z})) :=
    ((isCompact_closedBall 0 (3 * r / 4)).prod isCompact_Icc).inter_right
      (isClosed_univ.inter (isClosed_le continuous_const ℓ.continuous))
  have hχ_zero : ∀ z ∉ S_cut, χ z = 0 := fun z hz ↦ by
    rcases not_and_or.mp (by simpa only [S_cut, mem_prod] using hz) with hx | ht
    · simp [χ, radialCutoff_eq_zero (by linarith : 0 < r / 2) (by linarith : r / 2 < 3 * r / 4) hx]
    · simp [χ, intervalCutoff_eq_zero ha₀ hb₀ ht]
  have hset_cl : O₁ ∩ (univ ∩ {z | 0 ≤ ℓ z}) =
      (ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ {x | 0 ≤ x i_last}) ×ˢ Ioo a b := by
    ext z; simp [O₁, ℓ]; tauto
  have hset_op : O₁ ∩ (univ ∩ {z | 0 < ℓ z}) =
      (ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ {x | 0 < x i_last}) ×ˢ Ioo a b := by
    ext z; simp [O₁, ℓ]; tauto
  have hcut := cutoff_leibniz_halfSpace_data ℓ isOpen_univ
    (isOpen_ball.prod isOpen_Ioo) (isClosed_closedBall.prod isClosed_Icc)
    hS_cut_sub hK_comp hχ_cd hχ_zero
    (fun m ↦ by rw [hset_cl]; exact hD_cont m) (by rw [hset_op]; exact hu_cd)
    (fun m z hz ↦ hD_eq m z (hset_op ▸ hz)) (fun z hz ↦ hD0 z (hset_cl ▸ hz))
  have hext := seeleyInf_halfSpace_extension ℓ hℓe isOpen_univ subset_rfl
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    hcut.1 hcut.2.1 hcut.2.2.1 hcut.2.2.2.1 hcut.2.2.2.2
  refine ⟨seeleyInfExtend ℓ e (fun z ↦ χ z * uncurry u z), hext.2.2.1.mono (subset_univ _), ?_⟩
  intro z hz
  rw [hext.1 z trivial (by simpa [ℓ] using hz.1.2)]
  simp [χ, uncurry,
    radialCutoff_eq_one (by linarith : 0 < r / 2) (by linarith : r / 2 < 3 * r / 4) hz.1.1,
    intervalCutoff_eq_one ha₀ hb₀ hz.2]

/-- **Localized initial-time infinite-order Seeley extension**: if `u` is `C^∞` on `U × (0, T)`
(`U ⊆ ℝⁿ` open, `x₀ ∈ U`, `0 < T`) and its `iteratedFDeriv`s extend continuously to `U × [0, T)`,
then there exist `r > 0`, `0 < δ < T` with `ball x₀ r ⊆ U`, and a `C^∞` extension `v` of `u`
to `ball x₀ r × (-δ, δ)`. -/
theorem exists_contDiffAt_halfTime_seeley_extension {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ U) {T : ℝ} (hT : 0 < T)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {D : ∀ m : ℕ, EuclideanSpace ℝ (Fin n) × ℝ →
      ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n) × ℝ) ℝ}
    (hD_cont : ∀ m, ContinuousOn (D m) (U ×ˢ Ico 0 T))
    (hu_cd : ContDiffOn ℝ ∞ (uncurry u) (U ×ˢ Ioo 0 T))
    (hD_eq : ∀ m, ∀ z ∈ U ×ˢ Ioo 0 T, D m z = iteratedFDeriv ℝ m (uncurry u) z)
    (hD0 : ∀ z ∈ U ×ˢ Ico 0 T, D 0 z ![] = u z.1 z.2) :
    ∃ r > 0, ∃ δ > 0, δ < T ∧ ball x₀ r ⊆ U ∧
      ∃ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
        ContDiffOn ℝ ∞ v (ball x₀ r ×ˢ Ioo (-δ) δ) ∧
        ∀ z ∈ ball x₀ r ×ˢ Ico 0 δ, v z = u z.1 z.2 := by
  classical
  obtain ⟨R, hR, hballU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let ℓ : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ ℝ
  let e : EuclideanSpace ℝ (Fin n) × ℝ := (0, 1)
  let χ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun z ↦ radialCutoff x₀ (R / 2) (3 * R / 4) z.1 * upperTimeCutoff (T / 2) (3 * T / 4) z.2
  have hχ_cd : ContDiff ℝ ∞ χ :=
    ((contDiff_radialCutoff x₀ (R / 2) (3 * R / 4)).comp contDiff_fst).mul
      ((contDiff_upperTimeCutoff (T / 2) (3 * T / 4)).comp contDiff_snd)
  let O₁ : Set (EuclideanSpace ℝ (Fin n) × ℝ) := ball x₀ R ×ˢ Iio T
  let S_cut : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    closedBall x₀ (3 * R / 4) ×ˢ Iic (3 * T / 4)
  have hK_comp : IsCompact (S_cut ∩ (univ ∩ {z | 0 ≤ ℓ z})) := by
    have hK_eq : S_cut ∩ (univ ∩ {z | 0 ≤ ℓ z}) =
        closedBall x₀ (3 * R / 4) ×ˢ Icc 0 (3 * T / 4) := by
      ext z; simp [S_cut, ℓ]; tauto
    rw [hK_eq]; exact (isCompact_closedBall x₀ (3 * R / 4)).prod isCompact_Icc
  have hχ_zero : ∀ z ∉ S_cut, χ z = 0 := fun z hz ↦ by
    rcases not_and_or.mp (by simpa only [S_cut, mem_prod] using hz) with hx | ht
    · simp [χ, radialCutoff_eq_zero (by linarith : 0 < R / 2) (by linarith : R / 2 < 3 * R / 4) hx]
    · simp only [mem_Iic, not_le] at ht
      simp [χ, upperTimeCutoff_eq_zero (by linarith : T / 2 < 3 * T / 4) ht.le]
  have hsub_cl : O₁ ∩ (univ ∩ {z | 0 ≤ ℓ z}) ⊆ U ×ˢ Ico 0 T := fun _ hz ↦
    ⟨hballU hz.1.1, ⟨hz.2.2, hz.1.2⟩⟩
  have hsub_op : O₁ ∩ (univ ∩ {z | 0 < ℓ z}) ⊆ U ×ˢ Ioo 0 T := fun _ hz ↦
    ⟨hballU hz.1.1, ⟨hz.2.2, hz.1.2⟩⟩
  have hcut := cutoff_leibniz_halfSpace_data ℓ isOpen_univ
    (isOpen_ball.prod isOpen_Iio) (isClosed_closedBall.prod isClosed_Iic)
    (fun _ hz ↦ ⟨closedBall_subset_ball (by linarith) hz.1, lt_of_le_of_lt hz.2 (by linarith)⟩)
    hK_comp hχ_cd hχ_zero
    (fun m ↦ (hD_cont m).mono hsub_cl) (hu_cd.mono hsub_op)
    (fun m z hz ↦ hD_eq m z (hsub_op hz)) (fun z hz ↦ hD0 z (hsub_cl hz))
  have hext := seeleyInf_halfSpace_extension ℓ (rfl : ℓ e = 1) isOpen_univ subset_rfl
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    hcut.1 hcut.2.1 hcut.2.2.1 hcut.2.2.2.1 hcut.2.2.2.2
  refine ⟨R / 2, by linarith, T / 2, by linarith, by linarith,
    (ball_subset_ball (by linarith)).trans hballU,
    seeleyInfExtend ℓ e (fun z ↦ χ z * uncurry u z), hext.2.2.1.mono (subset_univ _), ?_⟩
  intro z hz
  rw [hext.1 z trivial (by simpa [ℓ] using hz.2.1)]
  simp [χ, uncurry,
    radialCutoff_eq_one (by linarith : 0 < R / 2) (by linarith : R / 2 < 3 * R / 4) hz.1,
    upperTimeCutoff_eq_one (by linarith : T / 2 < 3 * T / 4) hz.2.2.le]

/-- **Localized space-time corner infinite-order Seeley extension**: if `u` is `C^∞` on the
quadrant `(ball 0 r ∩ {x | 0 < x (n - 1)}) × (0, T)` (`0 < n`, `0 < r`, `0 < T`) and its
`iteratedFDeriv`s extend continuously to `(ball 0 r ∩ {x | 0 ≤ x (n - 1)}) × [0, T)`, then
there exist `0 < δ < T` and a `C^∞` extension `v` on the full space-time cylinder
`ball 0 (r / 4) × (-δ, δ)` agreeing with `u` on
`(ball 0 (r / 4) ∩ {x | 0 ≤ x (n - 1)}) × [0, δ)`. -/
theorem exists_contDiffAt_corner_seeley_extension {n : ℕ} (hn : 0 < n)
    {r T : ℝ} (hr : 0 < r) (hT : 0 < T)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {D : ∀ m : ℕ, EuclideanSpace ℝ (Fin n) × ℝ →
      ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n) × ℝ) ℝ}
    (hD_cont : ∀ m, ContinuousOn (D m)
      ((ball (0 : EuclideanSpace ℝ (Fin n)) r ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Ico 0 T))
    (hu_cd : ContDiffOn ℝ ∞ (uncurry u)
      ((ball (0 : EuclideanSpace ℝ (Fin n)) r ∩
        {x | 0 < x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Ioo 0 T))
    (hD_eq : ∀ m, ∀ z ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) r ∩
        {x | 0 < x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Ioo 0 T,
      D m z = iteratedFDeriv ℝ m (uncurry u) z)
    (hD0 : ∀ z ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) r ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Ico 0 T,
      D 0 z ![] = u z.1 z.2) :
    ∃ δ > 0, δ < T ∧
      ∃ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
        ContDiffOn ℝ ∞ v (ball (0 : EuclideanSpace ℝ (Fin n)) (r / 4) ×ˢ Ioo (-δ) δ) ∧
        ∀ z ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) (r / 4) ∩
            {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Ico 0 δ,
          v z = u z.1 z.2 := by
  classical
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let ℓ_t : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ ℝ
  let e_t : EuclideanSpace ℝ (Fin n) × ℝ := (0, 1)
  let W_op : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {z | 0 < z.1 i_last}
  let W_cl : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {z | 0 ≤ z.1 i_last}
  have hW_op : IsOpen W_op :=
    isOpen_lt continuous_const ((EuclideanSpace.proj i_last).continuous.comp continuous_fst)
  let χ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun z ↦ radialCutoff (0 : EuclideanSpace ℝ (Fin n)) (r / 2) (3 * r / 4) z.1 *
      upperTimeCutoff (T / 2) (3 * T / 4) z.2
  have hχ_cd : ContDiff ℝ ∞ χ :=
    ((contDiff_radialCutoff 0 (r / 2) (3 * r / 4)).comp contDiff_fst).mul
      ((contDiff_upperTimeCutoff (T / 2) (3 * T / 4)).comp contDiff_snd)
  let O₁ : Set (EuclideanSpace ℝ (Fin n) × ℝ) := ball (0 : EuclideanSpace ℝ (Fin n)) r ×ˢ Iio T
  let S_cut : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * r / 4) ×ˢ Iic (3 * T / 4)
  have hK_comp : IsCompact (S_cut ∩ (W_cl ∩ {z | 0 ≤ ℓ_t z})) := by
    have hK_eq : S_cut ∩ (W_cl ∩ {z | 0 ≤ ℓ_t z}) =
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * r / 4) ∩ {x | 0 ≤ x i_last}) ×ˢ
          Icc 0 (3 * T / 4) := by
      ext z; simp [S_cut, W_cl, ℓ_t]; tauto
    rw [hK_eq]
    exact ((isCompact_closedBall 0 (3 * r / 4)).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj i_last).continuous)).prod isCompact_Icc
  have hχ_zero : ∀ z ∉ S_cut, χ z = 0 := fun z hz ↦ by
    rcases not_and_or.mp (by simpa only [S_cut, mem_prod] using hz) with hx | ht
    · simp [χ, radialCutoff_eq_zero (by linarith : 0 < r / 2) (by linarith : r / 2 < 3 * r / 4) hx]
    · simp only [mem_Iic, not_le] at ht
      simp [χ, upperTimeCutoff_eq_zero (by linarith : T / 2 < 3 * T / 4) ht.le]
  have hset_cl : O₁ ∩ (W_cl ∩ {z | 0 ≤ ℓ_t z}) =
      (ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ {x | 0 ≤ x i_last}) ×ˢ Ico 0 T := by
    ext z; simp [O₁, W_cl, ℓ_t]; tauto
  have hset_op : O₁ ∩ (W_op ∩ {z | 0 < ℓ_t z}) =
      (ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ {x | 0 < x i_last}) ×ˢ Ioo 0 T := by
    ext z; simp [O₁, W_op, ℓ_t]; tauto
  have hcut := cutoff_leibniz_halfSpace_data ℓ_t hW_op
    (isOpen_ball.prod isOpen_Iio) (isClosed_closedBall.prod isClosed_Iic)
    (fun _ hz ↦ ⟨closedBall_subset_ball (by linarith) hz.1, lt_of_le_of_lt hz.2 (by linarith)⟩)
    hK_comp hχ_cd hχ_zero
    (fun m ↦ by rw [hset_cl]; exact hD_cont m) (by rw [hset_op]; exact hu_cd)
    (fun m z hz ↦ hD_eq m z (hset_op ▸ hz)) (fun z hz ↦ hD0 z (hset_cl ▸ hz))
  have hS_cl_t : ∀ k : ℕ, ∀ z ∈ W_cl, ℓ_t z ≤ 0 →
      hyperplaneScale ℓ_t e_t (-((2 : ℝ) ^ k)) z ∈ W_cl := fun k z hz _ ↦ by
    have hz' : 0 ≤ z.1 i_last := hz
    change 0 ≤ (z + _).1 i_last
    simpa [e_t] using hz'
  have hS_op_t : ∀ k : ℕ, ∀ z ∈ W_op, ℓ_t z < 0 →
      hyperplaneScale ℓ_t e_t (-((2 : ℝ) ^ k)) z ∈ W_op := fun k z hz _ ↦ by
    have hz' : 0 < z.1 i_last := hz
    change 0 < (z + _).1 i_last
    simpa [e_t] using hz'
  have hext_t := seeleyInf_halfSpace_extension ℓ_t (rfl : ℓ_t e_t = 1) hW_op
    (fun _ hz ↦ le_of_lt (Set.mem_ofPred_eq.mp hz)) hS_cl_t hS_op_t
    hcut.1 hcut.2.1 hcut.2.2.1 hcut.2.2.2.1 hcut.2.2.2.2
  let v₁ := seeleyInfExtend ℓ_t e_t (fun z ↦ χ z * uncurry u z)
  let D₁ := seeleyInfDerivExtend ℓ_t e_t
    (fun m z ↦ if z ∈ O₁ then leibnizApply m (fun k ↦ iteratedFDeriv ℝ k χ z) (fun k ↦ D k z)
      else 0)
  obtain ⟨v, hv_cd, hv_eq⟩ := exists_contDiffAt_halfSpace_seeley_extension hn
    (r := r / 2) (a := -(T / 2)) (a' := -(T / 4)) (b' := T / 4) (b := T / 2)
    (by linarith) (by linarith) (by linarith)
    (u := curry v₁) (D := D₁)
    (fun m ↦ (hext_t.2.1 m).mono fun z hz ↦ hz.1.2)
    (hext_t.2.2.1.mono fun z hz ↦ hz.1.2)
    (fun m z hz ↦ hext_t.2.2.2.1 m z hz.1.2) (fun z hz ↦ hext_t.2.2.2.2 z hz.1.2)
  rw [show (r / 2) / 2 = r / 4 by ring] at hv_cd hv_eq
  refine ⟨T / 4, by linarith, by linarith, v, hv_cd, fun z hz ↦ ?_⟩
  rw [hv_eq z ⟨hz.1, ⟨by linarith [hz.2.1], hz.2.2⟩⟩]
  change seeleyInfExtend ℓ_t e_t (fun z ↦ χ z * uncurry u z) z = u z.1 z.2
  rw [hext_t.1 z hz.1.2 (by simpa [ℓ_t] using hz.2.1)]
  simp [χ, uncurry,
    radialCutoff_eq_one (by linarith : 0 < r / 2) (by linarith : r / 2 < 3 * r / 4)
      (ball_subset_ball (by linarith) hz.1.1),
    upperTimeCutoff_eq_one (by linarith : T / 2 < 3 * T / 4)
      (by linarith [hz.2.2.le] : z.2 ≤ T / 2)]

end SpaceTimeExtensions

/-! ### Section 5: Under standard Lean axioms, non-vacuity witnesses (`n = 1` and `n = 2`) -/

section Witnesses

private lemma contDiff_exp_spaceTime {n : ℕ} (hn : 0 < n) :
    ContDiff ℝ ∞ (uncurry (fun (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) ↦
      Real.exp (x ⟨0, hn⟩ - t))) := by
  have h1 : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
      (EuclideanSpace.proj (⟨0, hn⟩ : Fin n) z.1 - z.2)) :=
    ((EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).contDiff (𝕜 := ℝ).comp contDiff_fst).sub contDiff_snd
  exact h1.exp

/-- Under standard Lean axioms, witness in dimension `n = 1` for
`exists_contDiffAt_halfSpace_seeley_extension`
applied to `u(x, t) = exp (x 0 - t)`. -/
theorem exists_contDiffAt_halfSpace_seeley_extension_exp_fin1 :
    ∃ v : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ,
      ContDiffOn ℝ ∞ v (ball (0 : EuclideanSpace ℝ (Fin 1)) (2 / 2) ×ˢ Ioo (-1 / 2) (1 / 2)) ∧
      ∀ z ∈ (ball (0 : EuclideanSpace ℝ (Fin 1)) (2 / 2) ∩ {x | 0 ≤ x 0}) ×ˢ Ioo (-1 / 2) (1 / 2),
        v z = Real.exp (z.1 0 - z.2) := by
  let u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x t ↦ Real.exp (x 0 - t)
  have hu : ContDiff ℝ ∞ (uncurry u) := contDiff_exp_spaceTime (n := 1) zero_lt_one
  exact exists_contDiffAt_halfSpace_seeley_extension (n := 1) zero_lt_one
    (r := 2) (a := -1) (a' := -1 / 2) (b' := 1 / 2) (b := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (u := u) (D := fun m ↦ iteratedFDeriv ℝ m (uncurry u))
    (fun m ↦ (hu.continuous_iteratedFDeriv (by simp)).continuousOn)
    hu.contDiffOn (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ by simp [iteratedFDeriv_zero_apply, uncurry])

/-- Under standard Lean axioms, witness in dimension `n = 2` for
`exists_contDiffAt_halfTime_seeley_extension`
applied to `u(x, t) = exp (x 0 - t)`. -/
theorem exists_contDiffAt_halfTime_seeley_extension_exp_fin2 :
    ∃ r > 0, ∃ δ > 0, δ < 2 ∧ ball (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ univ ∧
      ∃ v : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ,
        ContDiffOn ℝ ∞ v (ball (0 : EuclideanSpace ℝ (Fin 2)) r ×ˢ Ioo (-δ) δ) ∧
        ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r ×ˢ Ico 0 δ,
          v z = Real.exp (z.1 0 - z.2) := by
  let u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x t ↦ Real.exp (x 0 - t)
  have hu : ContDiff ℝ ∞ (uncurry u) := contDiff_exp_spaceTime (n := 2) (by omega)
  exact exists_contDiffAt_halfTime_seeley_extension (n := 2) isOpen_univ (mem_univ 0)
    (T := 2) (by norm_num) (u := u) (D := fun m ↦ iteratedFDeriv ℝ m (uncurry u))
    (fun m ↦ (hu.continuous_iteratedFDeriv (by simp)).continuousOn)
    hu.contDiffOn (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ by simp [iteratedFDeriv_zero_apply, uncurry])

/-- Under standard Lean axioms, witness in dimension `n = 2` for
`exists_contDiffAt_corner_seeley_extension`
applied to `u(x, t) = exp (x 0 - t)`. -/
theorem exists_contDiffAt_corner_seeley_extension_exp_fin2 :
    ∃ δ > 0, δ < 2 ∧
      ∃ v : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ,
        ContDiffOn ℝ ∞ v (ball (0 : EuclideanSpace ℝ (Fin 2)) (4 / 4) ×ˢ Ioo (-δ) δ) ∧
        ∀ z ∈ (ball (0 : EuclideanSpace ℝ (Fin 2)) (4 / 4) ∩ {x | 0 ≤ x 1}) ×ˢ Ico 0 δ,
          v z = Real.exp (z.1 0 - z.2) := by
  let u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x t ↦ Real.exp (x 0 - t)
  have hu : ContDiff ℝ ∞ (uncurry u) := contDiff_exp_spaceTime (n := 2) (by omega)
  exact exists_contDiffAt_corner_seeley_extension (n := 2) (by omega)
    (r := 4) (T := 2) (by norm_num) (by norm_num)
    (u := u) (D := fun m ↦ iteratedFDeriv ℝ m (uncurry u))
    (fun m ↦ (hu.continuous_iteratedFDeriv (by simp)).continuousOn)
    hu.contDiffOn (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ by simp [iteratedFDeriv_zero_apply, uncurry])

end Witnesses

end TauCeti.PDE

end
