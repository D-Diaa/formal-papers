module

public import PaperLib.Analysis.AnalyticOMinimality.AnalyticPuiseux
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform Derivative Bounds in $\mathbb{R}_{\mathrm{an}}^*$

This file proves the three first-order uniformity schemas for definable families
`F : (Fin m → ℝ) → ℝ → ℝ` in `Real.anStarOMinimalStructure` used to establish the
valuation property for `Real.anStarFamily`:

1. `Real.exists_nat_not_logDeriv_gt_anStar` (Schema A): uniform bound on
   $|t F'(a, t) / F(a, t)|$ over open intervals $(d_1, 3 d_1)$ ($d_1 > 0$).
2. `Real.exists_eps_not_logDeriv_near_irrational_anStar` (Schema B): for irrational $r$,
   $|t F'(a, t) / F(a, t) - r|$ cannot remain arbitrarily small over arbitrarily long ratios
   $(d_1, K d_1)$ ($d_1 > 0$).
3. `Real.exists_bound_not_deriv_near_inv_anStar` (Schema C): $F'(a, t)$ cannot remain inside
   $(\frac{1}{2t}, \frac{3}{2t})$ over arbitrarily long ratios $(d_1, K d_1)$ ($d_1 > 0$).
-/

@[expose] public section

open Filter Topology

namespace Real

private noncomputable abbrev D_anStar : OMinimalStructure := anStarOMinimalStructure

private lemma isDefinable_univ_anStar (n : ℕ) :
    D_anStar.IsDefinable (Set.univ : Set (Fin n → ℝ)) :=
  OMinimalStructure.IsDefinable.univ D_anStar n

private lemma isDefinableFun_proj_anStar {n : ℕ} (j : Fin n) :
    D_anStar.IsDefinableFun Set.univ (fun v : Fin n → ℝ ↦ v j) :=
  OMinimalStructure.IsDefinableFun.proj (isDefinable_univ_anStar n) j

private lemma isDefinableFun_const_anStar (n : ℕ) (c : ℝ) :
    D_anStar.IsDefinableFun Set.univ (fun _ : Fin n → ℝ ↦ c) :=
  OMinimalStructure.IsDefinableFun.const (isDefinable_univ_anStar n) c

private lemma isDefinable_rel_of_definableFun_anStar {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : D_anStar.IsDefinableFun Set.univ f)
    (hg : D_anStar.IsDefinableFun Set.univ g) :
    D_anStar.IsDefinable {x : Fin n → ℝ | f x ≤ g x} ∧
    D_anStar.IsDefinable {x : Fin n → ℝ | f x < g x} ∧
    D_anStar.IsDefinable {x : Fin n → ℝ | f x ≠ 0} := by
  have hle : ∀ {p q : (Fin n → ℝ) → ℝ}, D_anStar.IsDefinableFun Set.univ p →
      D_anStar.IsDefinableFun Set.univ q → D_anStar.IsDefinable {x | p x ≤ q x} := by
    intro p q hp hq
    have hgr := OMinimalStructure.isDefinableFun_iff.mp (hp.sub hq)
    have hle0 := OMinimalStructure.IsDefinable.coord_le_const D_anStar (Fin.last n) (0 : ℝ)
    refine (hgr.inter hle0).exists_snoc.of_eq ?_
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.init_snoc, Fin.snoc_last,
      Set.mem_univ, true_and]
    exact ⟨fun ⟨_, hy, h0⟩ ↦ sub_nonpos.mp (hy ▸ h0),
      fun h ↦ ⟨p x - q x, rfl, sub_nonpos.mpr h⟩⟩
  refine ⟨hle hf hg, (hle hg hf).compl.of_eq (by ext x; simp), ?_⟩
  have h0 := isDefinableFun_const_anStar n 0
  exact ((hle hf h0).inter (hle h0 hf)).compl.of_eq (by
    ext x; simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h h0 ↦ h ⟨h0.le, h0.ge⟩, fun h ⟨h1, h2⟩ ↦ h (le_antisymm h1 h2)⟩)

private lemma isDefinableFun_comp_snoc_anStar {n m : ℕ} {F : (Fin m → ℝ) → ℝ → ℝ}
    (hF : D_anStar.IsDefinableFun Set.univ
      (fun z : Fin (m + 1) → ℝ ↦ F (Fin.init z) (z (Fin.last m))))
    {a : Fin m → (Fin n → ℝ) → ℝ} {t : (Fin n → ℝ) → ℝ}
    (ha : ∀ i, D_anStar.IsDefinableFun Set.univ (a i))
    (ht : D_anStar.IsDefinableFun Set.univ t) :
    D_anStar.IsDefinableFun Set.univ (fun v : Fin n → ℝ ↦ F (fun i ↦ a i v) (t v)) := by
  let mp : (Fin n → ℝ) → (Fin (m + 1) → ℝ) := fun v ↦ Fin.snoc (fun i ↦ a i v) (t v)
  have hmp : D_anStar.IsDefinableMap Set.univ mp :=
    ⟨isDefinable_univ_anStar n,
      Fin.lastCases
        (ht.congr fun _ _ ↦ by simp only [mp, Fin.snoc_last])
        (fun i ↦ (ha i).congr fun _ _ ↦ by simp only [mp, Fin.snoc_castSucc])⟩
  exact (hF.comp_map hmp (Set.mapsTo_univ _ _)).congr fun v _ ↦ by
    simp only [Function.comp_apply, mp, Fin.init_snoc, Fin.snoc_last]

private lemma isDefinable_deriv_graph_anStar {m : ℕ} {F : (Fin m → ℝ) → ℝ → ℝ}
    (hF : D_anStar.IsDefinableFun Set.univ
      (fun z : Fin (m + 1) → ℝ ↦ F (Fin.init z) (z (Fin.last m)))) :
    D_anStar.IsDefinable
      {w : Fin (m + 2) → ℝ |
        HasDerivAt (F (fun i : Fin m ↦ w i.castSucc.castSucc))
          (w (Fin.last (m + 1))) (w (Fin.last m).castSucc)} := by
  let idxA : Fin m → Fin (m + 5) := fun i ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc
  let idxT : Fin (m + 5) := (Fin.last m).castSucc.castSucc.castSucc.castSucc
  let idxD : Fin (m + 5) := (Fin.last (m + 1)).castSucc.castSucc.castSucc
  let idxE : Fin (m + 5) := (Fin.last (m + 2)).castSucc.castSucc
  let idxDel : Fin (m + 5) := (Fin.last (m + 3)).castSucc
  let idxS : Fin (m + 5) := Fin.last (m + 4)
  have hFs : D_anStar.IsDefinableFun Set.univ
      (fun v : Fin (m + 5) → ℝ ↦ F (fun i ↦ v (idxA i)) (v idxS)) :=
    isDefinableFun_comp_snoc_anStar hF
      (fun i ↦ isDefinableFun_proj_anStar (idxA i)) (isDefinableFun_proj_anStar idxS)
  have hFt : D_anStar.IsDefinableFun Set.univ
      (fun v : Fin (m + 5) → ℝ ↦ F (fun i ↦ v (idxA i)) (v idxT)) :=
    isDefinableFun_comp_snoc_anStar hF
      (fun i ↦ isDefinableFun_proj_anStar (idxA i)) (isDefinableFun_proj_anStar idxT)
  let diffST : (Fin (m + 5) → ℝ) → ℝ := fun v ↦ v idxS - v idxT
  have hdiffST : D_anStar.IsDefinableFun Set.univ diffST :=
    (isDefinableFun_proj_anStar idxS).sub (isDefinableFun_proj_anStar idxT)
  have hcond_s : D_anStar.IsDefinable {v : Fin (m + 5) → ℝ |
      |diffST v| < v idxDel →
        |F (fun i ↦ v (idxA i)) (v idxS) - F (fun i ↦ v (idxA i)) (v idxT) -
          v idxD * diffST v| ≤ v idxE * |diffST v|} := by
    have hA := (isDefinable_rel_of_definableFun_anStar hdiffST.abs
      (isDefinableFun_proj_anStar idxDel)).2.1
    have hB := (isDefinable_rel_of_definableFun_anStar
      (((hFs.sub hFt).sub ((isDefinableFun_proj_anStar idxD).mul hdiffST)).abs)
      ((isDefinableFun_proj_anStar idxE).mul hdiffST.abs)).1
    exact (hA.compl.union hB).of_eq (by
      ext v; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, imp_iff_not_or])
  have hstep1 := hcond_s.forall_snoc
  have hdel_pos :=
    OMinimalStructure.IsDefinable.const_lt_coord D_anStar (0 : ℝ) (Fin.last (m + 3))
  have hstep2 := (hdel_pos.inter hstep1).exists_snoc
  have heps_pos :=
    OMinimalStructure.IsDefinable.const_lt_coord D_anStar (0 : ℝ) (Fin.last (m + 2))
  have hstep3 := (heps_pos.compl.union hstep2).forall_snoc
  refine hstep3.of_eq ?_
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff,
    Fin.snoc_castSucc, Fin.snoc_last, idxA, idxT, idxD, idxE, idxDel, idxS, diffST]
  have hhasDeriv : HasDerivAt (F (fun i : Fin m ↦ w i.castSucc.castSucc))
      (w (Fin.last (m + 1))) (w (Fin.last m).castSucc) ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ,
        |s - w (Fin.last m).castSucc| < δ →
        |F (fun i ↦ w i.castSucc.castSucc) s -
          F (fun i ↦ w i.castSucc.castSucc) (w (Fin.last m).castSucc) -
          w (Fin.last (m + 1)) * (s - w (Fin.last m).castSucc)| ≤
          ε * |s - w (Fin.last m).castSucc| := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    constructor
    · intro h ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h hε)
      refine ⟨δ, hδ, fun s hs ↦ ?_⟩
      have hres := hball (by simpa only [Real.dist_eq] using hs)
      simpa only [Real.norm_eq_abs, smul_eq_mul, mul_comm (w (Fin.last (m + 1)))] using hres
    · intro h ε hε
      obtain ⟨δ, hδ, hs⟩ := h ε hε
      rw [Metric.eventually_nhds_iff]
      refine ⟨δ, hδ, fun s hsd ↦ ?_⟩
      have hres := hs s (by simpa only [Real.dist_eq] using hsd)
      simpa only [Real.norm_eq_abs, smul_eq_mul, mul_comm (w (Fin.last (m + 1)))] using hres
  rw [hhasDeriv]
  exact forall_congr' fun ε ↦ imp_iff_not_or.symm

private lemma isDefinable_deriv_param4_anStar {m : ℕ} {F : (Fin m → ℝ) → ℝ → ℝ}
    (hF : D_anStar.IsDefinableFun Set.univ
      (fun z : Fin (m + 1) → ℝ ↦ F (Fin.init z) (z (Fin.last m)))) :
    D_anStar.IsDefinable {v : Fin (m + 4) → ℝ |
      HasDerivAt (F (fun i : Fin m ↦ v (i.succ).castSucc.castSucc.castSucc))
        (v (Fin.last (m + 3))) (v (Fin.last (m + 2)).castSucc)} := by
  let idxA : Fin m → Fin (m + 4) := fun i ↦ (i.succ).castSucc.castSucc.castSucc
  let idxT : Fin (m + 4) := (Fin.last (m + 2)).castSucc
  let idxDr : Fin (m + 4) := Fin.last (m + 3)
  let coord : Fin (m + 2) → Fin (m + 4) := Fin.lastCases idxDr (Fin.lastCases idxT idxA)
  refine (isDefinable_deriv_graph_anStar hF).preimage_coord coord |>.of_eq ?_
  ext v
  simp only [Set.mem_ofPred_eq, Function.comp_apply, coord,
    Fin.lastCases_last, Fin.lastCases_castSucc, idxA, idxT, idxDr]

private def finCongrOneAdd (m : ℕ) : Fin (m + 2) ≃ Fin (1 + (m + 1)) :=
  finCongr (by omega)

private lemma finSnoc_zero {n : ℕ} (v : Fin (n + 1) → ℝ) (x : ℝ) :
    (Fin.snoc v x : Fin (n + 2) → ℝ) 0 = v 0 := by
  simp [Fin.snoc]

private lemma finCongrOneAdd_eval (m : ℕ) (x : ℝ) (u : Fin (m + 1) → ℝ) :
    (Fin.append ![x] u ∘ finCongrOneAdd m) 0 = x ∧
    (∀ i : Fin m, (Fin.append ![x] u ∘ finCongrOneAdd m) i.succ.castSucc = u i.castSucc) ∧
    (Fin.append ![x] u ∘ finCongrOneAdd m) (Fin.last (m + 1)) = u (Fin.last m) := by
  have h0e : finCongrOneAdd m 0 = Fin.castAdd (m + 1) 0 := by
    apply Fin.ext
    simp only [finCongrOneAdd, finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_castAdd]
  have hie : ∀ i : Fin m, finCongrOneAdd m i.succ.castSucc = Fin.natAdd 1 i.castSucc := by
    intro i; apply Fin.ext
    simp only [finCongrOneAdd, finCongr_apply, Fin.val_cast, Fin.val_castSucc, Fin.val_succ,
      Fin.val_natAdd]
    omega
  have hle : finCongrOneAdd m (Fin.last (m + 1)) = Fin.natAdd 1 (Fin.last m) := by
    apply Fin.ext
    simp only [finCongrOneAdd, finCongr_apply, Fin.val_cast, Fin.val_last, Fin.val_natAdd]
    omega
  refine ⟨?_, fun i ↦ ?_, ?_⟩
  · simp only [Function.comp_apply, h0e, Fin.append_left, Matrix.cons_val_zero]
  · simp only [Function.comp_apply, hie, Fin.append_right]
  · simp only [Function.comp_apply, hle, Fin.append_right]

private lemma isDefinable_Ioo_scale_anStar {m : ℕ} {scale : (Fin (m + 3) → ℝ) → ℝ}
    (hscale : D_anStar.IsDefinableFun Set.univ scale) :
    D_anStar.IsDefinable {v : Fin (m + 3) → ℝ |
      v (Fin.last (m + 1)).castSucc < v (Fin.last (m + 2)) ∧
      v (Fin.last (m + 2)) < scale v * v (Fin.last (m + 1)).castSucc} :=
  (isDefinable_rel_of_definableFun_anStar
    (isDefinableFun_proj_anStar (Fin.last (m + 1)).castSucc)
    (isDefinableFun_proj_anStar (Fin.last (m + 2)))).2.1.inter
    (isDefinable_rel_of_definableFun_anStar
      (isDefinableFun_proj_anStar (Fin.last (m + 2)))
      (hscale.mul (isDefinableFun_proj_anStar (Fin.last (m + 1)).castSucc))).2.1

private lemma exists_param_interval_choice_anStar {m : ℕ}
    {scale : (Fin (m + 3) → ℝ) → ℝ} (hscale : D_anStar.IsDefinableFun Set.univ scale)
    {P : Set (Fin (m + 4) → ℝ)} (hP : D_anStar.IsDefinable P) :
    ∃ (w : (Fin 1 → ℝ) → Fin (m + 1) → ℝ),
      (∀ i : Fin m, D_anStar.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ w ![x 0] i.castSucc)) ∧
      D_anStar.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ w ![x 0] (Fin.last m)) ∧
      ∀ x : ℝ,
        (∃ u : Fin (m + 1) → ℝ,
          0 < (Fin.append ![x] u ∘ finCongrOneAdd m) (Fin.last (m + 1)) ∧
          ∀ t : ℝ,
            ¬ ((Fin.snoc (Fin.append ![x] u ∘ finCongrOneAdd m) t : Fin (m + 3) → ℝ)
                (Fin.last (m + 1)).castSucc <
              (Fin.snoc (Fin.append ![x] u ∘ finCongrOneAdd m) t : Fin (m + 3) → ℝ)
                (Fin.last (m + 2)) ∧
              (Fin.snoc (Fin.append ![x] u ∘ finCongrOneAdd m) t : Fin (m + 3) → ℝ)
                (Fin.last (m + 2)) <
              scale (Fin.snoc (Fin.append ![x] u ∘ finCongrOneAdd m) t) *
                (Fin.snoc (Fin.append ![x] u ∘ finCongrOneAdd m) t : Fin (m + 3) → ℝ)
                  (Fin.last (m + 1)).castSucc) ∨
            ∃ d : ℝ, Fin.snoc (Fin.snoc (Fin.append ![x] u ∘ finCongrOneAdd m) t) d ∈ P) →
        0 < (Fin.append ![x] (w ![x]) ∘ finCongrOneAdd m) (Fin.last (m + 1)) ∧
        ∀ t : ℝ,
          ¬ ((Fin.snoc (Fin.append ![x] (w ![x]) ∘ finCongrOneAdd m) t : Fin (m + 3) → ℝ)
              (Fin.last (m + 1)).castSucc <
            (Fin.snoc (Fin.append ![x] (w ![x]) ∘ finCongrOneAdd m) t : Fin (m + 3) → ℝ)
              (Fin.last (m + 2)) ∧
            (Fin.snoc (Fin.append ![x] (w ![x]) ∘ finCongrOneAdd m) t : Fin (m + 3) → ℝ)
              (Fin.last (m + 2)) <
            scale (Fin.snoc (Fin.append ![x] (w ![x]) ∘ finCongrOneAdd m) t) *
              (Fin.snoc (Fin.append ![x] (w ![x]) ∘ finCongrOneAdd m) t : Fin (m + 3) → ℝ)
                (Fin.last (m + 1)).castSucc) ∨
          ∃ d : ℝ, Fin.snoc (Fin.snoc (Fin.append ![x] (w ![x]) ∘ finCongrOneAdd m) t) d ∈ P := by
  have hex_d := hP.exists_snoc
  have hIoo_def := isDefinable_Ioo_scale_anStar hscale
  have hall_t := (hIoo_def.compl.union hex_d).forall_snoc
  have hd1_pos := OMinimalStructure.IsDefinable.const_lt_coord D_anStar (0 : ℝ) (Fin.last (m + 1))
  have hS_def := (hd1_pos.inter hall_t).preimage_coord (finCongrOneAdd m)
  obtain ⟨w, hw_def, hw_wit⟩ := exists_definableMap_choice_anStar hS_def
  refine ⟨w, fun i ↦ (hw_def.2 i.castSucc).congr fun x _ ↦ ?_,
    (hw_def.2 (Fin.last m)).congr fun x _ ↦ ?_, fun x hx ↦ hw_wit ![x] hx⟩
  · have hx : ![x 0] = x := by ext j; fin_cases j; rfl
    simp only [hx]
  · have hx : ![x 0] = x := by ext j; fin_cases j; rfl
    simp only [hx]

/-- **Uniformity Schema (A) in $\mathbb{R}_{\mathrm{an}}^*$**: for every definable family
`F : ℝ^m → ℝ → ℝ`, there is a uniform bound `N : ℕ` on `|t * F'(a, t) / F(a, t)|` over
intervals `(d₁, 3 * d₁)` (`d₁ > 0`). -/
theorem exists_nat_not_logDeriv_gt_anStar {m : ℕ} {F : (Fin m → ℝ) → ℝ → ℝ}
    (hF : anStarOMinimalStructure.IsDefinableFun Set.univ
      (fun z : Fin (m + 1) → ℝ ↦ F (Fin.init z) (z (Fin.last m)))) :
    ∃ N : ℕ, ¬ ∃ (a : Fin m → ℝ) (d₁ : ℝ),
      0 < d₁ ∧ ∀ t ∈ Set.Ioo d₁ (3 * d₁),
        F a t ≠ 0 ∧ ∃ d : ℝ, HasDerivAt (F a) d t ∧ (N : ℝ) < |t * d / F a t| := by
  by_contra hno
  have hall : ∀ N : ℕ, ∃ (a : Fin m → ℝ) (d₁ : ℝ),
      0 < d₁ ∧ ∀ t ∈ Set.Ioo d₁ (3 * d₁),
        F a t ≠ 0 ∧ ∃ d : ℝ, HasDerivAt (F a) d t ∧ (N : ℝ) < |t * d / F a t| :=
    fun N ↦ by by_contra h; exact hno ⟨N, h⟩
  let idxX : Fin (m + 4) := 0
  let idxA : Fin m → Fin (m + 4) := fun i ↦ (i.succ).castSucc.castSucc.castSucc
  let idxT : Fin (m + 4) := (Fin.last (m + 2)).castSucc
  let idxDr : Fin (m + 4) := Fin.last (m + 3)
  have hFt : D_anStar.IsDefinableFun Set.univ
      (fun v : Fin (m + 4) → ℝ ↦ F (fun i ↦ v (idxA i)) (v idxT)) :=
    isDefinableFun_comp_snoc_anStar hF
      (fun i ↦ isDefinableFun_proj_anStar (idxA i)) (isDefinableFun_proj_anStar idxT)
  have hderiv_rel := isDefinable_deriv_param4_anStar hF
  have hbound_rel : D_anStar.IsDefinable {v : Fin (m + 4) → ℝ |
      F (fun i ↦ v (idxA i)) (v idxT) ≠ 0 ∧
      v idxX * |F (fun i ↦ v (idxA i)) (v idxT)| < |v idxT * v idxDr|} := by
    have hne := (isDefinable_rel_of_definableFun_anStar hFt hFt).2.2
    have hlt := (isDefinable_rel_of_definableFun_anStar
      ((isDefinableFun_proj_anStar idxX).mul hFt.abs)
      (((isDefinableFun_proj_anStar idxT).mul (isDefinableFun_proj_anStar idxDr)).abs)).2.1
    exact hne.inter hlt
  obtain ⟨w, haF_def, hd1F_def, hw_wit⟩ := exists_param_interval_choice_anStar
    (isDefinableFun_const_anStar (m + 3) 3) (hderiv_rel.inter hbound_rel)
  let aF : ℝ → Fin m → ℝ := fun x i ↦ w ![x] i.castSucc
  let d1F : ℝ → ℝ := fun x ↦ w ![x] (Fin.last m)
  have hw_prop : ∀ x : ℝ, 1 < x →
      0 < d1F x ∧ ∀ t ∈ Set.Ioo (d1F x) (3 * d1F x),
        F (aF x) t ≠ 0 ∧ ∃ d : ℝ, HasDerivAt (F (aF x)) d t ∧
          x * |F (aF x) t| < |t * d| := by
    intro x _
    obtain ⟨a, d₁, hd₁, ht⟩ := hall (Nat.ceil x)
    obtain ⟨h0a, hia, hla⟩ := finCongrOneAdd_eval m x (Fin.snoc a d₁)
    have hsat := hw_wit x ⟨Fin.snoc a d₁, by
      refine ⟨by simpa only [Set.mem_ofPred_eq, hla, Fin.snoc_last] using hd₁, fun t ↦ ?_⟩
      by_cases htI : d₁ < t ∧ t < 3 * d₁
      · right
        obtain ⟨hFne, d, hd, hgt⟩ := ht t htI
        refine ⟨d, ?_, ?_, ?_⟩
        · simpa only [Set.mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last, hia] using hd
        · simpa only [idxA, idxT, Fin.snoc_castSucc, Fin.snoc_last, hia] using hFne
        · have hxle : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
          have hgt' : x < |t * d / F a t| := lt_of_le_of_lt hxle hgt
          rw [abs_div, lt_div_iff₀ (abs_pos.mpr hFne)] at hgt'
          simpa only [idxA, idxT, idxDr, idxX, Fin.snoc_castSucc, Fin.snoc_last, finSnoc_zero,
            h0a, hia] using hgt'
      · left
        simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last,
          hla] using htI⟩
    obtain ⟨h0w, hiw, hlw⟩ := finCongrOneAdd_eval m x (w ![x])
    have hd1 : 0 < d1F x := by
      simpa only [Set.mem_ofPred_eq, hlw, d1F] using hsat.1
    refine ⟨hd1, fun t htI ↦ ?_⟩
    rcases hsat.2 t with hout | ⟨d, hd, hne, hlt⟩
    · exact False.elim (hout (by
        simpa only [Set.mem_ofPred_eq, Set.mem_Ioo, Fin.snoc_castSucc, Fin.snoc_last,
          hlw, d1F] using htI))
    · refine ⟨by simpa only [idxA, idxT, Fin.snoc_castSucc, Fin.snoc_last, hiw, aF] using hne,
        d, by simpa only [Set.mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last, hiw, aF] using hd,
        by simpa only [idxA, idxT, idxDr, idxX, Fin.snoc_castSucc, Fin.snoc_last, finSnoc_zero,
          h0w, hiw, aF] using hlt⟩
  let v1 : ℝ → ℝ := fun x ↦ F (aF x) (2 * d1F x)
  let v2 : ℝ → ℝ := fun x ↦ F (aF x) ((3 / 2 : ℝ) * d1F x)
  let Φ : ℝ → ℝ := fun x ↦
    if v1 x ≠ 0 ∧ v2 x ≠ 0 then |v1 x / v2 x| + |v2 x / v1 x| else 0
  have hv1_def : D_anStar.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ v1 (x 0)) :=
    isDefinableFun_comp_snoc_anStar hF haF_def
      ((isDefinableFun_const_anStar 1 2).mul hd1F_def)
  have hv2_def : D_anStar.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ v2 (x 0)) :=
    isDefinableFun_comp_snoc_anStar hF haF_def
      ((isDefinableFun_const_anStar 1 (3 / 2 : ℝ)).mul hd1F_def)
  have hΦ_def : D_anStar.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ Φ (x 0)) := by
    let U : Set (Fin 1 → ℝ) := {x | v1 (x 0) ≠ 0 ∧ v2 (x 0) ≠ 0}
    have hU : D_anStar.IsDefinable U :=
      (isDefinable_rel_of_definableFun_anStar hv1_def hv1_def).2.2.inter
        (isDefinable_rel_of_definableFun_anStar hv2_def hv2_def).2.2
    have h1 := ((hv1_def.mono hU (Set.subset_univ U)).div (hv2_def.mono hU (Set.subset_univ U))
      fun x hx ↦ hx.2).abs
    have h2 := ((hv2_def.mono hU (Set.subset_univ U)).div (hv1_def.mono hU (Set.subset_univ U))
      fun x hx ↦ hx.1).abs
    have hgl := (h1.add h2).glue (OMinimalStructure.IsDefinableFun.const hU.compl 0)
      (h := fun x : Fin 1 → ℝ ↦ Φ (x 0))
      (fun x hx ↦ by
        dsimp only [Φ]
        split_ifs with hcond
        · rfl
        · exact False.elim (hcond hx))
      (fun x hx ↦ by
        dsimp only [Φ]
        split_ifs with hcond
        · exact False.elim (hx.2 hcond)
        · rfl)
    rwa [Set.union_compl_self] at hgl
  refine not_exp_lt_of_isPuiseuxAtTop (isPuiseuxAtTop_of_definable_anStar hΦ_def) fun x hx ↦ ?_
  obtain ⟨hd1, hI⟩ := hw_prop x hx
  have hv1_ne : v1 x ≠ 0 := (hI _ ⟨by linarith, by linarith⟩).1
  have hv2_ne : v2 x ≠ 0 := (hI _ ⟨by linarith, by linarith⟩).1
  let g : ℝ → ℝ := fun t ↦ Real.log (F (aF x) t)
  have hg_deriv : ∀ t ∈ Set.Icc ((3 / 2 : ℝ) * d1F x) (2 * d1F x),
      ∃ d : ℝ, HasDerivAt g (d / F (aF x) t) t ∧ x * |F (aF x) t| < |t * d| := by
    intro t ht
    obtain ⟨hFne, d, hd, hgt⟩ := hI t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨d, hd.log hFne, hgt⟩
  have hg_cont : ContinuousOn g (Set.Icc ((3 / 2 : ℝ) * d1F x) (2 * d1F x)) := fun t ht ↦ by
    obtain ⟨_, hd, _⟩ := hg_deriv t ht; exact hd.continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo ((3 / 2 : ℝ) * d1F x) (2 * d1F x)) :=
    fun t ht ↦ by
      obtain ⟨_, hd, _⟩ := hg_deriv t ⟨ht.1.le, ht.2.le⟩
      exact hd.differentiableAt.differentiableWithinAt
  obtain ⟨c, hcI, hslope⟩ := exists_deriv_eq_slope g
    (by linarith : (3 / 2 : ℝ) * d1F x < 2 * d1F x) hg_cont hg_diff
  obtain ⟨d, hgd, hgt⟩ := hg_deriv c ⟨hcI.1.le, hcI.2.le⟩
  rw [hgd.deriv] at hslope
  have hc_pos : 0 < c := by linarith [hcI.1]
  have hFne_c : F (aF x) c ≠ 0 := (hI c ⟨by linarith [hcI.1], by linarith [hcI.2]⟩).1
  have hlog_gt : x / 4 < |g (2 * d1F x) - g ((3 / 2 : ℝ) * d1F x)| := by
    have hdiff_pos : 0 < 2 * d1F x - (3 / 2 : ℝ) * d1F x := by linarith
    have heq : g (2 * d1F x) - g ((3 / 2 : ℝ) * d1F x) =
        (d / F (aF x) c) * (2 * d1F x - (3 / 2 : ℝ) * d1F x) :=
      ((eq_div_iff hdiff_pos.ne').mp hslope).symm
    rw [heq, abs_mul, abs_of_pos hdiff_pos, abs_div]
    have h1 : x < |c * d| / |F (aF x) c| := (lt_div_iff₀ (abs_pos.mpr hFne_c)).mpr hgt
    rw [abs_mul, abs_of_pos hc_pos, mul_div_assoc] at h1
    have h2 : c / 4 ≤ 2 * d1F x - (3 / 2 : ℝ) * d1F x := by linarith [hcI.2]
    have h3 : x / 4 < (c / 4) * (|d| / |F (aF x) c|) := by
      have hmul := mul_lt_mul_of_pos_right h1 (by norm_num : (0 : ℝ) < 1 / 4)
      linarith
    exact h3.trans_le (by
      rw [mul_comm (c / 4)]
      exact mul_le_mul_of_nonneg_left h2 (by positivity))
  have hlog_eq : g (2 * d1F x) - g ((3 / 2 : ℝ) * d1F x) = Real.log (v1 x / v2 x) :=
    (Real.log_div hv1_ne hv2_ne).symm
  rw [hlog_eq] at hlog_gt
  have hΦ_eq : Φ x = |v1 x / v2 x| + |v2 x / v1 x| := by
    simp only [Φ, hv1_ne, hv2_ne, and_self, ne_eq, not_false_eq_true, ↓reduceIte]
  rw [hΦ_eq]
  rcases le_or_gt 0 (Real.log (v1 x / v2 x)) with hnn | hneg
  · rw [abs_of_nonneg hnn] at hlog_gt
    have hexp1 : Real.exp (x / 4) < |v1 x / v2 x| := by
      have hpos : 0 < |v1 x / v2 x| := abs_pos.mpr (div_ne_zero hv1_ne hv2_ne)
      rw [← Real.exp_log hpos]
      exact Real.exp_lt_exp.mpr (by rwa [Real.log_abs])
    have hpos2 : 0 ≤ |v2 x / v1 x| := abs_nonneg _
    linarith
  · rw [abs_of_neg hneg] at hlog_gt
    have hlog_inv : -Real.log (v1 x / v2 x) = Real.log (v2 x / v1 x) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_inv] at hlog_gt
    have hexp2 : Real.exp (x / 4) < |v2 x / v1 x| := by
      have hpos : 0 < |v2 x / v1 x| := abs_pos.mpr (div_ne_zero hv2_ne hv1_ne)
      rw [← Real.exp_log hpos]
      exact Real.exp_lt_exp.mpr (by rwa [Real.log_abs])
    have hpos1 : 0 ≤ |v1 x / v2 x| := abs_nonneg _
    linarith

/-- **Uniformity Schema (B) in $\mathbb{R}_{\mathrm{an}}^*$**: for every definable family
`F : ℝ^m → ℝ → ℝ` and every irrational `r : ℝ`, there exist `ε > 0` and `K > 1` such
that `|t * F'(a, t) / F(a, t) - r|` cannot remain `< ε` on an entire interval
`(d₁, K * d₁)` (`d₁ > 0`). -/
theorem exists_eps_not_logDeriv_near_irrational_anStar {m : ℕ}
    {F : (Fin m → ℝ) → ℝ → ℝ}
    (hF : anStarOMinimalStructure.IsDefinableFun Set.univ
      (fun z : Fin (m + 1) → ℝ ↦ F (Fin.init z) (z (Fin.last m))))
    {r : ℝ} (hr : ∀ q : ℚ, (q : ℝ) ≠ r) :
    ∃ (ε K : ℝ), 0 < ε ∧ 1 < K ∧ ¬ ∃ (a : Fin m → ℝ) (d₁ : ℝ),
      0 < d₁ ∧ ∀ t ∈ Set.Ioo d₁ (K * d₁),
        F a t ≠ 0 ∧ ∃ d : ℝ, HasDerivAt (F a) d t ∧ |t * d / F a t - r| < ε := by
  by_contra hno
  have hall : ∀ (ε K : ℝ), 0 < ε → 1 < K → ∃ (a : Fin m → ℝ) (d₁ : ℝ),
      0 < d₁ ∧ ∀ t ∈ Set.Ioo d₁ (K * d₁),
        F a t ≠ 0 ∧ ∃ d : ℝ, HasDerivAt (F a) d t ∧ |t * d / F a t - r| < ε :=
    fun ε K hε hK ↦ by by_contra h; exact hno ⟨ε, K, hε, hK, h⟩
  let idxX : Fin (m + 4) := 0
  let idxA : Fin m → Fin (m + 4) := fun i ↦ (i.succ).castSucc.castSucc.castSucc
  let idxT : Fin (m + 4) := (Fin.last (m + 2)).castSucc
  let idxDr : Fin (m + 4) := Fin.last (m + 3)
  have hFt : D_anStar.IsDefinableFun Set.univ
      (fun v : Fin (m + 4) → ℝ ↦ F (fun i ↦ v (idxA i)) (v idxT)) :=
    isDefinableFun_comp_snoc_anStar hF
      (fun i ↦ isDefinableFun_proj_anStar (idxA i)) (isDefinableFun_proj_anStar idxT)
  have hderiv_rel := isDefinable_deriv_param4_anStar hF
  have hbound_rel : D_anStar.IsDefinable {v : Fin (m + 4) → ℝ |
      F (fun i ↦ v (idxA i)) (v idxT) ≠ 0 ∧
      |v idxT * v idxDr - r * F (fun i ↦ v (idxA i)) (v idxT)| * v idxX <
        |F (fun i ↦ v (idxA i)) (v idxT)|} := by
    have hne := (isDefinable_rel_of_definableFun_anStar hFt hFt).2.2
    have hlt := (isDefinable_rel_of_definableFun_anStar
      ((((isDefinableFun_proj_anStar idxT).mul (isDefinableFun_proj_anStar idxDr)).sub
        ((isDefinableFun_const_anStar (m + 4) r).mul hFt)).abs.mul
        (isDefinableFun_proj_anStar idxX))
      hFt.abs).2.1
    exact hne.inter hlt
  obtain ⟨w, haF_def, hd1F_def, hw_wit⟩ := exists_param_interval_choice_anStar
    ((isDefinableFun_const_anStar (m + 3) 2).mul (isDefinableFun_proj_anStar 0))
    (hderiv_rel.inter hbound_rel)
  let aF : ℝ → Fin m → ℝ := fun x i ↦ w ![x] i.castSucc
  let d1F : ℝ → ℝ := fun x ↦ w ![x] (Fin.last m)
  have hw_prop : ∀ x : ℝ, 2 < x →
      0 < d1F x ∧ ∀ t ∈ Set.Ioo (d1F x) (2 * x * d1F x),
        F (aF x) t ≠ 0 ∧ ∃ d : ℝ, HasDerivAt (F (aF x)) d t ∧
          |t * d / F (aF x) t - r| < x⁻¹ := by
    intro x hx
    have hxpos : 0 < x := by linarith
    obtain ⟨a, d₁, hd₁, ht⟩ := hall x⁻¹ (2 * x) (inv_pos.mpr hxpos) (by linarith)
    obtain ⟨h0a, hia, hla⟩ := finCongrOneAdd_eval m x (Fin.snoc a d₁)
    have hsat := hw_wit x ⟨Fin.snoc a d₁, by
      refine ⟨by simpa only [Set.mem_ofPred_eq, hla, Fin.snoc_last] using hd₁, fun t ↦ ?_⟩
      by_cases htI : d₁ < t ∧ t < 2 * x * d₁
      · right
        obtain ⟨hFne, d, hd, hgt⟩ := ht t htI
        refine ⟨d, ?_, ?_, ?_⟩
        · simpa only [Set.mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last, hia] using hd
        · simpa only [idxA, idxT, Fin.snoc_castSucc, Fin.snoc_last, hia] using hFne
        · have h1 : |t * d - r * F a t| / |F a t| < x⁻¹ := by
            have heq : t * d / F a t - r = (t * d - r * F a t) / F a t := by
              rw [sub_div, mul_div_cancel_right₀ _ hFne]
            rwa [heq, abs_div] at hgt
          have h2 : |t * d - r * F a t| * x < |F a t| := by
            have h3 := (div_lt_iff₀ (abs_pos.mpr hFne)).mp h1
            have h4 := mul_lt_mul_of_pos_right h3 hxpos
            rwa [mul_right_comm, inv_mul_cancel₀ hxpos.ne', one_mul] at h4
          simpa only [idxA, idxT, idxDr, idxX, Fin.snoc_castSucc, Fin.snoc_last, finSnoc_zero,
            h0a, hia] using h2
      · left
        simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last,
          finSnoc_zero, h0a, hla] using htI⟩
    obtain ⟨h0w, hiw, hlw⟩ := finCongrOneAdd_eval m x (w ![x])
    have hd1 : 0 < d1F x := by
      simpa only [Set.mem_ofPred_eq, hlw, d1F] using hsat.1
    refine ⟨hd1, fun t htI ↦ ?_⟩
    rcases hsat.2 t with hout | ⟨d, hd, hne, hlt⟩
    · exact False.elim (hout (by
        simpa only [Set.mem_ofPred_eq, Set.mem_Ioo, Fin.snoc_castSucc, Fin.snoc_last,
          finSnoc_zero, h0w, hlw, d1F] using htI))
    · have hFne : F (aF x) t ≠ 0 := by
        simpa only [idxA, idxT, Fin.snoc_castSucc, Fin.snoc_last, hiw, aF] using hne
      have hd' : HasDerivAt (F (aF x)) d t := by
        simpa only [Set.mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last, hiw, aF] using hd
      have hlt' : |t * d - r * F (aF x) t| * x < |F (aF x) t| := by
        simpa only [idxA, idxT, idxDr, idxX, Fin.snoc_castSucc, Fin.snoc_last, finSnoc_zero,
          h0w, hiw, aF] using hlt
      refine ⟨hFne, d, hd', ?_⟩
      have heq : t * d / F (aF x) t - r = (t * d - r * F (aF x) t) / F (aF x) t := by
        rw [sub_div, mul_div_cancel_right₀ _ hFne]
      rw [heq, abs_div, div_lt_iff₀ (abs_pos.mpr hFne), mul_comm (x⁻¹),
        ← div_eq_mul_inv, lt_div_iff₀ hxpos]
      exact hlt'
  let Q : ℝ → ℝ → ℝ := fun lam x ↦
    if F (aF x) (2 * d1F x) ≠ 0 then
      |F (aF x) (2 * lam * d1F x) / F (aF x) (2 * d1F x)|
    else 0
  have hQ_tendsto : ∀ lam : ℝ, 1 < lam → Tendsto (Q lam) atTop (𝓝 (lam ^ r)) := by
    intro lam hlam
    have hlog_tend : Tendsto (fun x ↦ Real.log (Q lam x)) atTop (𝓝 (r * Real.log lam)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      refine ⟨max 3 (max (2 * lam) ((lam - 1) / δ + 1)), fun x hx ↦ ?_⟩
      have hx2 : 2 < x := lt_of_lt_of_le (by norm_num) (le_of_max_le_left hx)
      have hx2l : 2 * lam ≤ x := le_of_max_le_left (le_of_max_le_right hx)
      have hxd : (lam - 1) / δ < x :=
        lt_of_lt_of_le (lt_add_one _) (le_of_max_le_right (le_of_max_le_right hx))
      obtain ⟨hd1, hI⟩ := hw_prop x hx2
      have hsub : Set.Icc (2 * d1F x) (2 * lam * d1F x) ⊆ Set.Ioo (d1F x) (2 * x * d1F x) :=
        fun t ht ↦ ⟨by linarith [ht.1], by
          have hmul : 2 * lam * d1F x < 2 * x * d1F x := by nlinarith
          linarith [ht.2]⟩
      let h : ℝ → ℝ := fun t ↦ Real.log (F (aF x) t) - r * Real.log t
      have hh_deriv : ∀ t ∈ Set.Icc (2 * d1F x) (2 * lam * d1F x),
          ∃ d : ℝ, HasDerivAt h (d / F (aF x) t - r / t) t ∧
            |d / F (aF x) t - r / t| < x⁻¹ / (2 * d1F x) := by
        intro t ht
        obtain ⟨hFne, d, hd, hlt⟩ := hI t (hsub ht)
        have htpos : 0 < t := by linarith [ht.1]
        have hhd : HasDerivAt h (d / F (aF x) t - r / t) t := by
          have h1 := hd.log hFne
          have h2 := (Real.hasDerivAt_log htpos.ne').const_mul r
          have h3 := h1.fun_sub h2
          rwa [← div_eq_mul_inv r t] at h3
        refine ⟨d, hhd, ?_⟩
        have hrew : d / F (aF x) t - r / t = (t * d / F (aF x) t - r) / t := by field_simp
        rw [hrew, abs_div, abs_of_pos htpos]
        exact (div_lt_div_of_pos_right hlt htpos).trans_le
          (div_le_div_of_nonneg_left (inv_pos.mpr (by linarith)).le (by linarith) ht.1)
      have hh_cont : ContinuousOn h (Set.Icc (2 * d1F x) (2 * lam * d1F x)) := fun t ht ↦ by
        obtain ⟨_, hd, _⟩ := hh_deriv t ht; exact hd.continuousAt.continuousWithinAt
      have hh_diff : DifferentiableOn ℝ h (Set.Ioo (2 * d1F x) (2 * lam * d1F x)) :=
        fun t ht ↦ by
          obtain ⟨_, hd, _⟩ := hh_deriv t ⟨ht.1.le, ht.2.le⟩
          exact hd.differentiableAt.differentiableWithinAt
      obtain ⟨c, hcI, hslope⟩ := exists_deriv_eq_slope h
        (by nlinarith : 2 * d1F x < 2 * lam * d1F x) hh_cont hh_diff
      obtain ⟨_, hhd, hlt⟩ := hh_deriv c ⟨hcI.1.le, hcI.2.le⟩
      rw [hhd.deriv] at hslope
      have hlen : 0 < 2 * lam * d1F x - 2 * d1F x := by nlinarith
      have hdiff_eq : h (2 * lam * d1F x) - h (2 * d1F x) =
          (deriv h c) * (2 * lam * d1F x - 2 * d1F x) := by
        rw [hhd.deriv]
        exact ((eq_div_iff hlen.ne').mp hslope).symm
      have hbound : |h (2 * lam * d1F x) - h (2 * d1F x)| < δ := by
        rw [hdiff_eq, hhd.deriv, abs_mul, abs_of_pos hlen]
        have h1 := mul_lt_mul_of_pos_right hlt hlen
        have h2 : (x⁻¹ / (2 * d1F x)) * (2 * lam * d1F x - 2 * d1F x) = (lam - 1) / x := by
          have hd1ne : d1F x ≠ 0 := hd1.ne'
          field_simp
        have h3 : (lam - 1) / x < δ := (div_lt_iff₀ (by linarith)).mpr
          (by have hlt' := (div_lt_iff₀ hδ).mp hxd; linarith)
        linarith
      have hF1 : F (aF x) (2 * d1F x) ≠ 0 := (hI _ (hsub ⟨le_rfl, by nlinarith⟩)).1
      have hF2 : F (aF x) (2 * lam * d1F x) ≠ 0 := (hI _ (hsub ⟨by nlinarith, le_rfl⟩)).1
      have hlogQ : Real.log (Q lam x) - r * Real.log lam =
          h (2 * lam * d1F x) - h (2 * d1F x) := by
        simp only [Q, hF1, ne_eq, not_false_eq_true, ↓reduceIte, Real.log_abs,
          Real.log_div hF2 hF1, h]
        have hlog_mul : Real.log (2 * lam * d1F x) = Real.log lam + Real.log (2 * d1F x) := by
          rw [show 2 * lam * d1F x = lam * (2 * d1F x) by ring,
            Real.log_mul (by linarith) (by linarith)]
        rw [hlog_mul]; ring
      rw [Real.dist_eq, hlogQ]
      exact hbound
    have hexp_tend := (Real.continuous_exp.tendsto (r * Real.log lam)).comp hlog_tend
    rw [mul_comm r, ← Real.rpow_def_of_pos (by linarith : 0 < lam)] at hexp_tend
    refine hexp_tend.congr' ?_
    filter_upwards [eventually_gt_atTop (max 2 (2 * lam))] with x hx
    have hx2 : 2 < x := lt_of_le_of_lt (le_max_left _ _) hx
    have hx2l : 2 * lam < x := lt_of_le_of_lt (le_max_right _ _) hx
    obtain ⟨hd1, hI⟩ := hw_prop x hx2
    have hF1 : F (aF x) (2 * d1F x) ≠ 0 := (hI _ ⟨by linarith, by nlinarith⟩).1
    have hF2 : F (aF x) (2 * lam * d1F x) ≠ 0 := (hI _ ⟨by nlinarith, by nlinarith⟩).1
    have hQpos : 0 < Q lam x := by
      simp only [Q, hF1, ne_eq, not_false_eq_true, ↓reduceIte]
      exact abs_pos.mpr (div_ne_zero hF2 hF1)
    exact Real.exp_log hQpos
  let Ψ : ℝ → ℝ := fun lam ↦ if 1 < lam then lam ^ r else 0
  have hΨ_def : D_anStar.IsDefinableFun Set.univ (fun z : Fin 1 → ℝ ↦ Ψ (z 0)) := by
    have hQ_def : D_anStar.IsDefinableFun Set.univ (fun p : Fin 2 → ℝ ↦ Q (p 0) (p 1)) := by
      have hproj1 : D_anStar.IsDefinableMap Set.univ
          (fun p : Fin 2 → ℝ ↦ fun _ : Fin 1 ↦ p 1) :=
        ⟨isDefinable_univ_anStar 2, fun _ ↦ isDefinableFun_proj_anStar 1⟩
      have hax : ∀ i : Fin m,
          D_anStar.IsDefinableFun Set.univ (fun p : Fin 2 → ℝ ↦ aF (p 1) i) :=
        fun i ↦ (haF_def i).comp_map hproj1 (Set.mapsTo_univ _ _)
      have hd1x : D_anStar.IsDefinableFun Set.univ (fun p : Fin 2 → ℝ ↦ d1F (p 1)) :=
        hd1F_def.comp_map hproj1 (Set.mapsTo_univ _ _)
      have hnum : D_anStar.IsDefinableFun Set.univ
          (fun p : Fin 2 → ℝ ↦ F (aF (p 1)) (2 * p 0 * d1F (p 1))) :=
        isDefinableFun_comp_snoc_anStar hF hax
          (((isDefinableFun_const_anStar 2 2).mul (isDefinableFun_proj_anStar 0)).mul hd1x)
      have hden : D_anStar.IsDefinableFun Set.univ
          (fun p : Fin 2 → ℝ ↦ F (aF (p 1)) (2 * d1F (p 1))) :=
        isDefinableFun_comp_snoc_anStar hF hax
          ((isDefinableFun_const_anStar 2 2).mul hd1x)
      let U : Set (Fin 2 → ℝ) := {p | F (aF (p 1)) (2 * d1F (p 1)) ≠ 0}
      have hU : D_anStar.IsDefinable U := (isDefinable_rel_of_definableFun_anStar hden hden).2.2
      have hq := ((hnum.mono hU (Set.subset_univ U)).div (hden.mono hU (Set.subset_univ U))
        fun p hp ↦ hp).abs
      have hgl := hq.glue (OMinimalStructure.IsDefinableFun.const hU.compl 0)
        (h := fun p : Fin 2 → ℝ ↦ Q (p 0) (p 1))
        (fun p hp ↦ by
          dsimp only [Q]
          split_ifs with hcond
          · rfl
          · exact False.elim (hcond hp))
        (fun p hp ↦ by
          dsimp only [Q]
          split_ifs with hcond
          · exact False.elim (hp.2 hcond)
          · rfl)
      rwa [Set.union_compl_self] at hgl
    have hQ5 : D_anStar.IsDefinableFun Set.univ (fun v : Fin 5 → ℝ ↦ Q (v 0) (v 4)) := by
      let mp5 : (Fin 5 → ℝ) → (Fin 2 → ℝ) := fun v ↦ ![v 0, v 4]
      have hmp5 : D_anStar.IsDefinableMap Set.univ mp5 :=
        ⟨isDefinable_univ_anStar 5,
          Fin.cases (isDefinableFun_proj_anStar 0)
            (fun i ↦ (isDefinableFun_proj_anStar 4).congr fun _ _ ↦ by fin_cases i; rfl)⟩
      exact (hQ_def.comp_map hmp5 (Set.mapsTo_univ _ _)).congr fun _ _ ↦ rfl
    have hdiff5 : D_anStar.IsDefinable
        {v : Fin 5 → ℝ | v 3 < v 4 → |Q (v 0) (v 4) - v 1| < v 2} := by
      have hA := (isDefinable_rel_of_definableFun_anStar
        (isDefinableFun_proj_anStar (n := 5) 3) (isDefinableFun_proj_anStar (n := 5) 4)).2.1
      have hB := (isDefinable_rel_of_definableFun_anStar
        ((hQ5.sub (isDefinableFun_proj_anStar 1)).abs) (isDefinableFun_proj_anStar 2)).2.1
      exact (hA.compl.union hB).of_eq (by
        ext v; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, imp_iff_not_or])
    have hlim_graph : D_anStar.IsDefinable
        {z : Fin 2 → ℝ | Tendsto (Q (z 0)) atTop (𝓝 (z 1))} := by
      have h1 := hdiff5.forall_snoc
      have h2 := h1.exists_snoc
      have h3 := ((OMinimalStructure.IsDefinable.const_lt_coord D_anStar (0 : ℝ)
        (2 : Fin 3)).compl.union h2).forall_snoc
      refine h3.of_eq ?_
      ext z
      have hsnoc : ∀ (ε X x : ℝ),
          (Fin.snoc (Fin.snoc (Fin.snoc z ε) X) x : Fin 5 → ℝ) 0 = z 0 ∧
          (Fin.snoc (Fin.snoc (Fin.snoc z ε) X) x : Fin 5 → ℝ) 1 = z 1 ∧
          (Fin.snoc (Fin.snoc (Fin.snoc z ε) X) x : Fin 5 → ℝ) 2 = ε ∧
          (Fin.snoc (Fin.snoc (Fin.snoc z ε) X) x : Fin 5 → ℝ) 3 = X ∧
          (Fin.snoc (Fin.snoc (Fin.snoc z ε) X) x : Fin 5 → ℝ) 4 = x ∧
          (Fin.snoc z ε : Fin 3 → ℝ) 2 = ε := fun ε X x ↦ by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Fin.snoc]
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
      rw [Metric.tendsto_atTop]
      simp only [Real.dist_eq]
      constructor
      · intro h ε hε
        rcases h ε with hnot | ⟨X, hX⟩
        · rw [(hsnoc ε 0 0).2.2.2.2.2] at hnot
          exact False.elim (hnot hε)
        · refine ⟨X + 1, fun x hx ↦ ?_⟩
          have hstep := hX x
          obtain ⟨s0, s1, s2, s3, s4, _⟩ := hsnoc ε X x
          rw [s0, s1, s2, s3, s4] at hstep
          exact hstep (by linarith)
      · intro h ε
        by_cases hε : 0 < ε
        · right
          obtain ⟨X, hX⟩ := h ε hε
          refine ⟨X, fun x ↦ ?_⟩
          obtain ⟨s0, s1, s2, s3, s4, _⟩ := hsnoc ε X x
          rw [s0, s1, s2, s3, s4]
          exact fun hx ↦ hX x hx.le
        · left
          rw [(hsnoc ε 0 0).2.2.2.2.2]
          exact hε
    rw [OMinimalStructure.isDefinableFun_iff]
    have hgt1 : D_anStar.IsDefinable {z : Fin 2 → ℝ | 1 < z 0} :=
      OMinimalStructure.IsDefinable.const_lt_coord D_anStar (1 : ℝ) (0 : Fin 2)
    have hy0 : D_anStar.IsDefinable {z : Fin 2 → ℝ | z 1 = 0} :=
      ((OMinimalStructure.IsDefinable.coord_le_const D_anStar (1 : Fin 2) 0).inter
        (OMinimalStructure.IsDefinable.const_le_coord D_anStar 0 (1 : Fin 2))).of_eq (by
          ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
          exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩)
    refine ((hgt1.inter hlim_graph).union (hgt1.compl.inter hy0)).of_eq ?_
    ext z
    have hz0 : Fin.init z 0 = z 0 := rfl
    have hz1 : z (Fin.last 1) = z 1 := rfl
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
      Set.mem_univ, true_and, hz0, hz1, Ψ]
    by_cases h1 : 1 < z 0
    · simp only [h1, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
      exact ⟨fun ht ↦ tendsto_nhds_unique ht (hQ_tendsto (z 0) h1),
        fun heq ↦ heq ▸ hQ_tendsto (z 0) h1⟩
    · simp only [h1, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]
  obtain ⟨q, hq⟩ := rat_of_rpow_isPuiseuxAtTop (r := r)
    (isPuiseuxAtTop_of_definable_anStar hΨ_def)
    (fun x hx ↦ by simp only [Ψ, hx, ↓reduceIte])
  exact hr q hq

/-- **Uniformity Schema (C) in $\mathbb{R}_{\mathrm{an}}^*$**: for every definable family
`F : ℝ^m → ℝ → ℝ`, there exists `K > 8` such that `F'(a, t)` cannot remain in
`((1/2)/t, (3/2)/t)` on an entire interval `(d₁, K * d₁)` (`d₁ > 0`). -/
theorem exists_bound_not_deriv_near_inv_anStar {m : ℕ} {F : (Fin m → ℝ) → ℝ → ℝ}
    (hF : anStarOMinimalStructure.IsDefinableFun Set.univ
      (fun z : Fin (m + 1) → ℝ ↦ F (Fin.init z) (z (Fin.last m)))) :
    ∃ K : ℝ, 8 < K ∧ ¬ ∃ (a : Fin m → ℝ) (d₁ : ℝ),
      0 < d₁ ∧ ∀ t ∈ Set.Ioo d₁ (K * d₁),
        ∃ d : ℝ, HasDerivAt (F a) d t ∧ (1 / 2 : ℝ) / t < d ∧ d < (3 / 2 : ℝ) / t := by
  by_contra hno
  have hall : ∀ K : ℝ, 8 < K → ∃ (a : Fin m → ℝ) (d₁ : ℝ),
      0 < d₁ ∧ ∀ t ∈ Set.Ioo d₁ (K * d₁),
        ∃ d : ℝ, HasDerivAt (F a) d t ∧ (1 / 2 : ℝ) / t < d ∧ d < (3 / 2 : ℝ) / t :=
    fun K hK ↦ by by_contra h; exact hno ⟨K, hK, h⟩
  let idxA : Fin m → Fin (m + 4) := fun i ↦ (i.succ).castSucc.castSucc.castSucc
  let idxT : Fin (m + 4) := (Fin.last (m + 2)).castSucc
  let idxDr : Fin (m + 4) := Fin.last (m + 3)
  have hderiv_rel := isDefinable_deriv_param4_anStar hF
  have hbound_rel : D_anStar.IsDefinable {v : Fin (m + 4) → ℝ |
      (1 / 2 : ℝ) < v idxT * v idxDr ∧ v idxT * v idxDr < (3 / 2 : ℝ)} := by
    have h1 := (isDefinable_rel_of_definableFun_anStar
      (isDefinableFun_const_anStar (m + 4) (1 / 2 : ℝ))
      ((isDefinableFun_proj_anStar idxT).mul (isDefinableFun_proj_anStar idxDr))).2.1
    have h2 := (isDefinable_rel_of_definableFun_anStar
      ((isDefinableFun_proj_anStar idxT).mul (isDefinableFun_proj_anStar idxDr))
      (isDefinableFun_const_anStar (m + 4) (3 / 2 : ℝ))).2.1
    exact h1.inter h2
  obtain ⟨w, haF_def, hd1F_def, hw_wit⟩ := exists_param_interval_choice_anStar
    (isDefinableFun_proj_anStar (n := m + 3) 0) (hderiv_rel.inter hbound_rel)
  let aF : ℝ → Fin m → ℝ := fun x i ↦ w ![x] i.castSucc
  let d1F : ℝ → ℝ := fun x ↦ w ![x] (Fin.last m)
  have hw_prop : ∀ x : ℝ, 8 < x →
      0 < d1F x ∧ ∀ t ∈ Set.Ioo (d1F x) (x * d1F x),
        ∃ d : ℝ, HasDerivAt (F (aF x)) d t ∧
          (1 / 2 : ℝ) / t < d ∧ d < (3 / 2 : ℝ) / t := by
    intro x hx
    obtain ⟨a, d₁, hd₁, ht⟩ := hall x hx
    obtain ⟨h0a, hia, hla⟩ := finCongrOneAdd_eval m x (Fin.snoc a d₁)
    have hsat := hw_wit x ⟨Fin.snoc a d₁, by
      refine ⟨by simpa only [Set.mem_ofPred_eq, hla, Fin.snoc_last] using hd₁, fun t ↦ ?_⟩
      by_cases htI : d₁ < t ∧ t < x * d₁
      · right
        obtain ⟨d, hd, hlb, hub⟩ := ht t htI
        have htpos : 0 < t := by linarith [htI.1]
        refine ⟨d, ?_, ?_, ?_⟩
        · simpa only [Set.mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last, hia] using hd
        · simpa only [idxT, idxDr, Fin.snoc_castSucc, Fin.snoc_last, mul_comm t] using
            (div_lt_iff₀ htpos).mp hlb
        · simpa only [idxT, idxDr, Fin.snoc_castSucc, Fin.snoc_last, mul_comm t] using
            (lt_div_iff₀ htpos).mp hub
      · left
        simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last,
          finSnoc_zero, h0a, hla] using htI⟩
    obtain ⟨h0w, hiw, hlw⟩ := finCongrOneAdd_eval m x (w ![x])
    have hd1 : 0 < d1F x := by
      simpa only [Set.mem_ofPred_eq, hlw, d1F] using hsat.1
    refine ⟨hd1, fun t htI ↦ ?_⟩
    rcases hsat.2 t with hout | ⟨d, hd, hlb, hub⟩
    · exact False.elim (hout (by
        simpa only [Set.mem_ofPred_eq, Set.mem_Ioo, Fin.snoc_castSucc, Fin.snoc_last,
          finSnoc_zero, h0w, hlw, d1F] using htI))
    · have htpos : 0 < t := by linarith [htI.1]
      refine ⟨d,
        by simpa only [Set.mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last, hiw, aF] using hd,
        (div_lt_iff₀ htpos).mpr (by
          simpa only [idxT, idxDr, Fin.snoc_castSucc, Fin.snoc_last, mul_comm t] using hlb),
        (lt_div_iff₀ htpos).mpr (by
          simpa only [idxT, idxDr, Fin.snoc_castSucc, Fin.snoc_last, mul_comm t] using hub)⟩
  let Φ : ℝ → ℝ := fun x ↦ F (aF x) ((x / 2) * d1F x) - F (aF x) (2 * d1F x)
  have hΦ_def : D_anStar.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ Φ (x 0)) := by
    have hhalf : D_anStar.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ (x 0 / 2) * d1F (x 0)) :=
      (((isDefinableFun_proj_anStar (n := 1) 0).mul
        (isDefinableFun_const_anStar 1 (1 / 2 : ℝ))).mul hd1F_def).congr fun _ _ ↦ by ring
    have h1 := isDefinableFun_comp_snoc_anStar hF haF_def hhalf
    have h2 := isDefinableFun_comp_snoc_anStar hF haF_def
      ((isDefinableFun_const_anStar 1 2).mul hd1F_def)
    exact h1.sub h2
  refine not_log_bounds_of_isPuiseuxAtTop
    (isPuiseuxAtTop_of_definable_anStar hΦ_def) fun x hx ↦ ?_
  obtain ⟨hd1, hI⟩ := hw_prop x hx
  have hsub : Set.Icc (2 * d1F x) ((x / 2) * d1F x) ⊆ Set.Ioo (d1F x) (x * d1F x) :=
    fun t ht ↦ ⟨by linarith [ht.1], by nlinarith [ht.2]⟩
  have hle_end : 2 * d1F x ≤ (x / 2) * d1F x := by nlinarith
  have hlog_eq : Real.log ((x / 2) * d1F x) - Real.log (2 * d1F x) = Real.log (x / 4) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp; ring
  constructor
  · let H₁ : ℝ → ℝ := fun t ↦ F (aF x) t - (1 / 2 : ℝ) * Real.log t
    have hH₁_mono : MonotoneOn H₁ (Set.Icc (2 * d1F x) ((x / 2) * d1F x)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · intro t ht
        obtain ⟨_, hd, _, _⟩ := hI t (hsub ht)
        have htpos : 0 < t := by linarith [ht.1]
        exact (hd.fun_sub
          ((Real.hasDerivAt_log htpos.ne').const_mul _)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        obtain ⟨_, hd, _, _⟩ := hI t (hsub ⟨ht.1.le, ht.2.le⟩)
        have htpos : 0 < t := by linarith [ht.1]
        exact (hd.fun_sub ((Real.hasDerivAt_log htpos.ne').const_mul
          _)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        obtain ⟨d, hd, hlb, _⟩ := hI t (hsub ⟨ht.1.le, ht.2.le⟩)
        have htpos : 0 < t := by linarith [ht.1]
        have hhd : HasDerivAt H₁ (d - (1 / 2 : ℝ) / t) t := by
          have h3 := hd.fun_sub ((Real.hasDerivAt_log htpos.ne').const_mul (1 / 2 : ℝ))
          rwa [← div_eq_mul_inv (1 / 2 : ℝ) t] at h3
        rw [hhd.deriv]
        linarith
    have h1 := hH₁_mono ⟨le_rfl, hle_end⟩ ⟨hle_end, le_rfl⟩ hle_end
    dsimp only [H₁, Φ] at h1 ⊢
    linarith [hlog_eq]
  · let H₂ : ℝ → ℝ := fun t ↦ (3 / 2 : ℝ) * Real.log t - F (aF x) t
    have hH₂_mono : MonotoneOn H₂ (Set.Icc (2 * d1F x) ((x / 2) * d1F x)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · intro t ht
        obtain ⟨_, hd, _, _⟩ := hI t (hsub ht)
        have htpos : 0 < t := by linarith [ht.1]
        exact (((Real.hasDerivAt_log htpos.ne').const_mul _).fun_sub
          hd).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        obtain ⟨_, hd, _, _⟩ := hI t (hsub ⟨ht.1.le, ht.2.le⟩)
        have htpos : 0 < t := by linarith [ht.1]
        exact (((Real.hasDerivAt_log htpos.ne').const_mul _).fun_sub
          hd).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        obtain ⟨d, hd, _, hub⟩ := hI t (hsub ⟨ht.1.le, ht.2.le⟩)
        have htpos : 0 < t := by linarith [ht.1]
        have hhd : HasDerivAt H₂ ((3 / 2 : ℝ) / t - d) t := by
          have h3 := ((Real.hasDerivAt_log htpos.ne').const_mul (3 / 2 : ℝ)).fun_sub hd
          rwa [← div_eq_mul_inv (3 / 2 : ℝ) t] at h3
        rw [hhd.deriv]
        linarith
    have h2 := hH₂_mono ⟨le_rfl, hle_end⟩ ⟨hle_end, le_rfl⟩ hle_end
    dsimp only [H₂, Φ] at h2 ⊢
    linarith [hlog_eq]

end Real
