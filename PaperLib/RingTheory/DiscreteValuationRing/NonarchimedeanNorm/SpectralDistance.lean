/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.DiscreteValuationRing.NonarchimedeanNorm.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Spectral Distances, Quotient Norms, and Empirical Spectral Measures

Theory (under standard Lean axioms) of quotient non-Archimedean norms, unconditional joint
diagonalizability over
trivially valued fields, weight shifts, `d_p`/`d_∞` spectral distances, and spectral measures.

## Main declarations

- `NonarchimedeanNorm.quotient`, `NonarchimedeanNorm.exists_lift_quotient_eq`,
  `NonarchimedeanNorm.quotient_apply_ge`, `NonarchimedeanNorm.toFiltration_quotient`: quotient norm.
- `NonarchimedeanNorm.exists_jointly_diagonalizes_trivAddVal`: unconditional joint diagonalization.
- `NonarchimedeanNorm.shift`, `NonarchimedeanNorm.shift_zero`, `NonarchimedeanNorm.shift_add`,
  `NonarchimedeanNorm.diagonalizes_shift`, `NonarchimedeanNorm.relativeWeightMultiset_shift_left`,
  `NonarchimedeanNorm.relativeWeightMultiset_shift_right`: additive shift by a real constant.
- `NonarchimedeanNorm.spectralDist`, `NonarchimedeanNorm.spectralSupDist`,
  `NonarchimedeanNorm.spectralDist_eq_zero_iff`, `NonarchimedeanNorm.spectralSupDist_triangle`,
  `NonarchimedeanNorm.spectralSupDist_eq_zero_iff`, `NonarchimedeanNorm.tendsto_spectralDist_atTop`,
  `NonarchimedeanNorm.spectralDist_le_spectralSupDist`,
  `NonarchimedeanNorm.spectralDist_mono_exponent`,
  `NonarchimedeanNorm.spectralDist_triangle_of_common_basis`,
  `NonarchimedeanNorm.quotient_spectralSupDist_le`: `d_p` and `d_∞` spectral distances.
- `NonarchimedeanNorm.spectralMeasure`, `NonarchimedeanNorm.isProbabilityMeasure_spectralMeasure`,
  `NonarchimedeanNorm.support_spectralMeasure_subset_Icc`,
  `NonarchimedeanNorm.integral_abs_rpow_spectralMeasure`,
  `NonarchimedeanNorm.integral_abs_sub_rpow_spectralMeasure`: empirical spectral measure.
- `NonarchimedeanNorm.shearBasisComplex`, `NonarchimedeanNorm.jointBasisComplex`,
  `NonarchimedeanNorm.witness_noncommuting_filtrations_spectralDist`,
  `NonarchimedeanNorm.witness_spectralDist_subtriangle_sharpness`,
  `NonarchimedeanNorm.witness_quotient_spectralSupDist_strict`: concrete witnesses on `Fin 2 → ℂ`.
-/

@[expose] public section

namespace NonarchimedeanNorm

/-! ### Quotient non-Archimedean norms and unconditional joint diagonalizability -/

section TrivAddVal

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

private lemma finite_range_of_trivAddVal [Module.Finite F V]
    (χ : NonarchimedeanNorm (trivAddVal F) V) : (Set.range χ).Finite := by
  obtain ⟨b, hb⟩ := exists_diagonalizes_trivAddVal χ
  refine (Set.Finite.insert ⊤ (Set.finite_range fun i ↦ χ (b i))).subset fun _ ⟨s, hs_eq⟩ ↦ ?_
  subst hs_eq; by_cases hs : s = 0
  · subst hs; simp
  · by_cases hd : Module.finrank F V = 0
    · have := Module.finrank_zero_iff.mp hd; exact (hs (Subsingleton.elim s 0)).elim
    · have : Nonempty (Fin (Module.finrank F V)) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
      obtain ⟨i₀, hi₀⟩ := exists_eq_iInf_withTop (fun i ↦ trivAddVal F (b.repr s i) + χ (b i))
      have hval : χ s = trivAddVal F (b.repr s i₀) + χ (b i₀) := by rw [hb s, ← hi₀]
      have hci₀ : b.repr s i₀ ≠ 0 := fun h0 ↦
        hs (χ.map_eq_top_iff.mp (by rw [hval, h0, trivAddVal_zero, top_add]))
      rw [trivAddVal_of_ne_zero hci₀, zero_add] at hval
      exact Set.mem_insert_of_mem _ ⟨i₀, hval.symm⟩

private lemma exists_fiber_ciSup_eq [Module.Finite F V]
    (χ : NonarchimedeanNorm (trivAddVal F) V) (q : V →ₗ[F] W) (hq : Function.Surjective q) (w : W) :
    (∃ v : V, q v = w ∧ χ v = ⨆ u : {u : V // q u = w}, χ u.1) ∧
      BddAbove (Set.range fun u : {u : V // q u = w} ↦ χ u.1) := by
  let f : {u : V // q u = w} → WithTop ℝ := fun u ↦ χ u.1
  obtain ⟨v₀, hv₀⟩ := hq w; have : Nonempty {u : V // q u = w} := ⟨⟨v₀, hv₀⟩⟩
  have hfin : (Set.range f).Finite :=
    (finite_range_of_trivAddVal χ).subset (Set.range_comp_subset_range _ χ)
  have hne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr (Set.range_nonempty f)
  have hbdd : BddAbove (Set.range f) :=
    ⟨hfin.toFinset.max' hne, fun _ hr ↦ Finset.le_max' _ _ (hfin.mem_toFinset.mpr hr)⟩
  obtain ⟨⟨v, hvq⟩, hvm⟩ := hfin.mem_toFinset.mp (Finset.max'_mem _ hne)
  exact ⟨⟨v, hvq, hvm.trans (le_antisymm
    (ciSup_le fun u ↦ Finset.le_max' _ _ (hfin.mem_toFinset.mpr ⟨u, rfl⟩))
    (hvm.symm.le.trans (le_ciSup hbdd ⟨v, hvq⟩))).symm⟩, hbdd⟩

private lemma fiber_ciSup_zero [Module.Finite F V]
    (χ : NonarchimedeanNorm (trivAddVal F) V) (q : V →ₗ[F] W) (hq : Function.Surjective q) :
    (⨆ v : {v : V // q v = 0}, χ v.1) = ⊤ :=
  top_unique (by simpa using le_ciSup (exists_fiber_ciSup_eq χ q hq 0).2 ⟨0, q.map_zero⟩)

/-- The quotient non-Archimedean norm `w ↦ ⨆ v : {v : V // q v = w}, χ v.1` along surjective `q`. -/
noncomputable def quotient [Module.Finite F V]
    (χ : NonarchimedeanNorm (trivAddVal F) V) (q : V →ₗ[F] W) (hq : Function.Surjective q) :
    NonarchimedeanNorm (trivAddVal F) W where
  toFun w := ⨆ v : {v : V // q v = w}, χ v.1
  map_zero' := by exact fiber_ciSup_zero χ q hq
  map_eq_top_iff' w := by
    obtain ⟨⟨v, hvq, hv⟩, _⟩ := exists_fiber_ciSup_eq χ q hq w
    exact ⟨fun htop ↦ by rw [← hv] at htop; rw [← hvq, χ.map_eq_top_iff.mp htop, q.map_zero],
      fun hw ↦ hw ▸ fiber_ciSup_zero χ q hq⟩
  map_smul' a w := by
    by_cases ha : a = 0
    · subst ha; rw [zero_smul, trivAddVal_zero, top_add]; exact fiber_ciSup_zero χ q hq
    · rw [trivAddVal_of_ne_zero ha, zero_add]
      have hle {c : F} (hc : c ≠ 0) (y : W) :
          (⨆ u : {u : V // q u = y}, χ u.1) ≤ ⨆ u : {u : V // q u = c • y}, χ u.1 := by
        obtain ⟨⟨v, hvq, hv⟩, _⟩ := exists_fiber_ciSup_eq χ q hq y
        rw [← hv, show χ v = χ (c • v) by rw [χ.map_smul, trivAddVal_of_ne_zero hc, zero_add]]
        exact le_ciSup (exists_fiber_ciSup_eq χ q hq (c • y)).2 ⟨c • v, by rw [q.map_smul, hvq]⟩
      exact le_antisymm ((hle (inv_ne_zero ha) (a • w)).trans_eq (by rw [inv_smul_smul₀ ha]))
        (hle ha w)
  min_le_map_add' w₁ w₂ := by
    obtain ⟨⟨v₁, rfl, hv₁⟩, _⟩ := exists_fiber_ciSup_eq χ q hq w₁
    obtain ⟨⟨v₂, rfl, hv₂⟩, _⟩ := exists_fiber_ciSup_eq χ q hq w₂
    exact (hv₁ ▸ hv₂ ▸ χ.min_le_map_add v₁ v₂).trans
      (le_ciSup (exists_fiber_ciSup_eq χ q hq (q v₁ + q v₂)).2 ⟨v₁ + v₂, q.map_add v₁ v₂⟩)

lemma quotient_def [Module.Finite F V] (χ : NonarchimedeanNorm (trivAddVal F) V)
    (q : V →ₗ[F] W) (hq : Function.Surjective q) (w : W) :
    χ.quotient q hq w = ⨆ v : {v : V // q v = w}, χ v.1 := rfl

/-- Every vector `w : W` admits a lift `v : V` along `q` attaining `χ v = χ.quotient q hq w`. -/
theorem exists_lift_quotient_eq [Module.Finite F V] (χ : NonarchimedeanNorm (trivAddVal F) V)
    (q : V →ₗ[F] W) (hq : Function.Surjective q) (w : W) :
    ∃ v : V, q v = w ∧ χ v = χ.quotient q hq w := (exists_fiber_ciSup_eq χ q hq w).1

/-- The quotient norm of `q v` is bounded below by `χ v`. -/
theorem quotient_apply_ge [Module.Finite F V] (χ : NonarchimedeanNorm (trivAddVal F) V)
    (q : V →ₗ[F] W) (hq : Function.Surjective q) (v : V) : χ v ≤ χ.quotient q hq (q v) :=
  le_ciSup (exists_fiber_ciSup_eq χ q hq (q v)).2 ⟨v, rfl⟩

@[simp, grind =] lemma quotient_le_iff [Module.Finite F V]
    (χ : NonarchimedeanNorm (trivAddVal F) V) (q : V →ₗ[F] W) (hq : Function.Surjective q)
    {w : W} {c : WithTop ℝ} : χ.quotient q hq w ≤ c ↔ ∀ v : V, q v = w → χ v ≤ c :=
  ⟨fun h v hv ↦ (hv ▸ quotient_apply_ge χ q hq v).trans h, fun h ↦ by
    obtain ⟨v, rfl, hv⟩ := exists_lift_quotient_eq χ q hq w; exact hv ▸ h v rfl⟩

/-- The filtration of `χ.quotient q hq` is the additive-subgroup image of `χ.toFiltration`. -/
@[simp, grind =] theorem toFiltration_quotient [Module.Finite F V]
    (χ : NonarchimedeanNorm (trivAddVal F) V) (q : V →ₗ[F] W) (hq : Function.Surjective q)
    (l : ℝ) : (χ.quotient q hq).toFiltration l = (χ.toFiltration l).map q.toAddMonoidHom := by
  ext w; simp only [mem_toFiltration_iff, AddSubgroup.mem_map, LinearMap.toAddMonoidHom_coe]
  exact ⟨fun hw ↦ by obtain ⟨v, hvq, hv⟩ := exists_lift_quotient_eq χ q hq w
                     exact ⟨v, hv.symm ▸ hw, hvq⟩,
    fun ⟨v, hv, hvq⟩ ↦ hvq ▸ hv.trans (quotient_apply_ge χ q hq v)⟩

private def restrictSubmodule {v : AddValuation F (WithTop ℝ)}
    (χ : NonarchimedeanNorm v V) (S : Submodule F V) : NonarchimedeanNorm v S :=
  ⟨fun x ↦ χ x.1, χ.map_zero, fun x ↦ by simp [χ.map_eq_top_iff],
    fun a x ↦ χ.map_smul a x.1, fun x y ↦ χ.min_le_map_add x.1 y.1⟩

/-- **Unconditional joint diagonalizability over trivially valued fields**: any two additive
non-Archimedean norms over `(F, trivAddVal F)` admit a common diagonalizing basis. -/
theorem exists_jointly_diagonalizes_trivAddVal [Module.Finite F V]
    (χ₁ χ₂ : NonarchimedeanNorm (trivAddVal F) V) : IsJointlyDiagonalizable χ₁ χ₂ := by
  suffices h : ∀ (n : ℕ) (E : Type _) [AddCommGroup E] [Module F E] [Module.Finite F E]
      (_ : Module.finrank F E = n) (ψ₁ ψ₂ : NonarchimedeanNorm (trivAddVal F) E),
      ∃ b : Module.Basis (Fin n) F E, ψ₁.Diagonalizes b ∧ ψ₂.Diagonalizes b from
    h (Module.finrank F V) V rfl χ₁ χ₂
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E _ _ _ hdim ψ₁ ψ₂; by_cases h0 : n = 0
    · subst h0; have := Module.finrank_zero_iff.mp hdim
      exact ⟨Module.Basis.empty E, fun s ↦ by rw [Subsingleton.elim s 0, ψ₁.map_zero]; simp,
        fun s ↦ by rw [Subsingleton.elim s 0, ψ₂.map_zero]; simp⟩
    · obtain ⟨b₁, hb₁⟩ := exists_diagonalizes_trivAddVal ψ₁
      have : Nonempty (Fin (Module.finrank F E)) := Fin.pos_iff_nonempty.mp (by omega)
      let m₁ : WithTop ℝ := ⨅ i, ψ₁ (b₁ i)
      obtain ⟨i₀, hi₀' : ψ₁ (b₁ i₀) = m₁⟩ := exists_eq_iInf_withTop (fun i ↦ ψ₁ (b₁ i))
      have hm₁_ne : m₁ ≠ ⊤ := hi₀' ▸ ψ₁.map_ne_top_iff.mpr (b₁.ne_zero i₀)
      have hm₁_le (x : E) : m₁ ≤ ψ₁ x := (hb₁ x).symm ▸ (le_iInf_withTop_iff _ _).mpr fun i ↦
        (iInf_withTop_le (fun j ↦ ψ₁ (b₁ j)) i).trans (le_add_of_nonneg_left (trivAddVal_nonneg _))
      let W₁ : Submodule F E :=
        { carrier := {x : E | m₁ < ψ₁ x}
          zero_mem' := by change m₁ < ψ₁ 0; rw [ψ₁.map_zero, lt_top_iff_ne_top]; exact hm₁_ne
          add_mem' := fun hx hy ↦ lt_of_lt_of_le (lt_min hx hy) (ψ₁.min_le_map_add _ _)
          smul_mem' := fun c x hx ↦ by
            change m₁ < ψ₁ (c • x); by_cases hc : c = 0
            · subst hc; simp [lt_top_iff_ne_top, hm₁_ne]
            · simpa [ψ₁.map_smul, trivAddVal_of_ne_zero hc] using hx }
      have hW₁_ne : W₁ ≠ ⊤ := fun ht ↦ by
        have hm : b₁ i₀ ∈ W₁ := ht.symm ▸ Submodule.mem_top
        change m₁ < ψ₁ (b₁ i₀) at hm; exact lt_irrefl m₁ (hi₀' ▸ hm)
      obtain ⟨bW, hbW₁, hbW₂⟩ := ih (Module.finrank F W₁) (hdim ▸ Submodule.finrank_lt hW₁_ne)
        W₁ rfl (restrictSubmodule ψ₁ W₁) (restrictSubmodule ψ₂ W₁)
      have hq : Function.Surjective W₁.mkQ := Submodule.mkQ_surjective W₁
      obtain ⟨bQ, hbQ⟩ := exists_diagonalizes_trivAddVal (ψ₂.quotient W₁.mkQ hq)
      choose u huq huψ₂ using fun j ↦ exists_lift_quotient_eq ψ₂ W₁.mkQ hq (bQ j)
      let f := Sum.elim (fun i : Fin (Module.finrank F W₁) ↦ (bW i).1) u
      have hli : LinearIndependent F f := by
        rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fintype.sum_sum_type] at hg
        have hmap := (congrArg W₁.mkQ hg).trans W₁.mkQ.map_zero
        rw [map_add, map_sum, map_sum, Finset.sum_eq_zero fun i _ ↦ by
          dsimp only [f, Sum.elim_inl]; rw [LinearMap.map_smul, Submodule.mkQ_apply,
            (Submodule.Quotient.mk_eq_zero W₁).mpr (bW i).2, smul_zero], zero_add] at hmap
        have hginr : ∀ j, g (Sum.inr j) = 0 :=
          Fintype.linearIndependent_iff.mp bQ.linearIndependent (fun j ↦ g (Sum.inr j))
            (by simpa [f, LinearMap.map_smul, huq] using hmap)
        have hright : ∑ j, g (Sum.inr j) • f (Sum.inr j) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [hginr j]
        rw [hright, add_zero] at hg
        exact Sum.rec (Fintype.linearIndependent_iff.mp bW.linearIndependent _
          (Subtype.ext (by simpa [f, Submodule.coe_sum] using hg))) hginr
      have hcard : Fintype.card (Fin (Module.finrank F W₁) ⊕ Fin (Module.finrank F (E ⧸ W₁))) =
          Module.finrank F E := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm,
          Submodule.finrank_quotient_add_finrank W₁]
      let bSum := basisOfLinearIndependentOfCardEqFinrank' f hli hcard
      have hbSum (k) : bSum k = f k :=
        congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' f hli hcard) k
      have hle_bSum (ψ : NonarchimedeanNorm (trivAddVal F) E) (s : E) :
          (⨅ k, trivAddVal F (bSum.repr s k) + ψ (bSum k)) ≤ ψ s := by
        conv_rhs => rw [← bSum.sum_repr s]
        exact ψ.le_map_sum Finset.univ _ fun k _ ↦ ψ.map_smul _ _ ▸ iInf_withTop_le _ k
      have hboth (s : E) : (ψ₁ s ≤ ⨅ k, trivAddVal F (bSum.repr s k) + ψ₁ (bSum k)) ∧
          (ψ₂ s ≤ ⨅ k, trivAddVal F (bSum.repr s k) + ψ₂ (bSum k)) := by
        let w : W₁ := ∑ i, bSum.repr s (Sum.inl i) • bW i
        let uPart : E := ∑ j, bSum.repr s (Sum.inr j) • u j
        have hs_decomp : s = w.1 + uPart := by
          conv_lhs => rw [← bSum.sum_repr s, Fintype.sum_sum_type]
          simp [w, uPart, hbSum, f]
        have hw_repr (i) : bW.repr w i = bSum.repr s (Sum.inl i) := by
          simp [w, map_sum, Finsupp.single_apply]
        have hqu : W₁.mkQ uPart = ∑ j, bSum.repr s (Sum.inr j) • bQ j := by simp [uPart, huq]
        refine ⟨?_, ?_⟩
        · by_cases hall : ∀ j, bSum.repr s (Sum.inr j) = 0
          · have hu0 : uPart = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [hall j]
            have hψ₁s : ψ₁ s = ⨅ i, trivAddVal F (bW.repr w i) + ψ₁ (bW i).1 :=
              (hs_decomp.trans (by rw [hu0, add_zero])) ▸ hbW₁ w
            rw [hψ₁s, le_iInf_withTop_iff]; rintro (i | j)
            · rw [← hw_repr i, hbSum]; exact iInf_withTop_le _ i
            · rw [hall j, trivAddVal_zero, top_add]; exact le_top
          · push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
            have hu_le : ψ₁ uPart ≤ m₁ := not_lt.mp fun hmem ↦
              hj₀ (Fintype.linearIndependent_iff.mp bQ.linearIndependent _
                (hqu ▸ Submodule.mkQ_apply W₁ uPart ▸
                  (Submodule.Quotient.mk_eq_zero W₁).mpr hmem) j₀)
            have hs_eq : ψ₁ s = ψ₁ uPart :=
              hs_decomp ▸ ψ₁.map_add_eq_right_of_lt (lt_of_le_of_lt hu_le w.2)
            exact (le_iInf_withTop_iff _ _).mpr fun k ↦ (hs_eq.le.trans hu_le).trans
              ((hm₁_le (bSum k)).trans (le_add_of_nonneg_left (trivAddVal_nonneg _)))
        · have hqs_eq : W₁.mkQ s = ∑ j, bSum.repr s (Sum.inr j) • bQ j := by
            conv_lhs => rw [hs_decomp]
            rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W₁).mpr w.2,
              zero_add, hqu]
          have hq_repr (j) : bQ.repr (W₁.mkQ s) j = bSum.repr s (Sum.inr j) := by
            rw [hqs_eq]; simp [map_sum, Finsupp.single_apply]
          have hs_le_Q := quotient_apply_ge ψ₂ W₁.mkQ hq s
          have hQ_le_u : (ψ₂.quotient W₁.mkQ hq) (W₁.mkQ s) ≤ ψ₂ uPart :=
            ψ₂.le_map_sum Finset.univ _ fun j _ ↦ by
              rw [ψ₂.map_smul, huψ₂ j, ← hq_repr j, hbQ (W₁.mkQ s)]; exact iInf_withTop_le _ j
          have hs_le_w : ψ₂ s ≤ ψ₂ w.1 := by
            have hsub := ψ₂.min_le_map_sub s uPart
            rwa [min_eq_left (hs_le_Q.trans hQ_le_u),
              (eq_sub_iff_add_eq.mpr hs_decomp.symm).symm] at hsub
          rw [le_iInf_withTop_iff]; rintro (i | j)
          · have hW₂ : ψ₂ w.1 = ⨅ k, trivAddVal F (bW.repr w k) + ψ₂ (bW k).1 := hbW₂ w
            rw [hbSum, ← hw_repr i]; exact hs_le_w.trans (hW₂ ▸ iInf_withTop_le _ i)
          · rw [hbSum]; change ψ₂ s ≤ trivAddVal F (bSum.repr s (Sum.inr j)) + ψ₂ (u j)
            rw [huψ₂ j, ← hq_repr j]; exact hs_le_Q.trans (hbQ (W₁.mkQ s) ▸ iInf_withTop_le _ j)
      let eIdx := Fintype.equivFinOfCardEq (hcard.trans hdim)
      exact ⟨bSum.reindex eIdx,
        diagonalizes_reindex (fun s ↦ le_antisymm (hboth s).1 (hle_bSum ψ₁ s)) eIdx,
        diagonalizes_reindex (fun s ↦ le_antisymm (hboth s).2 (hle_bSum ψ₂ s)) eIdx⟩

end TrivAddVal

/-! ### Shift operation, spectral `d_p`/`d_∞` distances, and empirical spectral measure -/

section GeneralValuation

variable {F V : Type*} [Field F] {v : AddValuation F (WithTop ℝ)} [AddCommGroup V] [Module F V]

private lemma untopD_le_iff {x y : WithTop ℝ} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    x.untopD 0 ≤ y.untopD 0 ↔ x ≤ y := by lift x to ℝ using hx; lift y to ℝ using hy; simp

private lemma eq_of_untopD_eq {χ₁ χ₂ : NonarchimedeanNorm v V} {s : V} (hs : s ≠ 0)
    (h : (χ₁ s).untopD 0 = (χ₂ s).untopD 0) : χ₁ s = χ₂ s :=
  le_antisymm ((untopD_le_iff (χ₁.map_ne_top_iff.mpr hs) (χ₂.map_ne_top_iff.mpr hs)).mp h.le)
    ((untopD_le_iff (χ₂.map_ne_top_iff.mpr hs) (χ₁.map_ne_top_iff.mpr hs)).mp h.ge)

private lemma subsingleton_of_basis_finrank_zero {b : Module.Basis (Fin (Module.finrank F V)) F V}
    (hd : Module.finrank F V = 0) : Subsingleton V :=
  have := Module.Finite.of_basis b; Module.finrank_zero_iff.mp hd

/-- Additive shift `s ↦ χ s + (c : WithTop ℝ)` of a non-Archimedean norm by `c : ℝ`. -/
noncomputable def shift (χ : NonarchimedeanNorm v V) (c : ℝ) : NonarchimedeanNorm v V where
  toFun s := χ s + (c : WithTop ℝ)
  map_zero' := by simp
  map_eq_top_iff' s := by simp
  map_smul' a s := by rw [χ.map_smul, add_assoc]
  min_le_map_add' x y := (Monotone.map_min fun _ _ h ↦ add_le_add_left h (c : WithTop ℝ)).symm ▸
    add_le_add_left (χ.min_le_map_add x y) (c : WithTop ℝ)

lemma shift_def (χ : NonarchimedeanNorm v V) (c : ℝ) (s : V) :
    χ.shift c s = χ s + (c : WithTop ℝ) := rfl

@[simp, grind =] lemma shift_apply (χ : NonarchimedeanNorm v V) (c : ℝ) (s : V) :
    χ.shift c s = χ s + (c : WithTop ℝ) := rfl

private lemma untopD_shift_of_ne_zero (χ : NonarchimedeanNorm v V) (c : ℝ) {s : V} (hs : s ≠ 0) :
    (χ.shift c s).untopD 0 = (χ s).untopD 0 + c := by
  have hx := χ.map_ne_top_iff.mpr hs; rw [shift_apply]
  lift χ s to ℝ using hx with r; simp [← WithTop.coe_add]

/-- Shifting a norm by `0` leaves it unchanged. -/
@[simp, grind =] theorem shift_zero (χ : NonarchimedeanNorm v V) : χ.shift 0 = χ := by ext; simp

/-- Consecutive shifts compose by adding the shift constants. -/
@[simp, grind =] theorem shift_add (χ : NonarchimedeanNorm v V) (c₁ c₂ : ℝ) :
    (χ.shift c₁).shift c₂ = χ.shift (c₁ + c₂) := by ext s; simp [add_assoc, ← WithTop.coe_add]

/-- A finite basis diagonalizes `χ.shift c` if and only if it diagonalizes `χ`. -/
theorem diagonalizes_shift (χ : NonarchimedeanNorm v V) {ι : Type*} [Finite ι]
    (b : Module.Basis ι F V) (c : ℝ) : (χ.shift c).Diagonalizes b ↔ χ.Diagonalizes b := by
  have hiInf (f : ι → WithTop ℝ) :
      (⨅ i, (f i + (c : WithTop ℝ))) = (⨅ i, f i) + (c : WithTop ℝ) := by
    simpa [add_comm] using iInf_withTop_const_add (c : WithTop ℝ) f
  have hinj {x y : WithTop ℝ} : x + (c : WithTop ℝ) = y + (c : WithTop ℝ) ↔ x = y := by
    cases x <;> cases y <;> simp [← WithTop.coe_add]
  simp only [diagonalizes_iff, shift_apply, ← add_assoc, hiInf, hinj]

/-- Shifting the first norm by `c` translates every entry of `relativeWeightMultiset` by `+ c`. -/
theorem relativeWeightMultiset_shift_left {χ₁ χ₂ : NonarchimedeanNorm v V}
    (h : IsJointlyDiagonalizable χ₁ χ₂) (c : ℝ) :
    relativeWeightMultiset (χ₁.shift c) χ₂ = (relativeWeightMultiset χ₁ χ₂).map (· + c) := by
  obtain ⟨b, hb₁, hb₂⟩ := h
  rw [relativeWeightMultiset_eq_of_diagonalizes ((diagonalizes_shift χ₁ b c).mpr hb₁) hb₂,
    relativeWeightMultiset_eq_of_diagonalizes hb₁ hb₂,
    relativeWeightMultisetOfBasis_def, relativeWeightMultisetOfBasis_def, Multiset.map_map]
  congr 1; ext i; rw [Function.comp_apply, untopD_shift_of_ne_zero χ₁ c (b.ne_zero i)]; ring

/-- Shifting the second norm by `c` translates every entry of `relativeWeightMultiset` by `- c`. -/
theorem relativeWeightMultiset_shift_right {χ₁ χ₂ : NonarchimedeanNorm v V}
    (h : IsJointlyDiagonalizable χ₁ χ₂) (c : ℝ) :
    relativeWeightMultiset χ₁ (χ₂.shift c) = (relativeWeightMultiset χ₁ χ₂).map (· - c) := by
  obtain ⟨b, hb₁, hb₂⟩ := h
  rw [relativeWeightMultiset_eq_of_diagonalizes hb₁ ((diagonalizes_shift χ₂ b c).mpr hb₂),
    relativeWeightMultiset_eq_of_diagonalizes hb₁ hb₂,
    relativeWeightMultisetOfBasis_def, relativeWeightMultisetOfBasis_def, Multiset.map_map]
  congr 1; ext i; rw [Function.comp_apply, untopD_shift_of_ne_zero χ₂ c (b.ne_zero i)]; ring

/-- The `L^p` spectral distance `d_p(χ₁, χ₂)` (`0` when `Module.finrank F V = 0` or `p ≤ 0`). -/
noncomputable def spectralDist (p : ℝ) (χ₁ χ₂ : NonarchimedeanNorm v V) : ℝ :=
  if Module.finrank F V = 0 ∨ p ≤ 0 then 0
  else (((relativeWeightMultiset χ₁ χ₂).map fun w ↦ |w| ^ p).sum / (Module.finrank F V : ℝ)) ^ p⁻¹

lemma spectralDist_def (p : ℝ) (χ₁ χ₂ : NonarchimedeanNorm v V) :
    spectralDist p χ₁ χ₂ = if Module.finrank F V = 0 ∨ p ≤ 0 then 0
      else (((relativeWeightMultiset χ₁ χ₂).map fun w ↦ |w| ^ p).sum /
        (Module.finrank F V : ℝ)) ^ p⁻¹ := rfl

@[simp, grind =] lemma spectralDist_of_finrank_eq_zero (h0 : Module.finrank F V = 0) (p : ℝ)
    (χ₁ χ₂ : NonarchimedeanNorm v V) : spectralDist p χ₁ χ₂ = 0 := by simp [spectralDist_def, h0]

@[simp, grind =] lemma spectralDist_of_nonpos {p : ℝ} (hp : p ≤ 0)
    (χ₁ χ₂ : NonarchimedeanNorm v V) : spectralDist p χ₁ χ₂ = 0 := by simp [spectralDist_def, hp]

/-- The `L^∞` spectral distance `d_∞(χ₁, χ₂)` (`0` when `Module.finrank F V = 0`). -/
noncomputable def spectralSupDist (χ₁ χ₂ : NonarchimedeanNorm v V) : ℝ :=
  if Module.finrank F V = 0 then 0 else max (relativeMaxWeight χ₁ χ₂) (relativeMaxWeight χ₂ χ₁)

lemma spectralSupDist_def (χ₁ χ₂ : NonarchimedeanNorm v V) :
    spectralSupDist χ₁ χ₂ = if Module.finrank F V = 0 then 0
      else max (relativeMaxWeight χ₁ χ₂) (relativeMaxWeight χ₂ χ₁) := rfl

@[simp, grind =] lemma spectralSupDist_of_finrank_eq_zero (h0 : Module.finrank F V = 0)
    (χ₁ χ₂ : NonarchimedeanNorm v V) : spectralSupDist χ₁ χ₂ = 0 := by simp [spectralSupDist, h0]

lemma spectralSupDist_of_finrank_pos (hd : 0 < Module.finrank F V)
    (χ₁ χ₂ : NonarchimedeanNorm v V) :
    spectralSupDist χ₁ χ₂ = max (relativeMaxWeight χ₁ χ₂) (relativeMaxWeight χ₂ χ₁) := by
  simp [spectralSupDist_def, hd.ne']

/-- `spectralDist p χ₁ χ₂` is always nonnegative. -/
theorem spectralDist_nonneg (p : ℝ) (χ₁ χ₂ : NonarchimedeanNorm v V) :
    0 ≤ spectralDist p χ₁ χ₂ := by
  rw [spectralDist_def]; split_ifs
  · exact le_rfl
  · refine Real.rpow_nonneg (div_nonneg (Multiset.sum_nonneg fun _ hx ↦ ?_) (Nat.cast_nonneg _)) _
    obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx; positivity

/-- Basis formula for `spectralDist p χ₁ χ₂` on any finite basis jointly diagonalizing `χ₁, χ₂`. -/
theorem spectralDist_eq_of_diagonalizes {p : ℝ} (hp : 0 < p)
    {χ₁ χ₂ : NonarchimedeanNorm v V} {ι : Type*} [Fintype ι] {b : Module.Basis ι F V}
    (h₁ : χ₁.Diagonalizes b) (h₂ : χ₂.Diagonalizes b) :
    spectralDist p χ₁ χ₂ = ((∑ i : ι, |(χ₁ (b i)).untopD 0 - (χ₂ (b i)).untopD 0| ^ p) /
      (Fintype.card ι : ℝ)) ^ p⁻¹ := by
  have hd : Module.finrank F V = Fintype.card ι := Module.finrank_eq_card_basis b
  by_cases h0 : Fintype.card ι = 0
  · rw [spectralDist_of_finrank_eq_zero (hd.trans h0), h0, Nat.cast_zero, div_zero,
      Real.zero_rpow (inv_ne_zero hp.ne')]
  · rw [spectralDist_def]; split_ifs with h
    · exact h.elim (fun h ↦ absurd (hd.symm.trans h) h0) (fun h ↦ by linarith)
    · rw [relativeWeightMultiset_eq_of_diagonalizes h₁ h₂, relativeWeightMultisetOfBasis_def,
        Multiset.map_map, Finset.sum_eq_multiset_sum, hd]; rfl

/-- `spectralDist p χ χ = 0` for any diagonalizable norm `χ`. -/
theorem spectralDist_self (p : ℝ) {χ : NonarchimedeanNorm v V} (hχ : χ.IsDiagonalizable) :
    spectralDist p χ χ = 0 := by
  by_cases hp : p ≤ 0
  · exact spectralDist_of_nonpos hp χ χ
  · obtain ⟨b, hb⟩ := hχ; rw [spectralDist_eq_of_diagonalizes (lt_of_not_ge hp) hb hb]
    simp [Real.zero_rpow (lt_of_not_ge hp).ne', Real.zero_rpow (inv_ne_zero (lt_of_not_ge hp).ne')]

/-- Symmetry of `spectralDist` for jointly diagonalizable norms. -/
theorem spectralDist_comm (p : ℝ) {χ₁ χ₂ : NonarchimedeanNorm v V}
    (h : IsJointlyDiagonalizable χ₁ χ₂) : spectralDist p χ₁ χ₂ = spectralDist p χ₂ χ₁ := by
  by_cases hp : p ≤ 0
  · rw [spectralDist_of_nonpos hp, spectralDist_of_nonpos hp]
  · obtain ⟨b, hb₁, hb₂⟩ := h
    rw [spectralDist_eq_of_diagonalizes (lt_of_not_ge hp) hb₁ hb₂,
      spectralDist_eq_of_diagonalizes (lt_of_not_ge hp) hb₂ hb₁]
    congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_sub_comm]

/-- For `0 < p` and jointly diagonalizable `χ₁, χ₂`, `spectralDist p χ₁ χ₂ = 0 ↔ χ₁ = χ₂`. -/
theorem spectralDist_eq_zero_iff {p : ℝ} (hp : 0 < p) {χ₁ χ₂ : NonarchimedeanNorm v V}
    (h : IsJointlyDiagonalizable χ₁ χ₂) : spectralDist p χ₁ χ₂ = 0 ↔ χ₁ = χ₂ := by
  obtain ⟨b, hb₁, hb₂⟩ := h; refine ⟨fun h0 ↦ ?_, fun heq ↦ heq ▸ spectralDist_self p ⟨b, hb₁⟩⟩
  by_cases hd : Module.finrank F V = 0
  · have := subsingleton_of_basis_finrank_zero (b := b) hd
    exact ext fun s ↦ by rw [Subsingleton.elim s 0, χ₁.map_zero, χ₂.map_zero]
  · rw [spectralDist_eq_of_diagonalizes hp hb₁ hb₂, Fintype.card_fin] at h0
    have hd_pos : (0 : ℝ) < (Module.finrank F V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hdiv_nn : 0 ≤ (∑ i, |(χ₁ (b i)).untopD 0 - (χ₂ (b i)).untopD 0| ^ p) /
        (Module.finrank F V : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) hd_pos.le
    have hsum0 : ∑ i, |(χ₁ (b i)).untopD 0 - (χ₂ (b i)).untopD 0| ^ p = 0 :=
      (div_eq_zero_iff.mp ((Real.rpow_eq_zero hdiv_nn (inv_ne_zero hp.ne')).mp h0)).resolve_right
        hd_pos.ne'
    refine eq_of_diagonalizes hb₁ hb₂ fun i ↦ eq_of_untopD_eq (b.ne_zero i) ?_
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hsum0 i
      (Finset.mem_univ i)
    exact sub_eq_zero.mp (abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp.ne').mp hi0))

/-- `spectralSupDist χ₁ χ₂` is always nonnegative. -/
theorem spectralSupDist_nonneg (χ₁ χ₂ : NonarchimedeanNorm v V) : 0 ≤ spectralSupDist χ₁ χ₂ := by
  rw [spectralSupDist_def]; split_ifs with hd
  · exact le_rfl
  · have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (Nat.pos_of_ne_zero hd)
    obtain ⟨s₀, hs₀⟩ := exists_ne (0 : V)
    have hge (ψ₁ ψ₂ : NonarchimedeanNorm v V) (hle : (ψ₂ s₀).untopD 0 ≤ (ψ₁ s₀).untopD 0) :
        0 ≤ relativeMaxWeight ψ₁ ψ₂ := by
      rw [relativeMaxWeight_eq_sSup]
      by_cases hb : BddAbove {r : ℝ | ∃ s : V, s ≠ 0 ∧ r = (ψ₁ s).untopD 0 - (ψ₂ s).untopD 0}
      · exact (sub_nonneg.mpr hle).trans (le_csSup hb ⟨s₀, hs₀, rfl⟩)
      · rw [Real.sSup_of_not_bddAbove hb]
    exact (le_total ((χ₂ s₀).untopD 0) ((χ₁ s₀).untopD 0)).elim
      (fun hle ↦ le_max_of_le_left (hge χ₁ χ₂ hle)) (fun hle ↦ le_max_of_le_right (hge χ₂ χ₁ hle))

/-- `spectralSupDist χ χ = 0` unconditionally. -/
@[simp, grind =] theorem spectralSupDist_self (χ : NonarchimedeanNorm v V) :
    spectralSupDist χ χ = 0 := by
  rw [spectralSupDist_def]; split_ifs with hd
  · rfl
  · have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (Nat.pos_of_ne_zero hd)
    obtain ⟨s₀, hs₀⟩ := exists_ne (0 : V)
    have hset : {r : ℝ | ∃ s : V, s ≠ 0 ∧ r = (χ s).untopD 0 - (χ s).untopD 0} = {0} := by
      ext r; simp only [sub_self, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr, fun hr ↦ ⟨s₀, hs₀, hr⟩⟩
    rw [relativeMaxWeight_eq_sSup, hset, csSup_singleton, max_self]

/-- Symmetry of `spectralSupDist`. -/
theorem spectralSupDist_comm (χ₁ χ₂ : NonarchimedeanNorm v V) :
    spectralSupDist χ₁ χ₂ = spectralSupDist χ₂ χ₁ := by
  rw [spectralSupDist_def, spectralSupDist_def, max_comm]

/-- Triangle inequality for `spectralSupDist` on diagonalizable norms. -/
theorem spectralSupDist_triangle {χ₁ χ₂ χ₃ : NonarchimedeanNorm v V}
    (h₁ : χ₁.IsDiagonalizable) (h₂ : χ₂.IsDiagonalizable) (h₃ : χ₃.IsDiagonalizable) :
    spectralSupDist χ₁ χ₃ ≤ spectralSupDist χ₁ χ₂ + spectralSupDist χ₂ χ₃ := by
  by_cases hd : Module.finrank F V = 0
  · simp [hd]
  · have hd_pos : 0 < Module.finrank F V := Nat.pos_of_ne_zero hd
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) hd_pos
    rw [spectralSupDist_of_finrank_pos hd_pos, spectralSupDist_of_finrank_pos hd_pos,
      spectralSupDist_of_finrank_pos hd_pos]
    exact max_le ((relativeMaxWeight_triangle χ₁ χ₂ χ₃ h₁ h₂).trans
        (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((relativeMaxWeight_triangle χ₃ χ₂ χ₁ h₃ h₂).trans
        (by linarith [le_max_right (relativeMaxWeight χ₁ χ₂) (relativeMaxWeight χ₂ χ₁),
          le_max_right (relativeMaxWeight χ₂ χ₃) (relativeMaxWeight χ₃ χ₂)]))

/-- On a nonempty finite joint diagonalizing basis `b`, `spectralSupDist` equals the sup-norm. -/
theorem spectralSupDist_eq_max_abs_of_diagonalizes {χ₁ χ₂ : NonarchimedeanNorm v V}
    {ι : Type*} [Fintype ι] [Nonempty ι] {b : Module.Basis ι F V}
    (h₁ : χ₁.Diagonalizes b) (h₂ : χ₂.Diagonalizes b) :
    spectralSupDist χ₁ χ₂ = Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ |(χ₁ (b i)).untopD 0 - (χ₂ (b i)).untopD 0|) := by
  have hd_pos : 0 < Module.finrank F V := Module.finrank_eq_card_basis b ▸ Fintype.card_pos
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) hd_pos
  rw [spectralSupDist_of_finrank_pos hd_pos, relativeMaxWeight_eq_max'_of_diagonalizes χ₁ χ₂ h₁,
    relativeMaxWeight_eq_max'_of_diagonalizes χ₂ χ₁ h₂]
  refine le_antisymm (max_le (Finset.sup'_le _ _ fun i hi ↦ (le_abs_self _).trans
      (Finset.le_sup' (fun j ↦ |(χ₁ (b j)).untopD 0 - (χ₂ (b j)).untopD 0|) hi))
    (Finset.sup'_le _ _ fun i hi ↦ (le_abs_self _).trans ((abs_sub_comm _ _).le.trans
      (Finset.le_sup' (fun j ↦ |(χ₁ (b j)).untopD 0 - (χ₂ (b j)).untopD 0|) hi))))
    (Finset.sup'_le _ _ fun i hi ↦ ?_)
  rcases le_total ((χ₂ (b i)).untopD 0) ((χ₁ (b i)).untopD 0) with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (Finset.le_sup' (fun j ↦ (χ₁ (b j)).untopD 0 - (χ₂ (b j)).untopD 0) hi).trans
      (le_max_left _ _)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (Finset.le_sup' (fun j ↦ (χ₂ (b j)).untopD 0 - (χ₁ (b j)).untopD 0) hi).trans
      (le_max_right _ _)

/-- For diagonalizable norms `χ₁, χ₂`, `spectralSupDist χ₁ χ₂ = 0` if and only if `χ₁ = χ₂`. -/
theorem spectralSupDist_eq_zero_iff {χ₁ χ₂ : NonarchimedeanNorm v V}
    (h₁ : χ₁.IsDiagonalizable) (h₂ : χ₂.IsDiagonalizable) :
    spectralSupDist χ₁ χ₂ = 0 ↔ χ₁ = χ₂ := by
  refine ⟨fun h0 ↦ ?_, fun heq ↦ heq ▸ spectralSupDist_self χ₁⟩
  obtain ⟨b₁, hb₁⟩ := h₁; obtain ⟨b₂, hb₂⟩ := h₂; by_cases hd : Module.finrank F V = 0
  · have := subsingleton_of_basis_finrank_zero (b := b₁) hd
    exact ext fun s ↦ by rw [Subsingleton.elim s 0, χ₁.map_zero, χ₂.map_zero]
  · rw [spectralSupDist_of_finrank_pos (Nat.pos_of_ne_zero hd)] at h0
    refine ext fun s ↦ ?_; by_cases hs : s = 0
    · rw [hs, χ₁.map_zero, χ₂.map_zero]
    · have hd₁ := (le_csSup (bddAbove_relDiff_of_diagonalizes χ₁ χ₂ hb₁) ⟨s, hs, rfl⟩).trans
        (relativeMaxWeight_eq_sSup χ₁ χ₂ ▸ (le_max_left _ _).trans h0.le)
      have hd₂ := (le_csSup (bddAbove_relDiff_of_diagonalizes χ₂ χ₁ hb₂) ⟨s, hs, rfl⟩).trans
        (relativeMaxWeight_eq_sSup χ₂ χ₁ ▸ (le_max_right _ _).trans h0.le)
      exact eq_of_untopD_eq hs (by linarith)

/-- `spectralDist p χ₁ χ₂ ≤ spectralSupDist χ₁ χ₂` for jointly diagonalizable `χ₁, χ₂`. -/
theorem spectralDist_le_spectralSupDist (p : ℝ) {χ₁ χ₂ : NonarchimedeanNorm v V}
    (h : IsJointlyDiagonalizable χ₁ χ₂) : spectralDist p χ₁ χ₂ ≤ spectralSupDist χ₁ χ₂ := by
  by_cases hd : Module.finrank F V = 0
  · rw [spectralDist_of_finrank_eq_zero hd]; exact spectralSupDist_nonneg χ₁ χ₂
  · by_cases hp : p ≤ 0
    · rw [spectralDist_of_nonpos hp]; exact spectralSupDist_nonneg χ₁ χ₂
    · push Not at hp; obtain ⟨b, hb₁, hb₂⟩ := h
      have hne : Nonempty (Fin (Module.finrank F V)) :=
        Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
      rw [spectralDist_eq_of_diagonalizes hp hb₁ hb₂, Fintype.card_fin,
        spectralSupDist_eq_max_abs_of_diagonalizes hb₁ hb₂]
      let M := Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ |(χ₁ (b i)).untopD 0 - (χ₂ (b i)).untopD 0|)
      have hle_M (i) : |(χ₁ (b i)).untopD 0 - (χ₂ (b i)).untopD 0| ≤ M :=
        Finset.le_sup' (fun j ↦ |(χ₁ (b j)).untopD 0 - (χ₂ (b j)).untopD 0|) (Finset.mem_univ i)
      have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hle_M hne.some)
      have hd_pos : (0 : ℝ) < (Module.finrank F V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      have hdiv_le : (∑ i, |(χ₁ (b i)).untopD 0 - (χ₂ (b i)).untopD 0| ^ p) /
          (Module.finrank F V : ℝ) ≤ M ^ p := (div_le_iff₀ hd_pos).mpr <|
        (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hle_M i)
          hp.le).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_comm])
      have hsum_nn : 0 ≤ (∑ i, |(χ₁ (b i)).untopD 0 - (χ₂ (b i)).untopD 0| ^ p) /
          (Module.finrank F V : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) hd_pos.le
      exact (Real.rpow_le_rpow hsum_nn hdiv_le (inv_nonneg.mpr hp.le)).trans_eq
        (by rw [← Real.rpow_mul hM_nn, mul_inv_cancel₀ hp.ne', Real.rpow_one])

/-- Power-mean monotonicity: for `0 < p ≤ q` and jointly diagonalizable `χ₁, χ₂`, `d_p ≤ d_q`. -/
theorem spectralDist_mono_exponent {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {χ₁ χ₂ : NonarchimedeanNorm v V} (h : IsJointlyDiagonalizable χ₁ χ₂) :
    spectralDist p χ₁ χ₂ ≤ spectralDist q χ₁ χ₂ := by
  have hq : 0 < q := hp.trans_le hpq; by_cases hd : Module.finrank F V = 0
  · simp [hd]
  · obtain ⟨b, hb₁, hb₂⟩ := h
    rw [spectralDist_eq_of_diagonalizes hp hb₁ hb₂, spectralDist_eq_of_diagonalizes hq hb₁ hb₂,
      Fintype.card_fin]
    have hd_pos : (0 : ℝ) < (Module.finrank F V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    let a (i : Fin (Module.finrank F V)) := |(χ₁ (b i)).untopD 0 - (χ₂ (b i)).untopD 0|
    let wt (_ : Fin (Module.finrank F V)) : ℝ := (Module.finrank F V : ℝ)⁻¹
    let z (i : Fin (Module.finrank F V)) := a i ^ p
    have hmean := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ wt z (fun _ _ ↦ by positivity)
      (by simp [wt, mul_inv_cancel₀ hd_pos.ne']) (fun _ _ ↦ by positivity) ((one_le_div hp).mpr hpq)
    have hlhs : ∑ i, wt i * z i = (∑ i, a i ^ p) / (Module.finrank F V : ℝ) := by
      simp [wt, z, div_eq_inv_mul, Finset.mul_sum]
    have hrhs : ∑ i, wt i * z i ^ (q / p) = (∑ i, a i ^ q) / (Module.finrank F V : ℝ) := by
      conv_rhs => rw [div_eq_inv_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [wt, z]; rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ q hp.ne']
    rw [hlhs, hrhs] at hmean
    have hnn : 0 ≤ (∑ i, a i ^ p) / (Module.finrank F V : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) hd_pos.le
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hmean (inv_nonneg.mpr hq.le)
    rwa [← Real.rpow_mul hnn, div_mul_eq_mul_div, mul_inv_cancel₀ hq.ne', one_div] at hpow

/-- As `p → ∞`, `spectralDist p χ₁ χ₂` converges to `spectralSupDist χ₁ χ₂`. -/
theorem tendsto_spectralDist_atTop {χ₁ χ₂ : NonarchimedeanNorm v V}
    (h : IsJointlyDiagonalizable χ₁ χ₂) :
    Filter.Tendsto (fun p : ℝ ↦ spectralDist p χ₁ χ₂) Filter.atTop
      (nhds (spectralSupDist χ₁ χ₂)) := by
  by_cases hd : Module.finrank F V = 0
  · simp [hd]
  · obtain ⟨b, hb₁, hb₂⟩ := h; have hd_pos_nat : 0 < Module.finrank F V := Nat.pos_of_ne_zero hd
    have : Nonempty (Fin (Module.finrank F V)) := Fin.pos_iff_nonempty.mp hd_pos_nat
    obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i ↦ |(χ₁ (b i)).untopD 0 - (χ₂ (b i)).untopD 0|)
    rw [← spectralSupDist_eq_max_abs_of_diagonalizes hb₁ hb₂] at hi_max
    have hM_nn : 0 ≤ spectralSupDist χ₁ χ₂ := spectralSupDist_nonneg χ₁ χ₂
    have hd_pos : (0 : ℝ) < (Module.finrank F V : ℝ) := Nat.cast_pos.mpr hd_pos_nat
    have hlow : Filter.Tendsto
        (fun p : ℝ ↦ ((Module.finrank F V : ℝ)⁻¹ ^ p⁻¹) * spectralSupDist χ₁ χ₂)
        Filter.atTop (nhds (spectralSupDist χ₁ χ₂)) := by
      simpa using (((Real.continuousAt_const_rpow (a := (Module.finrank F V : ℝ)⁻¹)
        (b := 0) (inv_ne_zero hd_pos.ne')).tendsto.comp tendsto_inv_atTop_zero).mul_const
        (spectralSupDist χ₁ χ₂))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
      (Filter.Eventually.of_forall fun p ↦ spectralDist_le_spectralSupDist p ⟨b, hb₁, hb₂⟩)
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p hp
    rw [spectralDist_eq_of_diagonalizes hp hb₁ hb₂, Fintype.card_fin]
    have hdiv : (Module.finrank F V : ℝ)⁻¹ * (spectralSupDist χ₁ χ₂) ^ p ≤
        (∑ i, |(χ₁ (b i)).untopD 0 - (χ₂ (b i)).untopD 0| ^ p) / (Module.finrank F V : ℝ) := by
      rw [div_eq_inv_mul, hi_max]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (f := fun i ↦ |(χ₁ (b i)).untopD 0 - (χ₂ (b i)).untopD 0| ^ p)
        (fun _ _ ↦ by positivity) (Finset.mem_univ i_max)) (inv_nonneg.mpr hd_pos.le)
    exact (Real.rpow_le_rpow (by positivity) hdiv (inv_nonneg.mpr hp.le)).trans' (by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM_nn,
        mul_inv_cancel₀ hp.ne', Real.rpow_one])

/-- Shifting both norms by the same constant `c` leaves `spectralDist` unchanged. -/
theorem spectralDist_shift_both (p : ℝ) {χ₁ χ₂ : NonarchimedeanNorm v V}
    (h : IsJointlyDiagonalizable χ₁ χ₂) (c : ℝ) :
    spectralDist p (χ₁.shift c) (χ₂.shift c) = spectralDist p χ₁ χ₂ := by
  obtain ⟨b, hb₁, hb₂⟩ := h
  have hrel : relativeWeightMultiset (χ₁.shift c) (χ₂.shift c) = relativeWeightMultiset χ₁ χ₂ := by
    rw [relativeWeightMultiset_shift_right ⟨b, (diagonalizes_shift χ₁ b c).mpr hb₁, hb₂⟩ c,
      relativeWeightMultiset_shift_left ⟨b, hb₁, hb₂⟩ c, Multiset.map_map]; simp
  rw [spectralDist_def, spectralDist_def, hrel]

/-- For `0 < p`, `0 < Module.finrank F V`, and diagonalizable `χ`, `d_p(χ, χ.shift c) = |c|`. -/
theorem spectralDist_shift_right_self {p : ℝ} (hp : 0 < p) (hd : 0 < Module.finrank F V)
    {χ : NonarchimedeanNorm v V} (hχ : χ.IsDiagonalizable) (c : ℝ) :
    spectralDist p χ (χ.shift c) = |c| := by
  obtain ⟨b, hb⟩ := hχ
  rw [spectralDist_eq_of_diagonalizes hp hb ((diagonalizes_shift χ b c).mpr hb), Fintype.card_fin]
  simp_rw [show ∀ i : Fin (Module.finrank F V),
      |(χ (b i)).untopD 0 - (χ.shift c (b i)).untopD 0| ^ p = |c| ^ p from fun i ↦ by
    rw [untopD_shift_of_ne_zero χ c (b.ne_zero i),
      show (χ (b i)).untopD 0 - ((χ (b i)).untopD 0 + c) = -c by ring, abs_neg]]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hd.ne'), ← Real.rpow_mul (abs_nonneg c),
    mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-- **Minkowski inequality on a common diagonalizing basis**: `d_p(χ₁, χ₃) ≤ d_p(χ₁, χ₂) + d_p` for
`1 ≤ p` when a finite basis `b` simultaneously diagonalizes `χ₁, χ₂, χ₃`. -/
theorem spectralDist_triangle_of_common_basis {p : ℝ} (hp : 1 ≤ p)
    {χ₁ χ₂ χ₃ : NonarchimedeanNorm v V} {ι : Type*} [Finite ι] {b : Module.Basis ι F V}
    (h₁ : χ₁.Diagonalizes b) (h₂ : χ₂.Diagonalizes b) (h₃ : χ₃.Diagonalizes b) :
    spectralDist p χ₁ χ₃ ≤ spectralDist p χ₁ χ₂ + spectralDist p χ₂ χ₃ := by
  cases nonempty_fintype ι; have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [spectralDist_eq_of_diagonalizes hp_pos h₁ h₃, spectralDist_eq_of_diagonalizes hp_pos h₁ h₂,
    spectralDist_eq_of_diagonalizes hp_pos h₂ h₃]; by_cases hc : Fintype.card ι = 0
  · simp [hc, Real.zero_rpow (inv_ne_zero hp_pos.ne')]
  · let f (i : ι) := (χ₁ (b i)).untopD 0 - (χ₂ (b i)).untopD 0
    let g (i : ι) := (χ₂ (b i)).untopD 0 - (χ₃ (b i)).untopD 0
    simp_rw [show ∀ i, (χ₁ (b i)).untopD 0 - (χ₃ (b i)).untopD 0 = f i + g i from
      fun i ↦ by dsimp only [f, g]; ring]
    have hmink := Real.Lp_add_le Finset.univ f g hp; rw [one_div] at hmink
    have hc_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    rw [Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hc_pos.le _,
      Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hc_pos.le _,
      Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hc_pos.le _, ← add_div]
    exact div_le_div_of_nonneg_right hmink (Real.rpow_pos_of_pos hc_pos p⁻¹).le

/-- Passing to quotient norms along a surjective linear map contracts `spectralSupDist`. -/
theorem quotient_spectralSupDist_le {W : Type*} [AddCommGroup W] [Module F W] [Module.Finite F V]
    (χ₁ χ₂ : NonarchimedeanNorm (trivAddVal F) V) (q : V →ₗ[F] W) (hq : Function.Surjective q) :
    spectralSupDist (χ₁.quotient q hq) (χ₂.quotient q hq) ≤ spectralSupDist χ₁ χ₂ := by
  have := Module.Finite.of_surjective q hq; by_cases hdW : Module.finrank F W = 0
  · rw [spectralSupDist_of_finrank_eq_zero hdW]; exact spectralSupDist_nonneg χ₁ χ₂
  · have hdW_pos : 0 < Module.finrank F W := Nat.pos_of_ne_zero hdW
    have hdV_pos : 0 < Module.finrank F V := hdW_pos.trans_le
      ((finrank_top F W) ▸ LinearMap.range_eq_top.mpr hq ▸ LinearMap.finrank_range_le q)
    have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := F) hdW_pos
    have hrel (ψ₁ ψ₂ : NonarchimedeanNorm (trivAddVal F) V) :
        relativeMaxWeight (ψ₁.quotient q hq) (ψ₂.quotient q hq) ≤ relativeMaxWeight ψ₁ ψ₂ := by
      obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W); obtain ⟨b₁, hb₁⟩ := exists_diagonalizes_trivAddVal ψ₁
      rw [relativeMaxWeight_eq_sSup, relativeMaxWeight_eq_sSup]
      refine csSup_le ⟨_, w₀, hw₀, rfl⟩ fun _ ⟨w, hw, hr⟩ ↦ ?_; subst hr
      obtain ⟨v, hvq, hv₁⟩ := exists_lift_quotient_eq ψ₁ q hq w
      have hv_ne : v ≠ 0 := fun hv0 ↦ hw (by rw [← hvq, hv0, q.map_zero])
      have hv₂_u : (ψ₂ v).untopD 0 ≤ (ψ₂.quotient q hq w).untopD 0 :=
        (untopD_le_iff (ψ₂.map_ne_top_iff.mpr hv_ne)
          ((ψ₂.quotient q hq).map_ne_top_iff.mpr hw)).mpr (hvq ▸ quotient_apply_ge ψ₂ q hq v)
      exact (show (ψ₁.quotient q hq w).untopD 0 - (ψ₂.quotient q hq w).untopD 0 ≤
        (ψ₁ v).untopD 0 - (ψ₂ v).untopD 0 by rw [← hv₁]; linarith).trans
        (le_csSup (bddAbove_relDiff_of_diagonalizes ψ₁ ψ₂ hb₁) ⟨v, hv_ne, rfl⟩)
    rw [spectralSupDist_of_finrank_pos hdW_pos, spectralSupDist_of_finrank_pos hdV_pos]
    exact max_le_max (hrel χ₁ χ₂) (hrel χ₂ χ₁)

/-- Empirical spectral measure `μ(χ₁, χ₂)`: normalized Dirac sum over `relativeWeightMultiset`. -/
noncomputable def spectralMeasure (χ₁ χ₂ : NonarchimedeanNorm v V) : MeasureTheory.Measure ℝ :=
  ENNReal.ofReal (Module.finrank F V : ℝ)⁻¹ •
    ((relativeWeightMultiset χ₁ χ₂).map MeasureTheory.Measure.dirac).sum

lemma spectralMeasure_def (χ₁ χ₂ : NonarchimedeanNorm v V) :
    spectralMeasure χ₁ χ₂ = ENNReal.ofReal (Module.finrank F V : ℝ)⁻¹ •
      ((relativeWeightMultiset χ₁ χ₂).map MeasureTheory.Measure.dirac).sum := rfl

@[simp, grind =] lemma spectralMeasure_of_finrank_eq_zero (h0 : Module.finrank F V = 0)
    (χ₁ χ₂ : NonarchimedeanNorm v V) : spectralMeasure χ₁ χ₂ = 0 := by simp [spectralMeasure, h0]

private lemma integrable_diracSum (M : Multiset ℝ) (f : ℝ → ℝ) :
    MeasureTheory.Integrable f ((M.map MeasureTheory.Measure.dirac).sum) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact (MeasureTheory.integrable_dirac (by simp)).add_measure ih

private lemma integral_diracSum (M : Multiset ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂((M.map MeasureTheory.Measure.dirac).sum) = (M.map f).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons,
      MeasureTheory.integral_add_measure (MeasureTheory.integrable_dirac (by simp))
        (integrable_diracSum M f), MeasureTheory.integral_dirac, ih, Multiset.map_cons,
      Multiset.sum_cons]

/-- On a joint diagonalizing basis, `spectralMeasure` equals `empiricalFiniteMeasure`. -/
theorem spectralMeasure_eq_empiricalFiniteMeasure_of_diagonalizes
    {χ₁ χ₂ : NonarchimedeanNorm v V} {ι : Type*} [Fintype ι] {b : Module.Basis ι F V}
    (h₁ : χ₁.Diagonalizes b) (h₂ : χ₂.Diagonalizes b) :
    spectralMeasure χ₁ χ₂ = (TauCeti.Probability.empiricalFiniteMeasure
      (fun i ↦ (χ₁ (b i)).untopD 0 - (χ₂ (b i)).untopD 0) : MeasureTheory.Measure ℝ) := by
  have hd : Module.finrank F V = Fintype.card ι := Module.finrank_eq_card_basis b
  rw [spectralMeasure_def, relativeWeightMultiset_eq_of_diagonalizes h₁ h₂,
    relativeWeightMultisetOfBasis_def, Multiset.map_map, Function.comp_def,
    ← Finset.sum_eq_multiset_sum, hd, TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
    ← Finset.smul_sum]; by_cases hc : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hc; simp
  · rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)),
      ENNReal.ofReal_natCast]

/-- Probability-measure instance for `spectralMeasure χ₁ χ₂` on a nontrivial space. -/
theorem isProbabilityMeasure_spectralMeasure [Nontrivial V]
    {χ₁ χ₂ : NonarchimedeanNorm v V} (h : IsJointlyDiagonalizable χ₁ χ₂) :
    MeasureTheory.IsProbabilityMeasure (spectralMeasure χ₁ χ₂) := by
  obtain ⟨b, hb₁, hb₂⟩ := h; have : Nonempty (Fin (Module.finrank F V)) := by
    by_contra hemp; have := subsingleton_of_basis_finrank_zero (b := b)
      (Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hemp) ▸ (Fintype.card_fin _).symm)
    exact false_of_nontrivial_of_subsingleton V
  rw [spectralMeasure_eq_empiricalFiniteMeasure_of_diagonalizes hb₁ hb₂]; infer_instance

/-- The support of `spectralMeasure χ₁ χ₂` lies in `[-spectralSupDist χ₁ χ₂, spectralSupDist]`. -/
theorem support_spectralMeasure_subset_Icc {χ₁ χ₂ : NonarchimedeanNorm v V}
    (h : IsJointlyDiagonalizable χ₁ χ₂) :
    (spectralMeasure χ₁ χ₂).support ⊆ Set.Icc (-spectralSupDist χ₁ χ₂) (spectralSupDist χ₁ χ₂) := by
  refine MeasureTheory.Measure.support_subset_of_isClosed isClosed_Icc ?_
  rw [MeasureTheory.mem_ae_iff]; by_cases hd : Module.finrank F V = 0
  · simp [hd]
  · obtain ⟨b, hb₁, hb₂⟩ := h
    have : Nonempty (Fin (Module.finrank F V)) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    rw [spectralMeasure_eq_empiricalFiniteMeasure_of_diagonalizes hb₁ hb₂,
      TauCeti.Probability.empiricalFiniteMeasure_apply isClosed_Icc.isOpen_compl.measurableSet,
      Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (by
        rw [Set.notMem_compl_iff, Set.mem_Icc, ← abs_le,
          spectralSupDist_eq_max_abs_of_diagonalizes hb₁ hb₂]
        exact Finset.le_sup' (fun j ↦ |(χ₁ (b j)).untopD 0 - (χ₂ (b j)).untopD 0|)
          (Finset.mem_univ i)) _, mul_zero]

private lemma integral_spectralMeasure (χ₁ χ₂ : NonarchimedeanNorm v V) (f : ℝ → ℝ) :
    ∫ x, f x ∂(spectralMeasure χ₁ χ₂) =
      ((relativeWeightMultiset χ₁ χ₂).map f).sum / (Module.finrank F V : ℝ) := by
  rw [spectralMeasure_def, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _)), integral_diracSum, smul_eq_mul,
    div_eq_inv_mul]

/-- **Absolute `p`-th moment identity**: `∫ x, |x| ^ p ∂μ(χ₁, χ₂) = (spectralDist p χ₁ χ₂) ^ p`. -/
theorem integral_abs_rpow_spectralMeasure {p : ℝ} (hp : 0 < p) (χ₁ χ₂ : NonarchimedeanNorm v V) :
    ∫ x, |x| ^ p ∂(spectralMeasure χ₁ χ₂) = (spectralDist p χ₁ χ₂) ^ p := by
  rw [integral_spectralMeasure]; by_cases hd : Module.finrank F V = 0
  · simp [hd, Real.zero_rpow hp.ne']
  · rw [spectralDist_def]; split_ifs with h
    · exact h.elim (fun h ↦ absurd h hd) (fun h ↦ by linarith)
    · rw [← Real.rpow_mul (div_nonneg (Multiset.sum_nonneg fun _ hx ↦ by
        obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx; positivity) (Nat.cast_nonneg _)),
        inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- **Shifted `p`-th moment identity**: `∫ x, |x - c| ^ p ∂μ(χ₁, χ₂) = d_p(χ₁, χ₂.shift c) ^ p`. -/
theorem integral_abs_sub_rpow_spectralMeasure {p : ℝ} (hp : 0 < p)
    {χ₁ χ₂ : NonarchimedeanNorm v V} (h : IsJointlyDiagonalizable χ₁ χ₂) (c : ℝ) :
    ∫ x, |x - c| ^ p ∂(spectralMeasure χ₁ χ₂) = (spectralDist p χ₁ (χ₂.shift c)) ^ p := by
  rw [integral_spectralMeasure, ← integral_abs_rpow_spectralMeasure hp χ₁ (χ₂.shift c),
    integral_spectralMeasure, relativeWeightMultiset_shift_right h c, Multiset.map_map]; rfl

end GeneralValuation

/-! ### Concrete `[Nontrivial]` witnesses and sharpness on `Fin 2 → ℂ` -/

section ConcreteWitnesses

/-- The sheared `ℂ`-basis `b_0 = ![1, 1]`, `b_1 = ![0, 1]` of `Fin 2 → ℂ`. -/
noncomputable def shearBasisComplex : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ) :=
  Module.Basis.ofEquivFun
    { toFun := fun x ↦ ![x 0, x 1 - x 0], invFun := fun c ↦ ![c 0, c 0 + c 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [sub_add_sub_comm]
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [mul_sub]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun c ↦ by ext i; fin_cases i <;> simp }

/-- The joint diagonalizing `ℂ`-basis `e_0 = ![1, 0]`, `e_1 = ![1, 1]` of `Fin 2 → ℂ`. -/
noncomputable def jointBasisComplex : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ) :=
  Module.Basis.ofEquivFun
    { toFun := fun x ↦ ![x 0 - x 1, x 1], invFun := fun c ↦ ![c 0 + c 1, c 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [sub_add_sub_comm]
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [mul_sub]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun c ↦ by ext i; fin_cases i <;> simp }

private lemma iInf_fin_two_withTop (f : Fin 2 → WithTop ℝ) :
    (⨅ i : Fin 2, f i) = min (f 0) (f 1) :=
  le_antisymm (le_min (iInf_withTop_le f 0) (iInf_withTop_le f 1))
    ((le_iInf_withTop_iff f _).mpr fun i ↦ by
      fin_cases i; exacts [min_le_left _ _, min_le_right _ _])

private lemma coe_le_trivAddVal_add_coe (c : ℂ) {a b : ℝ} (hab : a ≤ b) :
    (a : WithTop ℝ) ≤ trivAddVal ℂ c + (b : WithTop ℝ) := by
  by_cases hc : c = 0
  · rw [hc, trivAddVal_zero, top_add]; exact le_top
  · rw [trivAddVal_of_ne_zero hc, zero_add, WithTop.coe_le_coe]; exact hab

private lemma finTwo_univ : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
  ext i; fin_cases i <;> simp

/-- **Concrete `[Nontrivial]` witness of non-commuting filtrations on `Fin 2 → ℂ`**: `χ₁` and `χ₂`
are non-commuting, `jointBasisComplex` diagonalizes both, and `d_1 = 2 < d_2 = √5 < d_∞ = 3`. -/
theorem witness_noncommuting_filtrations_spectralDist :
    ∃ χ₁ χ₂ : NonarchimedeanNorm (trivAddVal ℂ) (Fin 2 → ℂ),
      χ₁.Diagonalizes (Pi.basisFun ℂ (Fin 2)) ∧ ¬ χ₁.Diagonalizes shearBasisComplex ∧
      χ₂.Diagonalizes shearBasisComplex ∧ ¬ χ₂.Diagonalizes (Pi.basisFun ℂ (Fin 2)) ∧
      χ₁.Diagonalizes jointBasisComplex ∧ χ₂.Diagonalizes jointBasisComplex ∧
      relativeWeightMultiset χ₁ χ₂ = {1, -3} ∧ spectralDist 1 χ₁ χ₂ = 2 ∧
      spectralDist 2 χ₁ χ₂ = Real.sqrt 5 ∧ spectralSupDist χ₁ χ₂ = 3 ∧
      spectralDist 1 χ₁ χ₂ < spectralDist 2 χ₁ χ₂ ∧
      spectralDist 2 χ₁ χ₂ < spectralSupDist χ₁ χ₂ := by
  let bStd := Pi.basisFun ℂ (Fin 2); let χ₁ := ofBasis (trivAddVal ℂ) bStd ![2, 0]
  let χ₂ := ofBasis (trivAddVal ℂ) shearBasisComplex ![3, 1]
  have hb0 : bStd 0 = ![1, 0] := by ext i; fin_cases i <;> simp [bStd]
  have hb1 : bStd 1 = ![0, 1] := by ext i; fin_cases i <;> simp [bStd]
  have hs0 : shearBasisComplex 0 = ![1, 1] := by ext i; fin_cases i <;> simp [shearBasisComplex]
  have hs1 : shearBasisComplex 1 = ![0, 1] := by ext i; fin_cases i <;> simp [shearBasisComplex]
  have hj0 : jointBasisComplex 0 = ![1, 0] := by ext i; fin_cases i <;> simp [jointBasisComplex]
  have hj1 : jointBasisComplex 1 = ![1, 1] := by ext i; fin_cases i <;> simp [jointBasisComplex]
  have hχ₁_10 : χ₁ ![1, 0] = ((2 : ℝ) : WithTop ℝ) := by rw [← hb0, ofBasis_apply_basis]; rfl
  have hχ₁_01 : χ₁ ![0, 1] = ((0 : ℝ) : WithTop ℝ) := by rw [← hb1, ofBasis_apply_basis]; rfl
  have hχ₁_11 : χ₁ ![1, 1] = ((0 : ℝ) : WithTop ℝ) := by
    rw [ofBasis_def, iInf_fin_two_withTop]; simp [bStd, WithTop.coe_zero]
  have hχ₂_11 : χ₂ ![1, 1] = ((3 : ℝ) : WithTop ℝ) := by rw [← hs0, ofBasis_apply_basis]; rfl
  have hχ₂_01 : χ₂ ![0, 1] = ((1 : ℝ) : WithTop ℝ) := by rw [← hs1, ofBasis_apply_basis]; rfl
  have hχ₂_10 : χ₂ ![1, 0] = ((1 : ℝ) : WithTop ℝ) := by
    rw [ofBasis_def, iInf_fin_two_withTop]; simp [shearBasisComplex, WithTop.coe_one]
  have hnot₁ : ¬ χ₁.Diagonalizes shearBasisComplex := fun hd ↦ by
    have hval := hd ![1, 0]; rw [iInf_fin_two_withTop, hχ₁_10, hs0, hs1, hχ₁_11, hχ₁_01] at hval
    simp [shearBasisComplex] at hval
  have hnot₂ : ¬ χ₂.Diagonalizes bStd := fun hd ↦ by
    have hval := hd ![1, 1]; rw [iInf_fin_two_withTop, hχ₂_11, hb0, hb1, hχ₂_10, hχ₂_01] at hval
    simp [bStd] at hval
  have hjoint₁ : χ₁.Diagonalizes jointBasisComplex := fun x ↦ by
    rw [ofBasis_def, iInf_fin_two_withTop, iInf_fin_two_withTop, hj0, hj1, hχ₁_10, hχ₁_11]
    simp only [bStd, jointBasisComplex, Pi.basisFun_repr, Module.Basis.ofEquivFun_repr_apply,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    by_cases hx1 : x 1 = 0
    · rw [hx1, sub_zero]
    · rw [trivAddVal_of_ne_zero hx1, zero_add,
        min_eq_right (coe_le_trivAddVal_add_coe _ (by norm_num)),
        min_eq_right (coe_le_trivAddVal_add_coe _ (by norm_num))]
  have hjoint₂ : χ₂.Diagonalizes jointBasisComplex := fun x ↦ by
    rw [ofBasis_def, iInf_fin_two_withTop, iInf_fin_two_withTop, hj0, hj1, hχ₂_10, hχ₂_11]
    simp only [shearBasisComplex, jointBasisComplex, Module.Basis.ofEquivFun_repr_apply,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    by_cases hdiff : x 0 = x 1
    · rw [hdiff, sub_self, trivAddVal_zero, top_add, min_top_right, min_top_left]
    · rw [trivAddVal_of_ne_zero (sub_ne_zero.mpr (Ne.symm hdiff)),
        trivAddVal_of_ne_zero (sub_ne_zero.mpr hdiff), zero_add,
        min_eq_right (coe_le_trivAddVal_add_coe _ (by norm_num)),
        min_eq_left (coe_le_trivAddVal_add_coe _ (by norm_num))]
  have hmultiset : relativeWeightMultiset χ₁ χ₂ = {1, -3} := by
    rw [relativeWeightMultiset_eq_of_diagonalizes hjoint₁ hjoint₂,
      relativeWeightMultisetOfBasis_def,
      show (Finset.univ : Finset (Fin 2)).val = ({0, 1} : Multiset (Fin 2)) from rfl]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, hj0, hj1,
      hχ₁_10, hχ₁_11, hχ₂_10, hχ₂_11, WithTop.untopD_coe]; norm_num
  have hd1 : spectralDist 1 χ₁ χ₂ = 2 := by
    rw [spectralDist_eq_of_diagonalizes zero_lt_one hjoint₁ hjoint₂, Fintype.card_fin,
      Fin.sum_univ_two, hj0, hj1, hχ₁_10, hχ₁_11, hχ₂_10, hχ₂_11]
    simp only [WithTop.untopD_coe]; norm_num
  have hd2 : spectralDist 2 χ₁ χ₂ = Real.sqrt 5 := by
    rw [spectralDist_eq_of_diagonalizes zero_lt_two hjoint₁ hjoint₂, Fintype.card_fin,
      Fin.sum_univ_two, hj0, hj1, hχ₁_10, hχ₁_11, hχ₂_10, hχ₂_11, Real.sqrt_eq_rpow]
    simp only [WithTop.untopD_coe]; norm_num
  have hdsup : spectralSupDist χ₁ χ₂ = 3 := by
    rw [spectralSupDist_eq_max_abs_of_diagonalizes hjoint₁ hjoint₂]
    simp only [finTwo_univ, Finset.sup'_insert, Finset.singleton_nonempty, Finset.sup'_singleton,
      hj0, hj1, hχ₁_10, hχ₁_11, hχ₂_10, hχ₂_11, WithTop.untopD_coe]; norm_num
  exact ⟨χ₁, χ₂, diagonalizes_ofBasis bStd ![2, 0], hnot₁,
    diagonalizes_ofBasis shearBasisComplex ![3, 1], hnot₂, hjoint₁, hjoint₂, hmultiset,
    hd1, hd2, hdsup, by rw [hd1, hd2, Real.lt_sqrt (by norm_num)]; norm_num,
    by rw [hd2, hdsup, Real.sqrt_lt' (by norm_num)]; norm_num⟩

/-- **Hypothesis-sharpness counterexample for `1 ≤ p` in `spectralDist_triangle_of_common_basis`**:
at `p = 1 / 2`, three standard-basis norms on `Fin 2 → ℂ` violate the triangle inequality. -/
theorem witness_spectralDist_subtriangle_sharpness :
    ∃ χ₁ χ₂ χ₃ : NonarchimedeanNorm (trivAddVal ℂ) (Fin 2 → ℂ),
      χ₁.Diagonalizes (Pi.basisFun ℂ (Fin 2)) ∧ χ₂.Diagonalizes (Pi.basisFun ℂ (Fin 2)) ∧
      χ₃.Diagonalizes (Pi.basisFun ℂ (Fin 2)) ∧
      spectralDist (1 / 2) χ₁ χ₂ + spectralDist (1 / 2) χ₂ χ₃ < spectralDist (1 / 2) χ₁ χ₃ := by
  let b := Pi.basisFun ℂ (Fin 2); have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have h₁ := diagonalizes_ofBasis (v := trivAddVal ℂ) b ![0, 0]
  have h₂ := diagonalizes_ofBasis (v := trivAddVal ℂ) b ![1, 0]
  have h₃ := diagonalizes_ofBasis (v := trivAddVal ℂ) b ![1, 1]
  refine ⟨_, _, _, h₁, h₂, h₃, ?_⟩
  rw [spectralDist_eq_of_diagonalizes hp h₁ h₂, spectralDist_eq_of_diagonalizes hp h₂ h₃,
    spectralDist_eq_of_diagonalizes hp h₁ h₃, Fintype.card_fin, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [ofBasis_apply_basis, WithTop.untopD_coe, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- **Strict contraction witness for `quotient_spectralSupDist_le` on `Fin 2 → ℂ`**: projecting
onto the first coordinate collapses `spectralSupDist` from `2` to `0`. -/
theorem witness_quotient_spectralSupDist_strict :
    ∃ (χ₁ χ₂ : NonarchimedeanNorm (trivAddVal ℂ) (Fin 2 → ℂ))
      (q : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (hq : Function.Surjective q),
      spectralSupDist (χ₁.quotient q hq) (χ₂.quotient q hq) < spectralSupDist χ₁ χ₂ := by
  let b := Pi.basisFun ℂ (Fin 2); let q : (Fin 2 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 0
  have hq : Function.Surjective q := fun z ↦ ⟨![z, 0], rfl⟩
  have hproj (w₁ : ℝ) {z : ℂ} (hz : z ≠ 0) :
      (ofBasis (trivAddVal ℂ) b ![0, w₁]).quotient q hq z = 0 := le_antisymm
    ((quotient_le_iff _ q hq).mpr fun v hv ↦ by
      rw [ofBasis_def, iInf_fin_two_withTop]
      have hv0 : b.repr v 0 ≠ 0 := by simpa [b, q] using hv.trans_ne hz
      exact (min_le_left _ _).trans (by simp [hv0]))
    ((quotient_apply_ge (ofBasis (trivAddVal ℂ) b ![0, w₁]) q hq ![z, 0]).trans'
      (by rw [ofBasis_def, iInf_fin_two_withTop]; simp [b, hz]))
  refine ⟨ofBasis (trivAddVal ℂ) b ![0, 2], ofBasis (trivAddVal ℂ) b ![0, 0], q, hq, ?_⟩
  have hq_eq : (ofBasis (trivAddVal ℂ) b ![0, 2]).quotient q hq =
      (ofBasis (trivAddVal ℂ) b ![0, 0]).quotient q hq := by
    ext z; by_cases hz : z = 0; · subst hz; simp
    · rw [hproj 2 hz, hproj 0 hz]
  rw [hq_eq, spectralSupDist_self,
    spectralSupDist_eq_max_abs_of_diagonalizes (diagonalizes_ofBasis b ![0, 2])
      (diagonalizes_ofBasis b ![0, 0])]
  simp only [finTwo_univ, Finset.sup'_insert, Finset.singleton_nonempty, Finset.sup'_singleton,
    ofBasis_apply_basis, WithTop.untopD_coe, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

end ConcreteWitnesses

end NonarchimedeanNorm
