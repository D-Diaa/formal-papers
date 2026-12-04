module

public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialDiagram

import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Order-Compatibility Telescoping for Simplicial Persistence Diagrams

This module proves that when a face-monotone filtration $w_a$ is order-compatible with another
face-monotone filtration $w_m$ on a finite abstract simplicial precomplex `K`, matching sublevel
sets preserve cumulative persistent Betti numbers (`cumBetti_eq_of_sublevel_eq`) and the
off-diagonal multiset of $\mathcal{D}_k(K, w_a)$ coincides with the pushforward of
$\mathcal{D}_k(K, w_m)$ along $w_a$-values of critical simplex representatives
(`offDiagMultiset_pushed_eq_of_order_compat`).

## Main declarations

- `PreAbstractSimplicialComplex.cumBetti_eq_of_sublevel_eq`: invariance of cumulative persistent
  Betti numbers under equal sublevel filtrations.
- `PreAbstractSimplicialComplex.offDiagMultiset_pushed_eq_of_order_compat`: fiber-telescoping
  multiset identity for order-compatible simplicial filtrations.
-/

public section

open CategoryTheory AlgebraicTopology

universe u

namespace PreAbstractSimplicialComplex

section BottleneckOrder

variable {V : Type u}

/-- Invariance of cumulative persistent Betti numbers `cumBetti` when two face-monotone filtrations
produce equal sublevel complexes at the corresponding critical thresholds. -/
theorem cumBetti_eq_of_sublevel_eq {K : PreAbstractSimplicialComplex V}
    (hfin : K.faces.Finite) {w_a w_m : Finset V → ℝ}
    (hw_a : K.IsFaceMonotone w_a) (hw_m : K.IsFaceMonotone w_m) (k : ℕ)
    {p q : Fin (critValues K hfin w_a).card} {r s : Fin (critValues K hfin w_m).card}
    (hpq : p ≤ q) (hrs : r ≤ s)
    (hsub_p : K.weightSublevel hw_a (critThreshold K hfin w_a p) =
      K.weightSublevel hw_m (critThreshold K hfin w_m r))
    (hsub_q : K.weightSublevel hw_a (critThreshold K hfin w_a q) =
      K.weightSublevel hw_m (critThreshold K hfin w_m s)) :
    cumBetti K hw_a hfin k p q = cumBetti K hw_m hfin k r s := by
  rw [cumBetti_of_le K hw_a hfin k hpq, cumBetti_of_le K hw_m hfin k hrs,
    persistentSimplicialBetti_def, persistentSimplicialBetti_def,
    CategoryTheory.persistentBetti_def, CategoryTheory.persistentBetti_def]
  have hobj_p : (K.persistentHomologyDiagram hw_a k).obj (critThreshold K hfin w_a p) =
      (K.persistentHomologyDiagram hw_m k).obj (critThreshold K hfin w_m r) := by
    simp [persistentHomologyDiagram_obj, hsub_p]
  have hobj_q : (K.persistentHomologyDiagram hw_a k).obj (critThreshold K hfin w_a q) =
      (K.persistentHomologyDiagram hw_m k).obj (critThreshold K hfin w_m s) := by
    simp [persistentHomologyDiagram_obj, hsub_q]
  have hsub_le_p : K.weightSublevel hw_a (critThreshold K hfin w_a p) ≤
      K.weightSublevel hw_m (critThreshold K hfin w_m r) := le_of_eq hsub_p
  have hsub_le_q : K.weightSublevel hw_a (critThreshold K hfin w_a q) ≤
      K.weightSublevel hw_m (critThreshold K hfin w_m s) := le_of_eq hsub_q
  let ep : (K.persistentHomologyDiagram hw_a k).obj (critThreshold K hfin w_a p) ≅
      (K.persistentHomologyDiagram hw_m k).obj (critThreshold K hfin w_m r) :=
    eqToIso hobj_p
  let eq_ : (K.persistentHomologyDiagram hw_a k).obj (critThreshold K hfin w_a q) ≅
      (K.persistentHomologyDiagram hw_m k).obj (critThreshold K hfin w_m s) :=
    eqToIso hobj_q
  have hcat : (K.persistentHomologyDiagram hw_a k).map
        (homOfLE ((strictMono_critThreshold K hfin w_a).monotone hpq)) ≫ eq_.hom =
      ep.hom ≫ (K.persistentHomologyDiagram hw_m k).map
        (homOfLE ((strictMono_critThreshold K hfin w_m).monotone hrs)) := by
    have heqToIso_hom : ∀ (X Y : PreAbstractSimplicialComplex V) (hXY : X = Y)
        (hobj : (zmodTwoHomologyFunctor V k).obj X = (zmodTwoHomologyFunctor V k).obj Y),
        (eqToIso hobj).hom = (zmodTwoHomologyFunctor V k).map (homOfLE (le_of_eq hXY)) := by
      rintro X _ rfl hobj
      rw [Subsingleton.elim hobj rfl, eqToIso_refl,
        Subsingleton.elim (homOfLE (le_of_eq rfl)) (𝟙 X), (zmodTwoHomologyFunctor V k).map_id]
      rfl
    have hp_eq : ep.hom = (zmodTwoHomologyFunctor V k).map (homOfLE hsub_le_p) :=
      heqToIso_hom _ _ hsub_p hobj_p
    have hq_eq : eq_.hom = (zmodTwoHomologyFunctor V k).map (homOfLE hsub_le_q) :=
      heqToIso_hom _ _ hsub_q hobj_q
    have hcomp1 : (zmodTwoHomologyFunctor V k).map
          (homOfLE (K.weightSublevel_mono hw_a
            ((strictMono_critThreshold K hfin w_a).monotone hpq))) ≫
        (zmodTwoHomologyFunctor V k).map (homOfLE hsub_le_q) =
      (zmodTwoHomologyFunctor V k).map
        (homOfLE (K.weightSublevel_mono hw_a
            ((strictMono_critThreshold K hfin w_a).monotone hpq)) ≫ homOfLE hsub_le_q) :=
      ((zmodTwoHomologyFunctor V k).map_comp _ _).symm
    have hcomp2 : (zmodTwoHomologyFunctor V k).map (homOfLE hsub_le_p) ≫
        (zmodTwoHomologyFunctor V k).map
          (homOfLE (K.weightSublevel_mono hw_m
            ((strictMono_critThreshold K hfin w_m).monotone hrs))) =
      (zmodTwoHomologyFunctor V k).map
        (homOfLE hsub_le_p ≫ homOfLE (K.weightSublevel_mono hw_m
            ((strictMono_critThreshold K hfin w_m).monotone hrs))) :=
      ((zmodTwoHomologyFunctor V k).map_comp _ _).symm
    rw [hp_eq, hq_eq]
    change (zmodTwoHomologyFunctor V k).map
          (homOfLE (K.weightSublevel_mono hw_a
            ((strictMono_critThreshold K hfin w_a).monotone hpq))) ≫
        (zmodTwoHomologyFunctor V k).map (homOfLE hsub_le_q) =
      (zmodTwoHomologyFunctor V k).map (homOfLE hsub_le_p) ≫
        (zmodTwoHomologyFunctor V k).map
          (homOfLE (K.weightSublevel_mono hw_m
            ((strictMono_critThreshold K hfin w_m).monotone hrs)))
    rw [hcomp1, hcomp2]
    congr 1
  have hrange :
      (CategoryTheory.persistentSubmodule (K.persistentHomologyDiagram hw_a k)
        ((strictMono_critThreshold K hfin w_a).monotone hpq)).map eq_.hom.hom =
      CategoryTheory.persistentSubmodule (K.persistentHomologyDiagram hw_m k)
        ((strictMono_critThreshold K hfin w_m).monotone hrs) := by
    rw [CategoryTheory.persistentSubmodule_def, CategoryTheory.persistentSubmodule_def,
      ← LinearMap.range_comp]
    have hcomp_eq : eq_.hom.hom.comp
        ((K.persistentHomologyDiagram hw_a k).map
          (homOfLE ((strictMono_critThreshold K hfin w_a).monotone hpq))).hom =
        ((K.persistentHomologyDiagram hw_m k).map
          (homOfLE ((strictMono_critThreshold K hfin w_m).monotone hrs))).hom.comp ep.hom.hom :=
      congrArg ModuleCat.Hom.hom hcat
    have hep_surj : Function.Surjective ep.hom.hom :=
      (ModuleCat.epi_iff_surjective ep.hom).mp inferInstance
    rw [hcomp_eq, LinearMap.range_comp, LinearMap.range_eq_top.mpr hep_surj, Submodule.map_top]
  let e_lin : ((K.persistentHomologyDiagram hw_a k).obj (critThreshold K hfin w_a q)) ≃ₗ[ZMod 2]
      ((K.persistentHomologyDiagram hw_m k).obj (critThreshold K hfin w_m s)) := eq_.toLinearEquiv
  let S_dom := CategoryTheory.persistentSubmodule (K.persistentHomologyDiagram hw_a k)
    ((strictMono_critThreshold K hfin w_a).monotone hpq)
  have heq_map :
      S_dom.map eq_.hom.hom = S_dom.map e_lin.toLinearMap := rfl
  rw [← hrange]
  change Module.finrank (ZMod 2) S_dom = Module.finrank (ZMod 2) (S_dom.map eq_.hom.hom)
  rw [heq_map]
  exact (Submodule.equivMapOfInjective e_lin.toLinearMap e_lin.injective S_dom).finrank_eq

private lemma sum_Ico_sub_nat (u v : ℕ) (huv : u ≤ v) (g : ℕ → ℕ)
    (hg : ∀ n, u ≤ n → n < v → g (n + 1) ≤ g n) :
    (∑ n ∈ Finset.Ico u v, (g n - g (n + 1))) = g u - g v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : Finset.Ico u (u + (d + 1)) =
        insert (u + d) (Finset.Ico u (u + d)) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have ih' := ih (by omega) fun n h1 h2 ↦ hg n h1 (by omega)
    have h1 : g (u + d + 1) ≤ g (u + d) := hg (u + d) (by omega) (by omega)
    have h2 : g (u + d) ≤ g u := by
      clear ih ih' hsplit h1
      induction d with
      | zero => simp
      | succ d ihd =>
        exact le_trans (hg (u + d) (by omega) (by omega))
          (ihd (by omega) fun n a b ↦ hg n a (by omega))
    rw [ih', ← Nat.add_assoc]
    omega

private lemma sum_range_sub_nat (d : ℕ) (g : ℕ → ℕ)
    (hg : ∀ n, n < d → g n ≤ g (n + 1)) :
    (∑ n ∈ Finset.range (d + 1), (if 0 < n then g n - g (n - 1) else g 0)) = g d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ite_eq_left (Nat.succ_pos d), Nat.add_sub_cancel]
    have ih' := ih fun _ _ ↦ hg _ (by omega)
    have hle : g d ≤ g (d + 1) := hg d (Nat.lt_succ_self d)
    rw [ih']
    omega

/-- Whenever a face-monotone weight `w_a` is order-compatible with `w_m` on `K.faces` and
`rep` chooses a representative simplex for each critical threshold of `w_m`, the off-diagonal
multiset of `K.persistenceDiagram hw_a hfin k` equals that of pushing `K.persistenceDiagram hw_m
hfin k` forward along `w_a ∘ rep`. -/
theorem offDiagMultiset_pushed_eq_of_order_compat {K : PreAbstractSimplicialComplex V}
    (hfin : K.faces.Finite) {w_a w_m : Finset V → ℝ}
    (hw_a : K.IsFaceMonotone w_a) (hw_m : K.IsFaceMonotone w_m) (k : ℕ)
    (hcompat : ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, w_m σ ≤ w_m τ → w_a σ ≤ w_a τ)
    (rep : Fin (critValues K hfin w_m).card → Finset V)
    (hrep_mem : ∀ r, rep r ∈ K)
    (hrep_val : ∀ r, w_m (rep r) = critThreshold K hfin w_m r) :
    offDiagMultiset (K.persistenceDiagram hw_a hfin k) =
      offDiagMultiset (fun idx : DiagramIndex K hw_m hfin k ↦
        (w_a (rep idx.1.1.1), w_a (rep idx.1.1.2))) := by
  classical
  let m_a := (critValues K hfin w_a).card
  let m_m := (critValues K hfin w_m).card
  let t_a := critThreshold K hfin w_a
  let t_m := critThreshold K hfin w_m
  let pushed : DiagramIndex K hw_m hfin k → ℝ × ℝ :=
    fun idx ↦ (w_a (rep idx.1.1.1), w_a (rep idx.1.1.2))
  have hφ_ex : ∀ r : Fin m_m, ∃ p : Fin m_a, t_a p = w_a (rep r) :=
    fun r ↦ exists_critThreshold_eq_of_mem K hfin w_a (hrep_mem r)
  choose φ hφ using hφ_ex
  have hφ_mono : Monotone φ := by
    intro r₁ r₂ hr
    rw [← (strictMono_critThreshold K hfin w_a).le_iff_le, hφ r₁, hφ r₂]
    apply hcompat (rep r₁) (hrep_mem r₁) (rep r₂) (hrep_mem r₂)
    rw [hrep_val r₁, hrep_val r₂]
    exact (strictMono_critThreshold K hfin w_m).monotone hr
  have hφ_surj : Function.Surjective φ := by
    intro p
    obtain ⟨σ, hσ, hwσ⟩ := exists_mem_critThreshold_eq K hfin w_a p
    obtain ⟨r, hr⟩ := exists_critThreshold_eq_of_mem K hfin w_m hσ
    refine ⟨r, (strictMono_critThreshold K hfin w_a).injective ?_⟩
    rw [hφ r, ← hwσ]
    apply le_antisymm
    · exact hcompat (rep r) (hrep_mem r) σ hσ (by rw [hrep_val r, hr])
    · exact hcompat σ hσ (rep r) (hrep_mem r) (by rw [hrep_val r, hr])
  let fiberFinset (p : Fin m_a) : Finset (Fin m_m) := Finset.univ.filter fun r ↦ φ r = p
  have hfiber_ne (p : Fin m_a) : (fiberFinset p).Nonempty := by
    obtain ⟨r, hr⟩ := hφ_surj p
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  let rMax (p : Fin m_a) : Fin m_m := (fiberFinset p).max' (hfiber_ne p)
  have hrMax_mem (p : Fin m_a) : φ (rMax p) = p :=
    (Finset.mem_filter.mp (Finset.max'_mem (fiberFinset p) (hfiber_ne p))).2
  have hle_rMax_iff (p : Fin m_a) (r : Fin m_m) : r ≤ rMax p ↔ φ r ≤ p := by
    constructor
    · intro hr; exact (hφ_mono hr).trans (le_of_eq (hrMax_mem p))
    · intro hφr
      rcases lt_or_eq_of_le hφr with hlt | h_eq
      · by_contra hnot
        push Not at hnot
        have h1 := hφ_mono hnot.le
        rw [hrMax_mem p] at h1
        exact not_lt_of_ge h1 hlt
      · subst h_eq
        exact Finset.le_max' (fiberFinset (φ r)) r
          (Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩)
  have hsub_eq (p : Fin m_a) :
      K.weightSublevel hw_a (t_a p) = K.weightSublevel hw_m (t_m (rMax p)) := by
    ext σ
    change (σ ∈ K ∧ w_a σ ≤ t_a p) ↔ (σ ∈ K ∧ w_m σ ≤ t_m (rMax p))
    refine and_congr_right fun hσ ↦ ?_
    obtain ⟨r, hr⟩ := exists_critThreshold_eq_of_mem K hfin w_m hσ
    have hφr : t_a (φ r) = w_a σ := by
      rw [hφ r]
      apply le_antisymm
      · exact hcompat (rep r) (hrep_mem r) σ hσ (by rw [hrep_val r, hr])
      · exact hcompat σ hσ (rep r) (hrep_mem r) (by rw [hrep_val r, hr])
    rw [← hφr, (strictMono_critThreshold K hfin w_a).le_iff_le, ← hle_rMax_iff p r,
      ← (strictMono_critThreshold K hfin w_m).le_iff_le, hr]
  rw [Multiset.ext]
  intro z
  rw [offDiagMultiset_def, offDiagMultiset_def, Multiset.count_filter, Multiset.count_filter]
  split_ifs with hz
  · rw [Multiset.count_map, Multiset.count_map]
    by_cases hex : ∃ (p q : Fin m_a), p < q ∧ (t_a p, t_a q) = z
    · rcases hex with ⟨p, q, hpq, rfl⟩
      have hcard_lhs :
          Multiset.card (Finset.univ.val.filter fun idx : DiagramIndex K hw_a hfin k ↦
            (t_a p, t_a q) = K.persistenceDiagram hw_a hfin k idx) =
          barMultiplicity K hw_a hfin k p q := by
        have hfilt : (Finset.univ.filter fun idx : DiagramIndex K hw_a hfin k ↦
            (t_a p, t_a q) = K.persistenceDiagram hw_a hfin k idx).card =
            barMultiplicity K hw_a hfin k p q := by
          let S_filt : Finset (DiagramIndex K hw_a hfin k) :=
            Finset.univ.filter fun idx ↦ (t_a p, t_a q) = K.persistenceDiagram hw_a hfin k idx
          let emb : Fin (barMultiplicity K hw_a hfin k p q) ↪ S_filt :=
            { toFun := fun i ↦ ⟨⟨⟨⟨p, q⟩, hpq⟩, i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (persistenceDiagram_apply K hw_a hfin k ⟨⟨⟨p, q⟩, hpq⟩, i⟩).symm⟩⟩
              inj' := fun i j hij ↦ by
                have hval : (⟨⟨⟨p, q⟩, hpq⟩, i⟩ : DiagramIndex K hw_a hfin k) =
                    ⟨⟨⟨p, q⟩, hpq⟩, j⟩ := congrArg Subtype.val hij
                exact eq_of_heq (Sigma.mk.inj_iff.mp hval).2 }
          have hsurj : Function.Surjective emb := by
            rintro ⟨⟨⟨⟨p', q'⟩, hpq'⟩, i⟩, hval⟩
            have hval' : (t_a p, t_a q) = K.persistenceDiagram hw_a hfin k ⟨⟨⟨p', q'⟩, hpq'⟩, i⟩ :=
              (Finset.mem_filter.mp hval).2
            simp only [persistenceDiagram_apply, Prod.mk.injEq] at hval'
            have hp_eq : p' = p := (strictMono_critThreshold K hfin w_a).injective hval'.1.symm
            have hq_eq : q' = q := (strictMono_critThreshold K hfin w_a).injective hval'.2.symm
            subst hp_eq hq_eq
            exact ⟨i, rfl⟩
          change S_filt.card = barMultiplicity K hw_a hfin k p q
          rw [← Fintype.card_coe]
          exact (Fintype.card_of_bijective ⟨emb.injective, hsurj⟩).symm.trans (Fintype.card_fin _)
        rw [← Finset.filter_val, ← Finset.card_def]
        exact hfilt
      have hcard_rhs :
          Multiset.card (Finset.univ.val.filter fun idx : DiagramIndex K hw_m hfin k ↦
            (t_a p, t_a q) = pushed idx) =
          ∑ r ∈ fiberFinset p, ∑ s ∈ fiberFinset q, barMultiplicity K hw_m hfin k r s := by
        have hpred : ∀ idx : DiagramIndex K hw_m hfin k,
            ((t_a p, t_a q) = pushed idx) ↔
              (idx.1.1.1 ∈ fiberFinset p ∧ idx.1.1.2 ∈ fiberFinset q) := by
          intro idx
          simp only [pushed, Prod.mk.injEq, fiberFinset, Finset.mem_filter, Finset.mem_univ,
            true_and, ← hφ]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(strictMono_critThreshold K hfin w_a).injective h1.symm,
            (strictMono_critThreshold K hfin w_a).injective h2.symm⟩,
            fun ⟨h1, h2⟩ ↦ ⟨congrArg t_a h1.symm, congrArg t_a h2.symm⟩⟩
        have hcard_eq : (Finset.univ.filter fun idx : DiagramIndex K hw_m hfin k ↦
            (t_a p, t_a q) = pushed idx).card =
            ∑ r ∈ fiberFinset p, ∑ s ∈ fiberFinset q, barMultiplicity K hw_m hfin k r s := by
          have hfilter_congr :
              (Finset.univ.filter fun idx : DiagramIndex K hw_m hfin k ↦
                (t_a p, t_a q) = pushed idx) =
              Finset.univ.filter fun idx : DiagramIndex K hw_m hfin k ↦
                idx.1.1.1 ∈ fiberFinset p ∧ idx.1.1.2 ∈ fiberFinset q := by
            ext idx; simp [hpred]
          rw [hfilter_congr, Finset.card_filter, Fintype.sum_sigma]
          have hsum_inner : ∀ x : {pair : Fin m_m × Fin m_m // pair.1 < pair.2},
              (∑ _i : Fin (barMultiplicity K hw_m hfin k x.1.1 x.1.2),
                if x.1.1 ∈ fiberFinset p ∧ x.1.2 ∈ fiberFinset q then (1 : ℕ) else 0) =
              if x.1.1 ∈ fiberFinset p ∧ x.1.2 ∈ fiberFinset q then
                barMultiplicity K hw_m hfin k x.1.1 x.1.2
              else 0 := by
            intro x
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_ite,
              mul_one, mul_zero]
          rw [Finset.sum_congr rfl fun x _ ↦ hsum_inner x, ← Finset.sum_filter]
          have hbij :
              ∑ x ∈ Finset.univ.filter (fun x : {pair : Fin m_m × Fin m_m // pair.1 < pair.2} ↦
                x.1.1 ∈ fiberFinset p ∧ x.1.2 ∈ fiberFinset q),
                barMultiplicity K hw_m hfin k x.1.1 x.1.2 =
              ∑ rs ∈ fiberFinset p ×ˢ fiberFinset q,
                barMultiplicity K hw_m hfin k rs.1 rs.2 := by
            refine Finset.sum_nbij (fun x ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun rs hrs ↦ ?_) (fun _ _ ↦ rfl)
            · rcases Finset.mem_filter.mp hx with ⟨_, h1, h2⟩
              exact Finset.mem_product.mpr ⟨h1, h2⟩
            · rcases Finset.mem_product.mp hrs with ⟨h1, h2⟩
              have hrs_lt : rs.1 < rs.2 := by
                by_contra hnot
                push Not at hnot
                have hφ_le := hφ_mono hnot
                rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2] at hφ_le
                exact not_lt_of_ge hφ_le hpq
              exact ⟨⟨rs, hrs_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
          rw [hbij, Finset.sum_product]
        rw [← Finset.filter_val, ← Finset.card_def]
        exact hcard_eq
      rw [hcard_lhs, hcard_rhs]
      have htel :
          ∑ r ∈ fiberFinset p, ∑ s ∈ fiberFinset q, barMultiplicity K hw_m hfin k r s =
            barMultiplicity K hw_a hfin k p q := by
        have hq_pos : 0 < q.1 := lt_of_le_of_lt (Nat.zero_le _) hpq
        let q' : Fin m_a := ⟨q.1 - 1, by omega⟩
        have hq'q : q' < q := Fin.lt_def.mpr (by simp [q']; omega)
        have hfiber_q_eq : ∀ s : Fin m_m, s ∈ fiberFinset q ↔ rMax q' < s ∧ s ≤ rMax q := by
          intro s
          rw [Finset.mem_filter]
          simp only [Finset.mem_univ, true_and]
          rw [hle_rMax_iff q s, ← not_le, hle_rMax_iff q' s]
          constructor
          · intro hqs; subst hqs
            exact ⟨not_le.mpr hq'q, le_rfl⟩
          · rintro ⟨hgt, hle⟩
            have hq_ge : q ≤ φ s := by
              rw [Fin.le_def]; have : q'.1 < (φ s).1 := not_le.mp hgt; simp [q'] at this; omega
            exact le_antisymm hle hq_ge
        have hsum_s : ∀ r ∈ fiberFinset p,
            ∑ s ∈ fiberFinset q, barMultiplicity K hw_m hfin k r s =
              birthMult K hw_m hfin k r (rMax q') - birthMult K hw_m hfin k r (rMax q) := by
          intro r hr
          have hr_lt_q' : r ≤ rMax q' := (hle_rMax_iff q' r).mpr
            (by rw [(Finset.mem_filter.mp hr).2]; exact Nat.le_pred_of_lt hpq)
          let a0 := (rMax q').1
          let b0 := (rMax q).1
          have hab : a0 ≤ b0 := Fin.le_def.mp ((hle_rMax_iff q (rMax q')).mpr
            (le_of_lt ((hrMax_mem q').symm ▸ hq'q)))
          have hIco : fiberFinset q = (Finset.Ico (a0 + 1) (b0 + 1)).image
              (fun n ↦ if hn : n < m_m then ⟨n, hn⟩ else rMax q) := by
            ext s
            rw [hfiber_q_eq]
            simp only [Finset.mem_image, Finset.mem_Ico, a0, b0, Fin.lt_def, Fin.le_def]
            constructor
            · rintro ⟨h1, h2⟩
              exact ⟨s.1, ⟨by omega, by omega⟩, dite_eq_left s.2⟩
            · rintro ⟨n, ⟨h1, h2⟩, rfl⟩
              have hn : n < m_m := by omega
              rw [dite_eq_left hn]
              dsimp only
              exact ⟨by omega, by omega⟩
          rw [hIco, Finset.sum_image]
          swap
          · intro n₁ hn₁ n₂ hn₂ heq
            have h1 : n₁ < m_m := by have := (Finset.mem_Ico.mp hn₁).2; omega
            have h2 : n₂ < m_m := by have := (Finset.mem_Ico.mp hn₂).2; omega
            dsimp only at heq
            rw [dite_eq_left h1, dite_eq_left h2] at heq
            exact congrArg Fin.val heq
          let g_s : ℕ → ℕ := fun n ↦
            if hn : n < m_m then birthMult K hw_m hfin k r ⟨n, hn⟩ else 0
          have hterm : ∀ n ∈ Finset.Ico (a0 + 1) (b0 + 1),
              barMultiplicity K hw_m hfin k r (if hn : n < m_m then ⟨n, hn⟩ else rMax q) =
                g_s (n - 1) - g_s n := by
            intro n hn
            have hx := Finset.mem_Ico.mp hn
            have hn' : n < m_m := by omega
            have hn1 : n - 1 < m_m := by omega
            dsimp only [g_s]
            rw [dite_eq_left hn', dite_eq_left hn1, dite_eq_left hn']
            have hrs : r < ⟨n, hn'⟩ :=
              Fin.lt_def.mpr (by dsimp only; have : r.1 ≤ a0 := hr_lt_q'; omega)
            rw [barMultiplicity_of_lt K hw_m hfin k hrs]
          rw [Finset.sum_congr rfl hterm]
          have hreindex :
              (∑ n ∈ Finset.Ico (a0 + 1) (b0 + 1), (g_s (n - 1) - g_s n)) =
              ∑ n ∈ Finset.Ico a0 b0, (g_s n - g_s (n + 1)) := by
            refine Finset.sum_nbij (fun n ↦ n - 1) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ h ↦ ?_)
              (fun m hm ↦ ?_) (fun n hn ↦ ?_)
            · have hx := Finset.mem_Ico.mp hn
              exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            · have h1 := (Finset.mem_Ico.mp hn₁).1
              have h2 := (Finset.mem_Ico.mp hn₂).1
              dsimp only at h
              omega
            · have hx := Finset.mem_Ico.mp hm
              exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel m 1⟩
            · have hx := (Finset.mem_Ico.mp hn).1
              rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
          rw [hreindex, sum_Ico_sub_nat a0 b0 hab g_s]
          · have ha0 : a0 < m_m := (rMax q').2
            have hb0 : b0 < m_m := (rMax q).2
            dsimp only [g_s]
            rw [dite_eq_left ha0, dite_eq_left hb0]
          · intro n h1 h2
            have hn : n < m_m := by omega
            have hn1 : n + 1 < m_m := by omega
            dsimp only [g_s]
            rw [dite_eq_left hn1, dite_eq_left hn]
            exact birthMult_antitone_right K hw_m hfin k
              (Fin.le_def.mpr (by dsimp only; have : r.1 ≤ a0 := hr_lt_q'; omega))
              (Fin.le_def.mpr (by dsimp only; omega))
        simp_rw [Finset.sum_congr rfl hsum_s]
        have hsum_r : ∀ s_idx : Fin m_m, rMax p ≤ s_idx →
            ∑ r ∈ fiberFinset p, birthMult K hw_m hfin k r s_idx =
              if hp0 : 0 < p.1 then
                cumBetti K hw_m hfin k (rMax p) s_idx -
                  cumBetti K hw_m hfin k (rMax ⟨p.1 - 1, by omega⟩) s_idx
              else
                cumBetti K hw_m hfin k (rMax p) s_idx := by
          intro s_idx hs_idx
          split_ifs with hp0
          · let p' : Fin m_a := ⟨p.1 - 1, by omega⟩
            have hp'p : p' < p := Fin.lt_def.mpr (by simp [p']; omega)
            have hfiber_p_eq : ∀ r : Fin m_m, r ∈ fiberFinset p ↔ rMax p' < r ∧ r ≤ rMax p := by
              intro r
              rw [Finset.mem_filter]
              simp only [Finset.mem_univ, true_and]
              rw [hle_rMax_iff p r, ← not_le, hle_rMax_iff p' r]
              constructor
              · intro hpr; subst hpr; exact ⟨not_le.mpr hp'p, le_rfl⟩
              · rintro ⟨hgt, hle⟩
                have hp_ge : p ≤ φ r := by
                  rw [Fin.le_def]; have : p'.1 < (φ r).1 := not_le.mp hgt; simp [p'] at this; omega
                exact le_antisymm hle hp_ge
            let c0 := (rMax p').1
            let d0 := (rMax p).1
            have hcd : c0 ≤ d0 := Fin.le_def.mp ((hle_rMax_iff p (rMax p')).mpr
              (le_of_lt ((hrMax_mem p').symm ▸ hp'p)))
            have hIco : fiberFinset p = (Finset.Ico (c0 + 1) (d0 + 1)).image
                (fun n ↦ if hn : n < m_m then ⟨n, hn⟩ else rMax p) := by
              ext r
              rw [hfiber_p_eq]
              simp only [Finset.mem_image, Finset.mem_Ico, Fin.lt_def, Fin.le_def]
              dsimp only [c0, d0]
              constructor
              · rintro ⟨h1, h2⟩
                exact ⟨r.1, ⟨by omega, by omega⟩, dite_eq_left r.2⟩
              · rintro ⟨n, ⟨h1, h2⟩, rfl⟩
                have hn : n < m_m := by omega
                rw [dite_eq_left hn]
                dsimp only
                exact ⟨by omega, by omega⟩
            rw [hIco, Finset.sum_image]
            swap
            · intro n₁ hn₁ n₂ hn₂ heq
              have h1 : n₁ < m_m := by have := (Finset.mem_Ico.mp hn₁).2; omega
              have h2 : n₂ < m_m := by have := (Finset.mem_Ico.mp hn₂).2; omega
              dsimp only at heq
              rw [dite_eq_left h1, dite_eq_left h2] at heq
              exact congrArg Fin.val heq
            let g_r : ℕ → ℕ := fun n ↦
              if hn : n < m_m then
                if hns : ⟨n, hn⟩ ≤ s_idx then cumBetti K hw_m hfin k ⟨n, hn⟩ s_idx else 0
              else 0
            have hterm_r : ∀ n ∈ Finset.Ico (c0 + 1) (d0 + 1),
                birthMult K hw_m hfin k (if hn : n < m_m then ⟨n, hn⟩ else rMax p) s_idx =
                  g_r n - g_r (n - 1) := by
              intro n hn
              have hx := Finset.mem_Ico.mp hn
              have hn' : n < m_m := by omega
              have hn1 : n - 1 < m_m := by omega
              have hpos_n : 0 < n := by omega
              have hns : (⟨n, hn'⟩ : Fin m_m) ≤ s_idx :=
                (Fin.le_def.mpr (by omega : n ≤ d0)).trans hs_idx
              have hn1s : (⟨n - 1, hn1⟩ : Fin m_m) ≤ s_idx :=
                (Fin.le_def.mpr (by omega : n - 1 ≤ d0)).trans hs_idx
              dsimp only [g_r]
              rw [dite_eq_left hn', dite_eq_left hn', dite_eq_left hns,
                dite_eq_left hn1, dite_eq_left hn1s, birthMult_of_pos K hw_m hfin k hpos_n]
            rw [Finset.sum_congr rfl hterm_r]
            have hreindex :
                (∑ n ∈ Finset.Ico (c0 + 1) (d0 + 1), (g_r n - g_r (n - 1))) =
                ∑ n ∈ Finset.Ico c0 d0, (g_r (n + 1) - g_r n) := by
              refine Finset.sum_nbij (fun n ↦ n - 1) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ h ↦ ?_)
                (fun m hm ↦ ?_) (fun n hn ↦ ?_)
              · have hx := Finset.mem_Ico.mp hn
                exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
              · have h1 := (Finset.mem_Ico.mp hn₁).1
                have h2 := (Finset.mem_Ico.mp hn₂).1
                dsimp only at h
                omega
              · have hx := Finset.mem_Ico.mp hm
                exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel m 1⟩
              · have hx := (Finset.mem_Ico.mp hn).1
                rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
            rw [hreindex]
            have htel_r :
                (∑ n ∈ Finset.Ico c0 d0, (g_r (n + 1) - g_r n)) = g_r d0 - g_r c0 := by
              obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hcd
              have hmono_g : ∀ n, c0 ≤ n → n < d0 → g_r n ≤ g_r (n + 1) := by
                intro n h1 h2
                have hn : n < m_m := by omega
                have hn1 : n + 1 < m_m := by omega
                have hns : (⟨n, hn⟩ : Fin m_m) ≤ s_idx :=
                  (Fin.le_def.mpr (by omega : n ≤ d0)).trans hs_idx
                have hn1s : (⟨n + 1, hn1⟩ : Fin m_m) ≤ s_idx :=
                  (Fin.le_def.mpr (by omega : n + 1 ≤ d0)).trans hs_idx
                dsimp only [g_r]
                rw [dite_eq_left hn, dite_eq_left hns, dite_eq_left hn1, dite_eq_left hn1s,
                  cumBetti_of_le K hw_m hfin k hns, cumBetti_of_le K hw_m hfin k hn1s]
                exact K.persistentSimplicialBetti_mono_left hfin hw_m k
                  ((strictMono_critThreshold K hfin w_m).monotone
                    (Fin.le_def.mpr (by dsimp only; omega)))
                  ((strictMono_critThreshold K hfin w_m).monotone hn1s)
              have hgen : ∀ k_step ≤ e,
                  (∑ n ∈ Finset.Ico c0 (c0 + k_step), (g_r (n + 1) - g_r n)) =
                    g_r (c0 + k_step) - g_r c0 := by
                intro k_step hk_step
                induction k_step with
                | zero => simp
                | succ k_step ih =>
                  have hsplit : Finset.Ico c0 (c0 + (k_step + 1)) =
                      insert (c0 + k_step) (Finset.Ico c0 (c0 + k_step)) := by
                    ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                  rw [hsplit, Finset.sum_insert (by simp), ih (by omega)]
                  have h1 : g_r (c0 + k_step) ≤ g_r (c0 + k_step + 1) :=
                    hmono_g (c0 + k_step) (by omega) (by omega)
                  have h2 : g_r c0 ≤ g_r (c0 + k_step) := by
                    clear ih hsplit h1
                    induction k_step with
                    | zero => simp
                    | succ k_step ihk =>
                      exact le_trans (ihk (by omega))
                        (hmono_g (c0 + k_step) (by omega) (by omega))
                  rw [← Nat.add_assoc]
                  omega
              rw [he]
              exact hgen e le_rfl
            rw [htel_r]
            have hc0 : c0 < m_m := (rMax p').2
            have hd0 : d0 < m_m := (rMax p).2
            have hc0s : rMax p' ≤ s_idx := ((hle_rMax_iff p (rMax p')).mpr
              (le_of_lt ((hrMax_mem p').symm ▸ hp'p))).trans hs_idx
            dsimp only [g_r]
            rw [dite_eq_left hd0, dite_eq_left hs_idx, dite_eq_left hc0, dite_eq_left hc0s]
          · push Not at hp0
            let p0 : Fin m_a := ⟨0, by omega⟩
            have hp_zero : p = p0 := Fin.ext (by simp [p0]; omega)
            have hs_idx0 : rMax p0 ≤ s_idx := hp_zero ▸ hs_idx
            rw [hp_zero]
            have hfiber_0_eq : ∀ r : Fin m_m, r ∈ fiberFinset p0 ↔ r ≤ rMax p0 := by
              intro r
              rw [Finset.mem_filter]
              simp only [Finset.mem_univ, true_and]
              rw [hle_rMax_iff p0 r]
              exact ⟨fun h ↦ le_of_eq h,
                fun h ↦ Fin.ext (by have := Fin.le_def.mp h; simp [p0] at this; omega)⟩
            let d0 := (rMax p0).1
            have hIco : fiberFinset p0 = (Finset.range (d0 + 1)).image
                (fun n ↦ if hn : n < m_m then ⟨n, hn⟩ else rMax p0) := by
              ext r
              rw [hfiber_0_eq]
              simp only [Finset.mem_image, Finset.mem_range, Fin.le_def]
              dsimp only [d0]
              constructor
              · intro h; exact ⟨r.1, by omega, dite_eq_left r.2⟩
              · rintro ⟨n, hn, rfl⟩
                have hn' : n < m_m := by omega
                rw [dite_eq_left hn']
                dsimp only
                omega
            rw [hIco, Finset.sum_image]
            swap
            · intro n₁ hn₁ n₂ hn₂ heq
              have h1 : n₁ < m_m := by have := Finset.mem_range.mp hn₁; omega
              have h2 : n₂ < m_m := by have := Finset.mem_range.mp hn₂; omega
              dsimp only at heq
              rw [dite_eq_left h1, dite_eq_left h2] at heq
              exact congrArg Fin.val heq
            let g_0 : ℕ → ℕ := fun n ↦
              if hn : n < m_m then
                if hns : ⟨n, hn⟩ ≤ s_idx then cumBetti K hw_m hfin k ⟨n, hn⟩ s_idx else 0
              else 0
            have hterm_0 : ∀ n ∈ Finset.range (d0 + 1),
                birthMult K hw_m hfin k (if hn : n < m_m then ⟨n, hn⟩ else rMax p0) s_idx =
                  if 0 < n then g_0 n - g_0 (n - 1) else g_0 0 := by
              intro n hn
              have hx := Finset.mem_range.mp hn
              have hn' : n < m_m := by omega
              have hns : (⟨n, hn'⟩ : Fin m_m) ≤ s_idx :=
                (Fin.le_def.mpr (by dsimp only; omega : (⟨n, hn'⟩ : Fin m_m).1 ≤ d0)).trans hs_idx0
              rw [dite_eq_left hn', birthMult_def]
              split_ifs with hpos_n
              · have hn1 : n - 1 < m_m := by omega
                have hn1s : (⟨n - 1, hn1⟩ : Fin m_m) ≤ s_idx :=
                  (Fin.le_def.mpr
                    (by dsimp only; omega : (⟨n - 1, hn1⟩ : Fin m_m).1 ≤ d0)).trans hs_idx0
                dsimp only [g_0]
                rw [dite_eq_left hn', dite_eq_left hns, dite_eq_left hn1, dite_eq_left hn1s]
              · dsimp only at hpos_n
                have hn0 : n = 0 := by omega
                subst hn0
                dsimp only [g_0]
                rw [dite_eq_left hn', dite_eq_left hns]
            rw [Finset.sum_congr rfl hterm_0, sum_range_sub_nat d0 g_0]
            · have hd0 : d0 < m_m := (rMax p0).2
              dsimp only [g_0]
              rw [dite_eq_left hd0, dite_eq_left hs_idx0]
            · intro n hn
              dsimp only [d0] at hn
              have hd0 : (rMax p0).1 < m_m := (rMax p0).2
              have hn' : n < m_m := by omega
              have hn1 : n + 1 < m_m := by omega
              have hns : (⟨n, hn'⟩ : Fin m_m) ≤ s_idx :=
                (Fin.le_def.mpr (by dsimp only; omega : (⟨n, hn'⟩ : Fin m_m).1 ≤ d0)).trans hs_idx0
              have hn1s : (⟨n + 1, hn1⟩ : Fin m_m) ≤ s_idx :=
                (Fin.le_def.mpr
                  (by dsimp only; omega : (⟨n + 1, hn1⟩ : Fin m_m).1 ≤ d0)).trans hs_idx0
              dsimp only [g_0]
              rw [dite_eq_left hn', dite_eq_left hns, dite_eq_left hn1, dite_eq_left hn1s,
                cumBetti_of_le K hw_m hfin k hns, cumBetti_of_le K hw_m hfin k hn1s]
              exact K.persistentSimplicialBetti_mono_left hfin hw_m k
                ((strictMono_critThreshold K hfin w_m).monotone
                  (Fin.le_def.mpr (by dsimp only; omega)))
                ((strictMono_critThreshold K hfin w_m).monotone hn1s)
        have hrp_q' : rMax p ≤ rMax q' := (hle_rMax_iff q' (rMax p)).mpr
          (by rw [hrMax_mem p]; exact Nat.le_pred_of_lt hpq)
        have hrp_q : rMax p ≤ rMax q := (hle_rMax_iff q (rMax p)).mpr
          (by rw [hrMax_mem p]; exact hpq.le)
        have hsum_nat :
            ∑ r ∈ fiberFinset p,
              (birthMult K hw_m hfin k r (rMax q') - birthMult K hw_m hfin k r (rMax q)) =
            (∑ r ∈ fiberFinset p, birthMult K hw_m hfin k r (rMax q')) -
              (∑ r ∈ fiberFinset p, birthMult K hw_m hfin k r (rMax q)) := by
          have hant_r : ∀ r ∈ fiberFinset p,
              birthMult K hw_m hfin k r (rMax q) ≤ birthMult K hw_m hfin k r (rMax q') := by
            intro r hr
            have hr_le : r ≤ rMax q' := (hle_rMax_iff q' r).mpr
              (by rw [(Finset.mem_filter.mp hr).2]; exact Nat.le_pred_of_lt hpq)
            exact birthMult_antitone_right K hw_m hfin k hr_le
              ((hle_rMax_iff q (rMax q')).mpr (by rw [hrMax_mem q']; exact hq'q.le))
          exact Finset.sum_tsub_distrib _ hant_r
        rw [hsum_nat, hsum_r (rMax q') hrp_q', hsum_r (rMax q) hrp_q,
          barMultiplicity_of_lt K hw_a hfin k hpq, birthMult_def, birthMult_def]
        split_ifs with hp0
        · have hp'p : (⟨p.1 - 1, by omega⟩ : Fin m_a) ≤ p := Fin.le_def.mpr (by simp)
          have hcb1 : cumBetti K hw_m hfin k (rMax p) (rMax q') =
              cumBetti K hw_a hfin k p q' :=
            (cumBetti_eq_of_sublevel_eq hfin hw_a hw_m k (Nat.le_pred_of_lt hpq) hrp_q'
              (hsub_eq p) (hsub_eq q')).symm
          have hcb2 : cumBetti K hw_m hfin k (rMax ⟨p.1 - 1, by omega⟩) (rMax q') =
              cumBetti K hw_a hfin k ⟨p.1 - 1, by omega⟩ q' :=
            (cumBetti_eq_of_sublevel_eq hfin hw_a hw_m k (hp'p.trans (Nat.le_pred_of_lt hpq))
              ((hle_rMax_iff q' (rMax ⟨p.1 - 1, by omega⟩)).mpr
                (by rw [hrMax_mem]; exact hp'p.trans (Nat.le_pred_of_lt hpq)))
              (hsub_eq _) (hsub_eq q')).symm
          have hcb3 : cumBetti K hw_m hfin k (rMax p) (rMax q) =
              cumBetti K hw_a hfin k p q :=
            (cumBetti_eq_of_sublevel_eq hfin hw_a hw_m k hpq.le hrp_q
              (hsub_eq p) (hsub_eq q)).symm
          have hcb4 : cumBetti K hw_m hfin k (rMax ⟨p.1 - 1, by omega⟩) (rMax q) =
              cumBetti K hw_a hfin k ⟨p.1 - 1, by omega⟩ q :=
            (cumBetti_eq_of_sublevel_eq hfin hw_a hw_m k (hp'p.trans hpq.le)
              ((hle_rMax_iff q (rMax ⟨p.1 - 1, by omega⟩)).mpr
                (by rw [hrMax_mem]; exact hp'p.trans hpq.le))
              (hsub_eq _) (hsub_eq q)).symm
          rw [hcb1, hcb2, hcb3, hcb4]
        · have hcb1 : cumBetti K hw_m hfin k (rMax p) (rMax q') =
              cumBetti K hw_a hfin k p q' :=
            (cumBetti_eq_of_sublevel_eq hfin hw_a hw_m k (Nat.le_pred_of_lt hpq) hrp_q'
              (hsub_eq p) (hsub_eq q')).symm
          have hcb3 : cumBetti K hw_m hfin k (rMax p) (rMax q) =
              cumBetti K hw_a hfin k p q :=
            (cumBetti_eq_of_sublevel_eq hfin hw_a hw_m k hpq.le hrp_q
              (hsub_eq p) (hsub_eq q)).symm
          rw [hcb1, hcb3]
      exact htel.symm
    · have h0_lhs :
          Multiset.card (Finset.univ.val.filter fun idx : DiagramIndex K hw_a hfin k ↦
            z = K.persistenceDiagram hw_a hfin k idx) = 0 := by
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro idx _ hval
        rw [persistenceDiagram_apply] at hval
        exact hex ⟨idx.1.1.1, idx.1.1.2, idx.1.2, hval.symm⟩
      have h0_rhs :
          Multiset.card (Finset.univ.val.filter fun idx : DiagramIndex K hw_m hfin k ↦
            z = pushed idx) = 0 := by
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro idx _ hval
        simp only [pushed, ← hφ] at hval
        have hle : φ idx.1.1.1 ≤ φ idx.1.1.2 := hφ_mono idx.1.2.le
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hex ⟨φ idx.1.1.1, φ idx.1.1.2, hlt, hval.symm⟩
        · apply hz
          rw [hval, heq]
      rw [h0_lhs, h0_rhs]
  · rfl

end BottleneckOrder

end PreAbstractSimplicialComplex

end
