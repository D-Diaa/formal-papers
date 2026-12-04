module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_9.GroupStructure

import Mathlib.Topology.Algebra.Algebra
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Algebra.Module.ZLattice.Cylinder
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Pontryagin–van Kampen Elementary Abelian Lie Structure

This module proves the Pontryagin–van Kampen elementary abelian Lie structure theorem for compactly
generated Hausdorff locally compact abelian groups whose open subgroups admit locally injective
continuous homomorphisms into finite-dimensional tori, together with the arbitrarily small compact
kernel quotient formulation in both additive and multiplicative forms.

## Main declarations

- `SchwartzBruhat.exists_continuousAddEquiv_elementaryAbelianGroup`: Pontryagin–van Kampen
  elementary abelian Lie structure theorem (additive form).
- `SchwartzBruhat.exists_compact_ker_continuousAddEquiv_elementaryAbelianGroup`: existence of an
  arbitrarily small compact additive subgroup with elementary abelian Lie quotient.
- `SchwartzBruhat.exists_continuousMulEquiv_elementaryAbelianGroup`: multiplicative Pontryagin–van
  Kampen elementary abelian Lie structure theorem.
- `SchwartzBruhat.exists_compact_ker_continuousMulEquiv_elementaryAbelianGroup`: multiplicative
  arbitrarily small compact subgroup with elementary abelian Lie quotient.

## Source correspondence

- Section D.1.9 (Pontryagin–van Kampen structural pairs supporting Lemma D.1.9.1 and Proposition
  D.1.9.2).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Pointwise

namespace SchwartzBruhat

section StructureTheorem

private lemma addGroup_fg_of_compact_gen_quotient_open {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G]
    (hfg : ∃ K : Set G, IsCompact K ∧ AddSubgroup.closure K = ⊤)
    (H : OpenAddSubgroup G) :
    AddGroup.FG (G ⧸ H.toAddSubgroup) := by
  obtain ⟨K, hK_comp, hK_gen⟩ := hfg
  have : DiscreteTopology (G ⧸ H.toAddSubgroup) :=
    QuotientAddGroup.discreteTopology H.isOpen
  let img : Set (G ⧸ H.toAddSubgroup) := QuotientAddGroup.mk '' K
  have himg_fin : img.Finite :=
    (hK_comp.image QuotientAddGroup.continuous_mk).finite_of_discrete
  refine AddGroup.fg_iff.mpr ⟨himg_fin.toFinset, eq_top_iff.mpr ?_, himg_fin.toFinset.finite_toSet⟩
  rintro ⟨x⟩ -
  have hx_mem : x ∈ AddSubgroup.closure K := hK_gen ▸ Set.mem_univ x
  induction hx_mem using AddSubgroup.closure_induction with
  | mem y hy =>
    exact AddSubgroup.subset_closure (himg_fin.mem_toFinset.mpr ⟨y, hy, rfl⟩)
  | zero => exact AddSubgroup.zero_mem _
  | add y z _ _ hy hz =>
    exact AddSubgroup.add_mem _ hy hz
  | neg y _ hy =>
    exact AddSubgroup.neg_mem _ hy

private lemma exists_splitting_of_divisible_open {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G]
    (H : OpenAddSubgroup G)
    (hdiv : ∀ h : H, ∀ k : ℕ, k ≠ 0 → ∃ y : H, k • y = h)
    {r l : ℕ} {d : Fin l → ℕ}
    (eD : (G ⧸ H.toAddSubgroup) ≃+ (Fin r → ℤ) × (∀ i : Fin l, ZMod (d i + 2))) :
    Nonempty (G ≃ₜ+ H × ((Fin r → ℤ) × (∀ i : Fin l, ZMod (d i + 2)))) := by
  classical
  have : DiscreteTopology (G ⧸ H.toAddSubgroup) :=
    QuotientAddGroup.discreteTopology H.isOpen
  let genFree : Fin r → (Fin r → ℤ) × (∀ i : Fin l, ZMod (d i + 2)) :=
    fun j ↦ (Pi.single j (1 : ℤ), 0)
  let genTor : Fin l → (Fin r → ℤ) × (∀ i : Fin l, ZMod (d i + 2)) :=
    fun i ↦ (0, Pi.single i (1 : ZMod (d i + 2)))
  have hex_free : ∀ j : Fin r, ∃ g : G, eD (QuotientAddGroup.mk g) = genFree j := fun j ↦
    ⟨Quotient.out (eD.symm (genFree j)), by simp⟩
  choose gFree hgFree using hex_free
  have hex_tor : ∀ i : Fin l, ∃ g : G,
      eD (QuotientAddGroup.mk g) = genTor i ∧ (d i + 2) • g = 0 := by
    intro i
    obtain ⟨g₀, hg₀⟩ : ∃ g : G, eD (QuotientAddGroup.mk g) = genTor i :=
      ⟨Quotient.out (eD.symm (genTor i)), by simp⟩
    have hmul_zero : QuotientAddGroup.mk ((d i + 2) • g₀ : G) = (0 : G ⧸ H.toAddSubgroup) := by
      apply eD.injective
      rw [QuotientAddGroup.mk_nsmul, map_nsmul, hg₀, map_zero]
      refine Prod.ext (by simp [genTor]) (funext fun j ↦ ?_)
      change (d i + 2) • (Pi.single i (1 : ZMod (d i + 2)) : ∀ k : Fin l, ZMod (d k + 2)) j = 0
      by_cases hji : j = i
      · subst hji
        rw [Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_self]
      · simp [Pi.single_eq_of_ne hji]
    have hmem : (d i + 2) • g₀ ∈ H.toAddSubgroup :=
      (QuotientAddGroup.eq_zero_iff _).mp hmul_zero
    obtain ⟨y, hy⟩ := hdiv ⟨(d i + 2) • g₀, hmem⟩ (d i + 2) (Nat.succ_ne_zero _)
    refine ⟨g₀ - (y : G), ?_, ?_⟩
    · have hy_quot : QuotientAddGroup.mk (y : G) = (0 : G ⧸ H.toAddSubgroup) :=
        (QuotientAddGroup.eq_zero_iff _).mpr y.2
      rw [QuotientAddGroup.mk_sub, hy_quot, sub_zero, hg₀]
    · rw [smul_sub]
      have hy_val : (d i + 2) • (y : G) = (d i + 2) • g₀ := congrArg Subtype.val hy
      rw [hy_val, sub_self]
  choose gTor hgTor hgTor_ord using hex_tor
  let sec : (Fin r → ℤ) × (∀ i : Fin l, ZMod (d i + 2)) →+ G :=
    { toFun p :=
        (∑ j : Fin r, p.1 j • gFree j) + ∑ i : Fin l, (p.2 i).val • gTor i
      map_zero' := by simp
      map_add' p q := by
        simp only [Prod.fst_add, Pi.add_apply, Prod.snd_add]
        have h1 : ∑ j : Fin r, (p.1 j + q.1 j) • gFree j =
            (∑ j : Fin r, p.1 j • gFree j) + ∑ j : Fin r, q.1 j • gFree j := by
          simp_rw [add_zsmul, Finset.sum_add_distrib]
        have h2 : ∑ i : Fin l, (p.2 i + q.2 i).val • gTor i =
            (∑ i : Fin l, (p.2 i).val • gTor i) + ∑ i : Fin l, (q.2 i).val • gTor i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← add_nsmul]
          have hmod : (p.2 i + q.2 i).val = ((p.2 i).val + (q.2 i).val) % (d i + 2) :=
            ZMod.val_add (p.2 i) (q.2 i)
          let qk : ℕ := ((p.2 i).val + (q.2 i).val) / (d i + 2)
          have hk : (p.2 i).val + (q.2 i).val = qk * (d i + 2) + (p.2 i + q.2 i).val := by
            rw [hmod]
            exact (Nat.div_add_mod' ((p.2 i).val + (q.2 i).val) (d i + 2)).symm
          rw [hk, add_nsmul]
          have hqk0 : (qk * (d i + 2)) • gTor i = 0 := by
            rw [mul_comm qk _, mul_nsmul, hgTor_ord i, smul_zero]
          rw [hqk0, zero_add]
        rw [h1, h2]; abel }
  have hsec_proj : ∀ p, eD (QuotientAddGroup.mk (sec p)) = p := by
    intro ⟨z, f⟩
    change eD (QuotientAddGroup.mk
      ((∑ j : Fin r, z j • gFree j) + ∑ i : Fin l, (f i).val • gTor i)) = (z, f)
    rw [QuotientAddGroup.mk_add, map_add]
    have hz : eD (QuotientAddGroup.mk (∑ j : Fin r, z j • gFree j)) = (z, 0) := by
      have hm : (QuotientAddGroup.mk (∑ j : Fin r, z j • gFree j) : G ⧸ H.toAddSubgroup) =
          ∑ j : Fin r, z j • (QuotientAddGroup.mk (gFree j) : G ⧸ H.toAddSubgroup) := by
        change QuotientAddGroup.mk' H.toAddSubgroup _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_zsmul]; rfl
      rw [hm, map_sum]
      simp_rw [map_zsmul, hgFree]
      refine Prod.ext (funext fun k ↦ ?_) (by simp [genFree, Prod.snd_sum])
      simp [genFree, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    have hf : eD (QuotientAddGroup.mk (∑ i : Fin l, (f i).val • gTor i)) = (0, f) := by
      have hm : (QuotientAddGroup.mk (∑ i : Fin l, (f i).val • gTor i) : G ⧸ H.toAddSubgroup) =
          ∑ i : Fin l, (f i).val • (QuotientAddGroup.mk (gTor i) : G ⧸ H.toAddSubgroup) := by
        change QuotientAddGroup.mk' H.toAddSubgroup _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_nsmul]; rfl
      rw [hm, map_sum]
      simp_rw [map_nsmul, hgTor]
      refine Prod.ext (by simp [genTor, Prod.fst_sum]) (funext fun k ↦ ?_)
      simp only [Prod.snd_sum, Finset.sum_apply, genTor]
      rw [Finset.sum_eq_single k]
      · change ((f k).val • (Pi.single k (1 : ZMod (d k + 2)) :
            ∀ i : Fin l, ZMod (d i + 2))) k = f k
        rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      · intro i _ hik
        change ((f i).val • (Pi.single i (1 : ZMod (d i + 2)) :
            ∀ j : Fin l, ZMod (d j + 2))) k = 0
        rw [Pi.smul_apply, Pi.single_eq_of_ne hik.symm, smul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hz, hf]; exact Prod.ext (by simp) (by simp)
  let projD : G →+ (Fin r → ℤ) × (∀ i : Fin l, ZMod (d i + 2)) :=
    eD.toAddMonoidHom.comp (QuotientAddGroup.mk' H.toAddSubgroup)
  have hprojD_cont : Continuous projD :=
    (continuous_of_discreteTopology (f := (eD : G ⧸ H.toAddSubgroup → _))).comp
      QuotientAddGroup.continuous_mk
  have hmemH : ∀ g : G, g - sec (projD g) ∈ H := fun g ↦ by
    have hq0 : QuotientAddGroup.mk (g - sec (projD g)) = (0 : G ⧸ H.toAddSubgroup) := by
      apply eD.injective
      rw [QuotientAddGroup.mk_sub, map_sub, hsec_proj (projD g), map_zero]
      exact sub_self (projD g)
    exact (QuotientAddGroup.eq_zero_iff (g - sec (projD g))).mp hq0
  let toFun : G →+ H × ((Fin r → ℤ) × (∀ i : Fin l, ZMod (d i + 2))) :=
    { toFun g := (⟨g - sec (projD g), hmemH g⟩, projD g)
      map_zero' := by ext <;> simp [projD]
      map_add' g₁ g₂ := by
        ext <;> simp [projD, map_add]; abel }
  let invFun : H × ((Fin r → ℤ) × (∀ i : Fin l, ZMod (d i + 2))) →+ G :=
    { toFun q := (q.1 : G) + sec q.2
      map_zero' := by simp
      map_add' q₁ q₂ := by simp [map_add]; abel }
  have hleft : ∀ g : G, invFun (toFun g) = g := fun g ↦ by
    change (g - sec (projD g)) + sec (projD g) = g
    exact sub_add_cancel _ _
  have hright : ∀ q : H × ((Fin r → ℤ) × (∀ i : Fin l, ZMod (d i + 2))), toFun (invFun q) = q := by
    rintro ⟨h, p⟩
    have hqp : projD ((h : G) + sec p) = p := by
      change eD (QuotientAddGroup.mk ((h : G) + sec p)) = p
      have hh0 : QuotientAddGroup.mk (h : G) = (0 : G ⧸ H.toAddSubgroup) :=
        (QuotientAddGroup.eq_zero_iff _).mpr h.2
      rw [QuotientAddGroup.mk_add, hh0, zero_add, hsec_proj p]
    have h1 : (⟨((h : G) + sec p) - sec (projD ((h : G) + sec p)),
        hmemH ((h : G) + sec p)⟩ : H) = h := by
      apply Subtype.ext
      change ((h : G) + sec p) - sec (projD ((h : G) + sec p)) = (h : G)
      rw [hqp, add_sub_cancel_right]
    change (⟨((h : G) + sec p) - sec (projD ((h : G) + sec p)),
        hmemH ((h : G) + sec p)⟩, projD ((h : G) + sec p)) = (h, p)
    exact Prod.ext h1 hqp
  have hinv_cont : Continuous invFun :=
    (continuous_subtype_val.comp continuous_fst).add
      (continuous_of_discreteTopology.comp continuous_snd)
  have hto_cont : Continuous toFun := by
    refine Continuous.prodMk ?_ hprojD_cont
    rw [continuous_induced_rng]
    change Continuous fun g : G ↦ g - sec (projD g)
    exact continuous_id.sub (continuous_of_discreteTopology.comp hprojD_cont)
  exact ⟨{ toFun := toFun
           invFun := invFun
           left_inv := hleft
           right_inv := hright
           map_add' := toFun.map_add
           continuous_toFun := hto_cont
           continuous_invFun := hinv_cont }⟩

private lemma exists_continuousAddEquiv_euclidean_prod_torus_of_open_lift
    {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (k : ℕ) (f : (Fin k → ℝ) →ₜ+ G) (hf_open : IsOpenMap f)
    (hf_ker_disc : DiscreteTopology (AddMonoidHom.ker (f : (Fin k → ℝ) →+ G))) :
    ∃ (m n : ℕ) (H : OpenAddSubgroup G),
      Nonempty (H ≃ₜ+ EuclideanSpace ℝ (Fin m) × UnitAddTorus (Fin n)) := by
  let H : OpenAddSubgroup G :=
    ⟨(f : (Fin k → ℝ) →+ G).range, by
      change IsOpen (Set.range f)
      rw [← Set.image_univ]
      exact hf_open Set.univ isOpen_univ⟩
  let fH : (Fin k → ℝ) →ₜ+ H :=
    { toFun v := ⟨f v, v, rfl⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' u v := Subtype.ext (map_add f u v)
      continuous_toFun := f.continuous.subtype_mk _ }
  have hfH_surj : Function.Surjective fH := fun ⟨_, v, hv⟩ ↦ ⟨v, Subtype.ext hv⟩
  have hfH_open : IsOpenMap fH := by
    intro U hU
    rw [isOpen_induced_iff]
    refine ⟨f '' U, hf_open U hU, ?_⟩
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨v, hv, hfv⟩
      exact ⟨v, hv, Subtype.ext hfv⟩
    · rintro ⟨v, hv, hfv⟩
      exact ⟨v, hv, congrArg Subtype.val hfv⟩
  have hfH_strict : IsStrictMap fH := hfH_open.isStrictMap fH.continuous
  have hker_eq : (fH : (Fin k → ℝ) →+ H).ker = (f : (Fin k → ℝ) →+ G).ker := by
    ext v
    change (⟨f v, v, rfl⟩ : H) = 0 ↔ f v = 0
    exact Subtype.ext_iff
  let e₁ : ((Fin k → ℝ) ⧸ (fH : (Fin k → ℝ) →+ H).ker) ≃ₜ+ H :=
    ContinuousAddEquiv.quotientKerEquivOfSurjective (fH : (Fin k → ℝ) →+ H) hfH_strict hfH_surj
  have hker_disc' : DiscreteTopology (f : (Fin k → ℝ) →+ G).ker := hf_ker_disc
  obtain ⟨e₂⟩ :=
    AddSubgroup.nonempty_quotient_continuousAddEquiv_unitAddTorus_prod (f : (Fin k → ℝ) →+ G).ker
  let n : ℕ := Module.finrank ℤ ((f : (Fin k → ℝ) →+ G).ker).toIntSubmodule
  let m : ℕ := Module.finrank ℝ (Fin k → ℝ) - n
  let e_eq : ((Fin k → ℝ) ⧸ (fH : (Fin k → ℝ) →+ H).ker) ≃ₜ+
      ((Fin k → ℝ) ⧸ (f : (Fin k → ℝ) →+ G).ker) :=
    AddSubgroup.quotientContinuousAddEquivOfEq hker_eq
  let e_swap : UnitAddTorus (Fin n) × (Fin m → ℝ) ≃ₜ+
      EuclideanSpace ℝ (Fin m) × UnitAddTorus (Fin n) :=
    { toFun p := ((EuclideanSpace.equiv (Fin m) ℝ).symm p.2, p.1)
      invFun q := (q.2, EuclideanSpace.equiv (Fin m) ℝ q.1)
      left_inv p := by ext <;> rfl
      right_inv q := by ext <;> rfl
      map_add' _ _ := rfl
      continuous_toFun :=
        ((EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearEquiv.continuous.comp
          continuous_snd).prodMk continuous_fst
      continuous_invFun :=
        continuous_snd.prodMk
          ((EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearEquiv.continuous.comp
            continuous_fst) }
  exact ⟨m, n, H, ⟨e₁.symm.trans (e_eq.trans (e₂.trans e_swap))⟩⟩

/-- **Pontryagin–van Kampen elementary abelian Lie structure theorem (additive form)**: any
compactly generated Hausdorff locally compact abelian group `G` admitting an open subgroup `O` with
a locally injective continuous homomorphism `Φ : O →ₜ+ UnitAddTorus (Fin N)` is topologically
isomorphic to `ElementaryAbelianGroup sig` for some signature `sig`. -/
theorem exists_continuousAddEquiv_elementaryAbelianGroup {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G]
    (hfg : ∃ K : Set G, IsCompact K ∧ AddSubgroup.closure K = ⊤)
    (O : OpenAddSubgroup G) (N : ℕ) (Φ : O →ₜ+ UnitAddTorus (Fin N)) (W : Set O)
    (hW_open : IsOpen W) (h0W : (0 : O) ∈ W) (hW_ker : ∀ q ∈ W, Φ q = 0 → q = 0) :
    ∃ sig : ElementaryLieSignature, Nonempty (G ≃ₜ+ ElementaryAbelianGroup sig) := by
  obtain ⟨k, f, hf_open, _, hf_ker_disc⟩ :=
    exists_open_local_tangent_lift O N Φ W hW_open h0W hW_ker
  let fG : (Fin k → ℝ) →ₜ+ G :=
    { toFun v := (f v : G)
      map_zero' := congrArg Subtype.val (map_zero f)
      map_add' u v := congrArg Subtype.val (map_add f u v)
      continuous_toFun := continuous_subtype_val.comp f.continuous }
  have hfG_open : IsOpenMap fG := O.isOpen.isOpenMap_subtype_val.comp hf_open
  have hker_eq : (fG : (Fin k → ℝ) →+ G).ker = (f : (Fin k → ℝ) →+ O).ker := by
    ext v
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  have hfG_ker_disc : DiscreteTopology (fG : (Fin k → ℝ) →+ G).ker := by
    rw [hker_eq]; exact hf_ker_disc
  obtain ⟨m, n, H, ⟨eH⟩⟩ :=
    exists_continuousAddEquiv_euclidean_prod_torus_of_open_lift k fG hfG_open hfG_ker_disc
  have hdiv : ∀ h : H, ∀ q : ℕ, q ≠ 0 → ∃ y : H, q • y = h := by
    intro h q hq
    obtain ⟨y₀, hy₀⟩ := divisible_euclidean_prod_torus m n (eH h) hq
    refine ⟨eH.symm y₀, eH.injective ?_⟩
    rw [map_nsmul, eH.apply_symm_apply, hy₀]
  have : AddGroup.FG (G ⧸ H.toAddSubgroup) :=
    addGroup_fg_of_compact_gen_quotient_open hfg H
  obtain ⟨r, l, d, ⟨eD⟩⟩ := exists_addEquiv_discreteFactor (D := G ⧸ H.toAddSubgroup)
  obtain ⟨eSplit⟩ := exists_splitting_of_divisible_open H hdiv eD
  let sig : ElementaryLieSignature := ⟨m, n, r, l, d⟩
  let eFinal : H × ((Fin r → ℤ) × (∀ i : Fin l, ZMod (d i + 2))) ≃ₜ+
      ElementaryAbelianGroup sig :=
    { toFun p := ((eH p.1).1, (eH p.1).2, p.2)
      invFun a := (eH.symm (a.1, a.2.1), a.2.2)
      left_inv p := Prod.ext (by simp) rfl
      right_inv a := by
        change ((eH (eH.symm (a.1, a.2.1))).1, (eH (eH.symm (a.1, a.2.1))).2, a.2.2) = a
        rw [eH.apply_symm_apply]
      map_add' p q := by
        change ((eH (p.1 + q.1)).1, (eH (p.1 + q.1)).2, p.2 + q.2) = _
        rw [map_add]; rfl
      continuous_toFun :=
        ((continuous_fst.comp (eH.continuous.comp continuous_fst))).prodMk
          (((continuous_snd.comp (eH.continuous.comp continuous_fst))).prodMk continuous_snd)
      continuous_invFun :=
        (eH.symm.continuous.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd) }
  exact ⟨sig, ⟨eSplit.trans eFinal⟩⟩

/-- Every identity neighborhood `U` of a compactly generated Hausdorff locally compact abelian group
`G` contains a compact additive subgroup `K` such that `G ⧸ K` is topologically isomorphic to a
canonical model `ElementaryAbelianGroup sig`. -/
theorem exists_compact_ker_continuousAddEquiv_elementaryAbelianGroup {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G]
    (hfg : ∃ K : Set G, IsCompact K ∧ AddSubgroup.closure K = ⊤)
    {U : Set G} (hU : U ∈ 𝓝 (0 : G)) :
    ∃ (K : AddSubgroup G) (sig : ElementaryLieSignature),
      IsCompact (K : Set G) ∧ (K : Set G) ⊆ U ∧
        Nonempty ((G ⧸ K) ≃ₜ+ ElementaryAbelianGroup sig) := by
  obtain ⟨K, N, Φ, W, hK_comp, hK_sub, hT2, hW_open, h0W, hW_ker⟩ :=
    exists_compact_addSubgroup_torus_quotient hU
  have : T2Space (G ⧸ K) := hT2
  obtain ⟨C, hC_comp, hC_gen⟩ := hfg
  have hfgQ : ∃ C' : Set (G ⧸ K), IsCompact C' ∧ AddSubgroup.closure C' = ⊤ := by
    refine ⟨QuotientAddGroup.mk '' C, hC_comp.image QuotientAddGroup.continuous_mk,
      eq_top_iff.mpr ?_⟩
    rintro ⟨x⟩ -
    have hx : x ∈ AddSubgroup.closure C := hC_gen ▸ Set.mem_univ x
    induction hx using AddSubgroup.closure_induction with
    | mem y hy => exact AddSubgroup.subset_closure ⟨y, hy, rfl⟩
    | zero => exact AddSubgroup.zero_mem _
    | add y z _ _ hy hz => exact AddSubgroup.add_mem _ hy hz
    | neg y _ hy => exact AddSubgroup.neg_mem _ hy
  let O : OpenAddSubgroup (G ⧸ K) := ⊤
  let eTop : O ≃ₜ+ (G ⧸ K) :=
    { toFun x := x.1
      invFun x := ⟨x, trivial⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  let Φ' : O →ₜ+ UnitAddTorus (Fin N) :=
    { toFun q := Φ (eTop q)
      map_zero' := by simp
      map_add' x y := by simp
      continuous_toFun := Φ.continuous.comp eTop.continuous }
  let W' : Set O := eTop ⁻¹' W
  obtain ⟨sig, ⟨e⟩⟩ := exists_continuousAddEquiv_elementaryAbelianGroup hfgQ O N Φ' W'
    (hW_open.preimage eTop.continuous) (by simpa [W', eTop] using h0W)
    (fun q hq hΦ0 ↦ eTop.injective (hW_ker (eTop q) hq hΦ0))
  exact ⟨K, sig, hK_comp, hK_sub, ⟨e⟩⟩

/-- **Pontryagin–van Kampen elementary abelian Lie structure theorem (multiplicative form)**: any
compactly generated Hausdorff locally compact abelian group `G` admitting an open subgroup `O` with
a locally injective continuous homomorphism `Φ : O →ₜ* Multiplicative (UnitAddTorus (Fin N))` is
topologically isomorphic to `Multiplicative (ElementaryAbelianGroup sig)` for some `sig`. -/
theorem exists_continuousMulEquiv_elementaryAbelianGroup {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (hfg : ∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤)
    (O : OpenSubgroup G) (N : ℕ)
    (Φ : O →ₜ* Multiplicative (UnitAddTorus (Fin N))) (W : Set O)
    (hW_open : IsOpen W) (h1W : (1 : O) ∈ W) (hW_ker : ∀ q ∈ W, Φ q = 1 → q = 1) :
    ∃ sig : ElementaryLieSignature,
      Nonempty (G ≃ₜ* Multiplicative (ElementaryAbelianGroup sig)) := by
  have : T2Space (Additive G) := inferInstanceAs (T2Space G)
  let O_add : OpenAddSubgroup (Additive G) :=
    { toAddSubgroup := O.toSubgroup.toAddSubgroup
      isOpen' := O.isOpen }
  have hfg_add : ∃ K : Set (Additive G),
      IsCompact K ∧ AddSubgroup.closure K = ⊤ := by
    obtain ⟨K, hK_comp, hK_gen⟩ := hfg
    refine ⟨Additive.ofMul '' K, hK_comp.image continuous_ofMul, eq_top_iff.mpr ?_⟩
    intro x _
    have hx : Additive.toMul x ∈ Subgroup.closure K := hK_gen ▸ Set.mem_univ _
    have hmem : ∀ y, y ∈ Subgroup.closure K →
        Additive.ofMul y ∈ AddSubgroup.closure (Additive.ofMul '' K) := fun y hy ↦ by
      induction hy using Subgroup.closure_induction with
      | mem z hz => exact AddSubgroup.subset_closure ⟨z, hz, rfl⟩
      | one => exact AddSubgroup.zero_mem _
      | mul z₁ z₂ _ _ hz₁ hz₂ => exact AddSubgroup.add_mem _ hz₁ hz₂
      | inv z _ hz => exact AddSubgroup.neg_mem _ hz
    exact hmem _ hx
  let eO : Additive O ≃ₜ+ O_add :=
    { toFun x := ⟨Additive.ofMul ((Additive.toMul x : O) : G), (Additive.toMul x).2⟩
      invFun y := Additive.ofMul ⟨Additive.toMul y.1, y.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      continuous_toFun :=
        (continuous_ofMul.comp (continuous_subtype_val.comp continuous_toMul)).subtype_mk _
      continuous_invFun :=
        continuous_ofMul.comp ((continuous_toMul.comp continuous_subtype_val).subtype_mk _) }
  let Φ_add : O_add →ₜ+ UnitAddTorus (Fin N) :=
    { toFun y := Multiplicative.toAdd (Φ (Additive.toMul (eO.symm y)))
      map_zero' := by
        change Multiplicative.toAdd (Φ (1 : O)) = 0
        rw [map_one, toAdd_one]
      map_add' x y := by
        change Multiplicative.toAdd (Φ (Additive.toMul (eO.symm (x + y)))) = _
        have hcomp : Additive.toMul (eO.symm (x + y)) =
            Additive.toMul (eO.symm x) * Additive.toMul (eO.symm y) := by
          rw [map_add]; rfl
        rw [hcomp, map_mul, toAdd_mul]
      continuous_toFun :=
        continuous_toAdd.comp (Φ.continuous.comp (continuous_toMul.comp eO.symm.continuous)) }
  let W_add : Set O_add := (fun y ↦ Additive.toMul (eO.symm y)) ⁻¹' W
  have hW_add_open : IsOpen W_add :=
    hW_open.preimage (continuous_toMul.comp eO.symm.continuous)
  have h0W_add : (0 : O_add) ∈ W_add := by simpa [W_add] using h1W
  have hW_add_ker : ∀ q ∈ W_add, Φ_add q = 0 → q = 0 := by
    intro q hq hΦ0
    have h1 : Φ (Additive.toMul (eO.symm q)) = 1 := by
      have h0 : Φ_add q = 0 := hΦ0
      change Multiplicative.toAdd (Φ (Additive.toMul (eO.symm q))) = 0 at h0
      exact toAdd_eq_zero.mp h0
    have hq1 := hW_ker _ hq h1
    apply eO.symm.injective
    exact toMul_eq_one.mp hq1
  obtain ⟨sig, ⟨e⟩⟩ := exists_continuousAddEquiv_elementaryAbelianGroup hfg_add O_add N Φ_add
    W_add hW_add_open h0W_add hW_add_ker
  refine ⟨sig, ⟨{
    toFun g := Multiplicative.ofAdd (e (Additive.ofMul g))
    invFun a := Additive.toMul (e.symm (Multiplicative.toAdd a))
    left_inv g := by simp
    right_inv a := by simp
    map_mul' g₁ g₂ := by simp [ofMul_mul, map_add, ofAdd_add]
    continuous_toFun := continuous_ofAdd.comp (e.continuous.comp continuous_ofMul)
    continuous_invFun := continuous_toMul.comp (e.symm.continuous.comp continuous_toAdd) }⟩⟩

/-- Every identity neighborhood `U` of a compactly generated Hausdorff locally compact abelian group
`G` contains a compact subgroup `K` such that `G ⧸ K` is topologically isomorphic to
`Multiplicative (ElementaryAbelianGroup sig)` for some `sig`. -/
theorem exists_compact_ker_continuousMulEquiv_elementaryAbelianGroup {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (hfg : ∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤)
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ (K : Subgroup G) (sig : ElementaryLieSignature),
      IsCompact (K : Set G) ∧ (K : Set G) ⊆ U ∧
        Nonempty ((G ⧸ K) ≃ₜ* Multiplicative (ElementaryAbelianGroup sig)) := by
  have : T2Space (Additive G) := inferInstanceAs (T2Space G)
  have hfg_add : ∃ K' : Set (Additive G),
      IsCompact K' ∧ AddSubgroup.closure K' = ⊤ := by
    obtain ⟨K, hK_comp, hK_gen⟩ := hfg
    refine ⟨Additive.ofMul '' K, hK_comp.image continuous_ofMul, eq_top_iff.mpr ?_⟩
    intro x _
    have hx : Additive.toMul x ∈ Subgroup.closure K := hK_gen ▸ Set.mem_univ _
    have hmem : ∀ y, y ∈ Subgroup.closure K →
        Additive.ofMul y ∈ AddSubgroup.closure (Additive.ofMul '' K) := fun y hy ↦ by
      induction hy using Subgroup.closure_induction with
      | mem z hz => exact AddSubgroup.subset_closure ⟨z, hz, rfl⟩
      | one => exact AddSubgroup.zero_mem _
      | mul z₁ z₂ _ _ hz₁ hz₂ => exact AddSubgroup.add_mem _ hz₁ hz₂
      | inv z _ hz => exact AddSubgroup.neg_mem _ hz
    exact hmem _ hx
  have hU_add : Additive.toMul ⁻¹' U ∈ 𝓝 (0 : Additive G) :=
    continuous_toMul.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨K_add, sig, hK_comp, hK_sub, ⟨e⟩⟩ :=
    exists_compact_ker_continuousAddEquiv_elementaryAbelianGroup hfg_add hU_add
  let K : Subgroup G := K_add.toSubgroup
  let f_fwd : Additive G ⧸ K_add → Additive (G ⧸ K) :=
    QuotientAddGroup.lift K_add
      { toFun x := Additive.ofMul (QuotientGroup.mk (Additive.toMul x : G))
        map_zero' := rfl
        map_add' _ _ := rfl }
      (fun x hx ↦
        congrArg Additive.ofMul ((QuotientGroup.eq_one_iff (Additive.toMul x : G)).mpr hx))
  let f_bwd_mul : G ⧸ K →* Multiplicative (Additive G ⧸ K_add) :=
    QuotientGroup.lift K
      { toFun g := Multiplicative.ofAdd (QuotientAddGroup.mk (Additive.ofMul g))
        map_one' := rfl
        map_mul' _ _ := rfl }
      (fun g hg ↦
        congrArg Multiplicative.ofAdd ((QuotientAddGroup.eq_zero_iff (Additive.ofMul g)).mpr hg))
  let f_bwd : G ⧸ K → Additive G ⧸ K_add := fun q ↦ Multiplicative.toAdd (f_bwd_mul q)
  have hf_fwd_cont : Continuous f_fwd :=
    (QuotientAddGroup.isQuotientMap_mk K_add).continuous_iff.mpr
      (continuous_ofMul.comp (QuotientGroup.continuous_mk.comp continuous_toMul))
  have hf_bwd_cont : Continuous f_bwd :=
    continuous_toAdd.comp ((QuotientGroup.isQuotientMap_mk K).continuous_iff.mpr
      (continuous_ofAdd.comp (QuotientAddGroup.continuous_mk.comp continuous_ofMul)))
  let e_total : (G ⧸ K) ≃ₜ* Multiplicative (ElementaryAbelianGroup sig) :=
    { toFun q := Multiplicative.ofAdd (e (f_bwd q))
      invFun a := Additive.toMul (f_fwd (e.symm (Multiplicative.toAdd a)))
      left_inv q := by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        have hfb : f_bwd (QuotientGroup.mk g) = QuotientAddGroup.mk (Additive.ofMul g) := rfl
        have hff : ∀ x : Additive G,
            Additive.toMul (f_fwd (QuotientAddGroup.mk x)) = QuotientGroup.mk (Additive.toMul x) :=
          fun _ ↦ rfl
        change Additive.toMul (f_fwd (e.symm (Multiplicative.toAdd
          (Multiplicative.ofAdd (e (f_bwd (QuotientGroup.mk g))))))) = QuotientGroup.mk g
        rw [toAdd_ofAdd, e.symm_apply_apply, hfb, hff]
        rfl
      right_inv a := by
        obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (e.symm (Multiplicative.toAdd a))
        have h1 : f_bwd (Additive.toMul (f_fwd (e.symm (Multiplicative.toAdd a)))) =
            e.symm (Multiplicative.toAdd a) := by
          rw [← hx]
          rfl
        change Multiplicative.ofAdd
          (e (f_bwd (Additive.toMul (f_fwd (e.symm (Multiplicative.toAdd a)))))) = a
        rw [h1, e.apply_symm_apply]
        rfl
      map_mul' q₁ q₂ := by
        have hmul : f_bwd (q₁ * q₂) = f_bwd q₁ + f_bwd q₂ := by
          change Multiplicative.toAdd (f_bwd_mul (q₁ * q₂)) = _
          rw [map_mul, toAdd_mul]
        change Multiplicative.ofAdd (e (f_bwd (q₁ * q₂))) =
          Multiplicative.ofAdd (e (f_bwd q₁)) * Multiplicative.ofAdd (e (f_bwd q₂))
        rw [hmul, map_add, ofAdd_add]
      continuous_toFun := continuous_ofAdd.comp (e.continuous.comp hf_bwd_cont)
      continuous_invFun :=
        continuous_toMul.comp (hf_fwd_cont.comp (e.symm.continuous.comp continuous_toAdd)) }
  have hK_comp' : IsCompact (K : Set G) := by
    have heq : (K : Set G) = Additive.toMul '' (K_add : Set (Additive G)) := by
      ext g
      exact ⟨fun hg ↦ ⟨Additive.ofMul g, hg, rfl⟩, fun ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hy⟩
    rw [heq]
    exact hK_comp.image continuous_toMul
  exact ⟨K, sig, hK_comp', fun x hx ↦ hK_sub hx, ⟨e_total⟩⟩

end StructureTheorem

end SchwartzBruhat

end
