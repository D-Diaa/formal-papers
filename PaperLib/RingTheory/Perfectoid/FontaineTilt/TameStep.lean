module

public import PaperLib.RingTheory.Perfectoid.FontaineTilt.TiltAlgebra

import PaperLib.RingTheory.Valuation.Ramification.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tame Unramified and Coprime-Radical Perfectoid Extension Steps

Fix a prime `p`. Building on `PaperLib.RingTheory.Perfectoid.FontaineTilt.TiltAlgebra`, this
module proves the two core finite-extension step theorems used in the tame perfectoid tower
equivalence:

1. **Unramified perfectoid step**
   (`PerfectoidField.henselianDefect_and_isPerfectoidField_of_unramified_step`,
   `PerfectoidField.Tilt.finiteDimensional_and_finrank_of_unramified_step`): adjoining an integral
   root of a monic polynomial with irreducible residue preserves `IsPerfectoidField`, has Henselian
   defect `1`, and preserves `[E' : E]` under tilting.
2. **Coprime-radical perfectoid step**
   (`PerfectoidField.henselianDefect_and_isPerfectoidField_of_radical_step`,
   `PerfectoidField.Tilt.finiteDimensional_and_finrank_of_radical_step`): adjoining a totally
   ramified `m`-th root with `Nat.Coprime m p` preserves `IsPerfectoidField`, has Henselian defect
   `1`, and preserves `[E' : E]` under tilting.
-/

@[expose] public section

noncomputable section

universe u v

open Filter Topology Polynomial IsLocalRing TauCeti.Huber TauCeti.Perfectoid

namespace PerfectoidField

/-! ### 1. Unramified Perfectoid Extension Step -/

section UnramifiedStep

private theorem exists_dvd_sub_pow_valSubring (p : ℕ) [Fact p.Prime] (E : Type*)
    [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsPerfectoidField p E]
    (a : valuationSubring E) :
    ∃ b : valuationSubring E, (p : valuationSubring E) ∣ a - b ^ p := by
  let e := valuationSubringEquivPowerBounded E
  obtain ⟨y, hy⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) (e a)
  obtain ⟨c, hc⟩ := hy
  refine ⟨e.symm y, e.symm c, ?_⟩
  apply e.injective
  rw [map_sub, map_pow, map_mul, map_natCast, e.apply_symm_apply, e.apply_symm_apply]
  exact hc

private theorem unramified_step_integral_basis_and_defect
    {E : Type u} {E' : Type v} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [NontriviallyNormedField E'] [IsUltrametricDist E'] [NormedAlgebra E E']
    [FiniteDimensional E E'] (pb : PowerBasis E E') (hα_norm : ‖pb.gen‖ ≤ 1)
    {g : (valuationSubring E)[X]} (hg_mon : g.Monic) (hg_deg : g.natDegree = pb.dim)
    (hg_eval : (g.map ((algebraMap E E').comp (valuationSubring E).subtype)).eval pb.gen = 0)
    (hg_irr : Irreducible (g.map (IsLocalRing.residue (valuationSubring E)))) :
    ValuationSubring.henselianDefect (valuationSubring_comap_algebraMap E E') = 1 ∧
      ∀ z : E', ‖z‖ ≤ 1 →
        ∃ c : Fin pb.dim → E, (∀ i, ‖c i‖ ≤ 1) ∧ z = ∑ i : Fin pb.dim, c i • pb.gen ^ (i : ℕ) := by
  let A := valuationSubring E
  let B := valuationSubring E'
  let hAB := valuationSubring_comap_algebraMap E E'
  have _instHensA : HenselianLocalRing A := henselianLocalRing_valuationSubring E
  let _instAlgRes : Algebra (ResidueField A) (ResidueField B) :=
    (ValuationSubring.residueFieldMap hAB).toAlgebra
  have _instFinRes : FiniteDimensional (ResidueField A) (ResidueField B) :=
    ValuationSubring.finiteDimensional_residueField_of_comap_eq hAB
  let α₀ : B := ⟨pb.gen, mem_valuationSubring_iff.mpr hα_norm⟩
  let αBar : ResidueField B := IsLocalRing.residue B α₀
  let gBar : (ResidueField A)[X] := g.map (IsLocalRing.residue A)
  have hgBar_mon : gBar.Monic := hg_mon.map _
  have hgBar_deg : gBar.natDegree = pb.dim := (hg_mon.natDegree_map _).trans hg_deg
  let gB : B[X] := g.map (ValuationSubring.restrictAlgebraMap hAB)
  have hgB_eval : gB.eval α₀ = 0 := by
    apply Subtype.ext
    have hmap_sub : gB.map B.subtype = g.map ((algebraMap E E').comp A.subtype) := by
      rw [Polynomial.map_map]
      rfl
    change ((gB.eval α₀ : B) : E') = 0
    rw [← B.subtype_apply (gB.eval α₀), ← Polynomial.eval_map_apply, hmap_sub]
    exact hg_eval
  have hgBar_aeval : Polynomial.aeval αBar gBar = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap (ResidueField A) (ResidueField B)).comp (IsLocalRing.residue A) =
        (IsLocalRing.residue B).comp (ValuationSubring.restrictAlgebraMap hAB) := by
      ext x
      exact ValuationSubring.residueFieldMap_residue hAB x
    rw [hcomp, ← Polynomial.eval₂_map, Polynomial.eval₂_hom, hgB_eval, map_zero]
  have hgBar_min : gBar = minpoly (ResidueField A) αBar :=
    minpoly.eq_of_irreducible_of_monic hg_irr hgBar_aeval hgBar_mon
  have hαBar_int : IsIntegral (ResidueField A) αBar := ⟨gBar, hgBar_mon, hgBar_aeval⟩
  let pbBar := IntermediateField.adjoin.powerBasis hαBar_int
  have hpbBar_dim : pbBar.dim = pb.dim := by
    rw [IntermediateField.adjoin.powerBasis_dim, ← hgBar_min, hgBar_deg]
  have hli_res : LinearIndependent (ResidueField A)
      (fun i : Fin pb.dim ↦ IsLocalRing.residue B (α₀ ^ (i : ℕ))) := by
    let emb :
        IntermediateField.adjoin (ResidueField A) ({αBar} : Set (ResidueField B)) →ₗ[ResidueField A]
          ResidueField B :=
      (IntermediateField.adjoin (ResidueField A) ({αBar} : Set (ResidueField B))).val.toLinearMap
    have hli0 : LinearIndependent (ResidueField A) (fun j : Fin pbBar.dim ↦ emb (pbBar.basis j)) :=
      pbBar.basis.linearIndependent.map' emb
        (LinearMap.ker_eq_bot_of_injective Subtype.val_injective)
    let eFin : Fin pb.dim ≃ Fin pbBar.dim := finCongr hpbBar_dim.symm
    have heq_f : (fun i : Fin pb.dim ↦ IsLocalRing.residue B (α₀ ^ (i : ℕ))) =
        (fun j : Fin pbBar.dim ↦ emb (pbBar.basis j)) ∘ eFin := by
      ext i
      change IsLocalRing.residue B (α₀ ^ (i : ℕ)) = (pbBar.basis (eFin i) : ResidueField B)
      rw [pbBar.basis_eq_pow, IntermediateField.adjoin.powerBasis_gen]
      change IsLocalRing.residue B (α₀ ^ (i : ℕ)) = αBar ^ (i : ℕ)
      rw [map_pow]
    rw [heq_f]
    exact hli0.comp eFin eFin.injective
  have hf_ge : pb.dim ≤ ValuationSubring.inertiaDegree hAB := by
    rw [ValuationSubring.inertiaDegree_def]
    simpa only [Fintype.card_fin] using hli_res.fintype_card_le_finrank
  have hef_le := ValuationSubring.extRamificationIndex_mul_inertiaDegree_le_finrank hAB
  rw [pb.finrank] at hef_le
  have he_pos := ValuationSubring.extRamificationIndex_pos hAB
  have hf_pos := ValuationSubring.inertiaDegree_pos hAB
  have he_eq : ValuationSubring.extRamificationIndex hAB = 1 := by
    nlinarith
  have hf_eq : ValuationSubring.inertiaDegree hAB = pb.dim := by
    nlinarith
  have hdef_eq : ValuationSubring.henselianDefect hAB = 1 := by
    have host := ValuationSubring.finrank_eq_henselianDefect_mul hAB
    rw [pb.finrank, he_eq, hf_eq, mul_one] at host
    exact Nat.eq_of_mul_eq_mul_right pb.dim_pos (by rw [one_mul, ← host])
  refine ⟨hdef_eq, fun z hz ↦ ?_⟩
  let c : Fin pb.dim → E := pb.basis.equivFun z
  have hz_sum : z = ∑ i : Fin pb.dim, c i • pb.gen ^ (i : ℕ) := by
    simpa only [pb.coe_basis] using (pb.basis.sum_equivFun z).symm
  by_cases hall0 : ∀ i : Fin pb.dim, c i = 0
  · refine ⟨c, fun i ↦ ?_, hz_sum⟩
    rw [hall0 i, norm_zero]
    exact zero_le_one
  · push Not at hall0
    obtain ⟨i₀, hi₀⟩ := hall0
    obtain ⟨k, _, hck0, hdiv, hval_eq⟩ :=
      ValuationSubring.valuation_sum_eq_algebraMap_of_residue_linearIndependent hAB hli_res
        (s := Finset.univ) (c := c) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
    have hsum_coe : (∑ j : Fin pb.dim, c j • ((α₀ ^ (j : ℕ) : B) : E')) = z := by
      rw [hz_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hsum_coe, valuation_eq_valuation_iff, norm_algebraMap'] at hval_eq
    have hck_le : ‖c k‖ ≤ 1 := hval_eq ▸ hz
    refine ⟨c, fun i ↦ ?_, hz_sum⟩
    have hmem : c i / c k ∈ A := hdiv i (Finset.mem_univ i)
    rw [mem_valuationSubring_iff, norm_div] at hmem
    exact ((div_le_one (norm_pos_iff.mpr hck0)).mp hmem).trans hck_le

/-- **Unramified perfectoid step (perfection and defect `1`)**: if `E' / E` is generated by a power
basis element `α` (`‖α‖ ≤ 1`) that is a root of a monic polynomial `g ∈ O_E[X]` of degree `[E' : E]`
with irreducible residue in `k_E[X]`, then `E' / E` has Henselian defect `1` and `E'` is a
perfectoid field at `p`. -/
theorem henselianDefect_and_isPerfectoidField_of_unramified_step (p : ℕ) [hp : Fact p.Prime]
    {E : Type u} {E' : Type v} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [IsPerfectoidField p E] [NontriviallyNormedField E'] [IsUltrametricDist E'] [CompleteSpace E']
    [NormedAlgebra E E'] [FiniteDimensional E E'] (pb : PowerBasis E E') (hα_norm : ‖pb.gen‖ ≤ 1)
    {g : (valuationSubring E)[X]} (hg_mon : g.Monic) (hg_deg : g.natDegree = pb.dim)
    (hg_eval : (g.map ((algebraMap E E').comp (valuationSubring E).subtype)).eval pb.gen = 0)
    (hg_irr : Irreducible (g.map (IsLocalRing.residue (valuationSubring E)))) :
    ValuationSubring.henselianDefect (valuationSubring_comap_algebraMap E E') = 1 ∧
      IsPerfectoidField p E' := by
  obtain ⟨hdef_eq, hint_basis⟩ :=
    unramified_step_integral_basis_and_defect pb hα_norm hg_mon hg_deg hg_eval hg_irr
  let A := valuationSubring E
  let B := valuationSubring E'
  let hAB := valuationSubring_comap_algebraMap E E'
  have _instHensB : HenselianLocalRing B := henselianLocalRing_valuationSubring E'
  let _instAlgRes : Algebra (ResidueField A) (ResidueField B) :=
    (ValuationSubring.residueFieldMap hAB).toAlgebra
  have _instFinRes : FiniteDimensional (ResidueField A) (ResidueField B) :=
    ValuationSubring.finiteDimensional_residueField_of_comap_eq hAB
  have _instCharResA : CharP (ResidueField A) p := charP_residueField p E
  have _instPerfResA : PerfectField (ResidueField A) := perfectField_residueField p E
  have _instExpResA : ExpChar (ResidueField A) p := ExpChar.prime hp.out
  have _instCharResB : CharP (ResidueField B) p :=
    charP_of_injective_ringHom (algebraMap (ResidueField A) (ResidueField B)).injective p
  have _instExpResB : ExpChar (ResidueField B) p := ExpChar.prime hp.out
  have _instPerfResB : PerfectField (ResidueField B) :=
    Algebra.IsAlgebraic.perfectField (ResidueField A)
  let α₀ : B := ⟨pb.gen, mem_valuationSubring_iff.mpr hα_norm⟩
  let αBar : ResidueField B := IsLocalRing.residue B α₀
  let gBar : (ResidueField A)[X] := g.map (IsLocalRing.residue A)
  let gB : B[X] := g.map (ValuationSubring.restrictAlgebraMap hAB)
  have hgB_eval : gB.eval α₀ = 0 := by
    apply Subtype.ext
    have hmap_sub : gB.map B.subtype = g.map ((algebraMap E E').comp A.subtype) := by
      rw [Polynomial.map_map]
      rfl
    change ((gB.eval α₀ : B) : E') = 0
    rw [← B.subtype_apply (gB.eval α₀), ← Polynomial.eval_map_apply, hmap_sub]
    exact hg_eval
  have hgBar_aeval : Polynomial.aeval αBar gBar = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap (ResidueField A) (ResidueField B)).comp (IsLocalRing.residue A) =
        (IsLocalRing.residue B).comp (ValuationSubring.restrictAlgebraMap hAB) := by
      ext x
      exact ValuationSubring.residueFieldMap_residue hAB x
    rw [hcomp, ← Polynomial.eval₂_map, Polynomial.eval₂_hom, hgB_eval, map_zero]
  have hα_lift : ∃ β : E', ‖β‖ ≤ 1 ∧ ‖pb.gen - β ^ p‖ ≤ ‖(p : E')‖ := by
    let bCoeff : ℕ → A := fun j ↦ (exists_dvd_sub_pow_valSubring p E (g.coeff j)).choose
    have hbCoeff_dvd : ∀ j : ℕ, (p : A) ∣ g.coeff j - (bCoeff j) ^ p :=
      fun j ↦ (exists_dvd_sub_pow_valSubring p E (g.coeff j)).choose_spec
    let G : A[X] := ∑ j ∈ Finset.range pb.dim, Polynomial.monomial j (bCoeff j) +
      Polynomial.monomial pb.dim 1
    have hG_coeff : ∀ j, G.coeff j = if j < pb.dim then bCoeff j
        else if j = pb.dim then 1 else 0 := fun j ↦ by
      dsimp only [G]
      rw [Polynomial.coeff_add, Polynomial.coeff_monomial,
        show (∑ l ∈ Finset.range pb.dim, Polynomial.monomial l (bCoeff l)).coeff j =
            ∑ l ∈ Finset.range pb.dim, (Polynomial.monomial l (bCoeff l)).coeff j from
          map_sum (Polynomial.lcoeff A j) _ _]
      simp only [Polynomial.coeff_monomial]
      by_cases hlt : j < pb.dim
      · simp only [hlt, ↓reduceIte]
        rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj])
          (fun hj ↦ absurd (Finset.mem_range.mpr hlt) hj)]
        simp [ne_of_gt hlt]
      · simp only [hlt, ↓reduceIte]
        rw [Finset.sum_eq_zero (fun l hl ↦ by
          have hne : l ≠ j := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hl) (not_lt.mp hlt))
          simp [hne]), zero_add]
        by_cases heq : j = pb.dim
        · subst heq
          simp
        · simp [heq]
    have hG_deg : G.natDegree = pb.dim := by
      apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
        rw [hG_coeff m]
        simp [not_lt.mpr hm.le, ne_of_gt hm]
      · rw [hG_coeff pb.dim]
        simp
    have hG_mon : G.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hG_deg, hG_coeff pb.dim]
      simp
    let GBar : (ResidueField A)[X] := G.map (IsLocalRing.residue A)
    have hGBar_frob : GBar.map (frobenius (ResidueField A) p) = gBar := by
      ext j
      rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map, hG_coeff j]
      split_ifs with hlt heq
      · rw [frobenius_def, ← map_pow]
        obtain ⟨q, hq⟩ := hbCoeff_dvd j
        have hp_max : (p : A) ∈ maximalIdeal A := by
          rw [mem_maximalIdeal_valuationSubring_iff]
          simpa using IsPerfectoidField.norm_natCast_lt_one p E
        have hzero : IsLocalRing.residue A (g.coeff j - (bCoeff j) ^ p) = 0 := by
          rw [hq, map_mul, (IsLocalRing.residue_eq_zero_iff _).mpr hp_max, zero_mul]
        rw [map_sub, sub_eq_zero] at hzero
        exact hzero.symm
      · rw [map_one, map_one, heq, ← hg_deg, hg_mon.coeff_natDegree, map_one]
      · rw [map_zero, map_zero,
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_ne (hg_deg ▸ not_lt.mp hlt) (hg_deg.trans_ne (Ne.symm heq))), map_zero]
    have hGBar_eq : GBar = gBar.map (frobeniusEquiv (ResidueField A) p).symm.toRingHom := by
      rw [← hGBar_frob, Polynomial.map_map]
      have hid : (frobeniusEquiv (ResidueField A) p).symm.toRingHom.comp
          (frobenius (ResidueField A) p) = RingHom.id _ := by
        ext r
        exact (frobeniusEquiv (ResidueField A) p).symm_apply_apply r
      rw [hid, Polynomial.map_id]
    let mapFrobSymm : (ResidueField A)[X] ≃+* (ResidueField A)[X] :=
      Polynomial.mapEquiv (frobeniusEquiv (ResidueField A) p).symm
    have hGBar_irr : Irreducible GBar := by
      have hmap_eq : GBar = mapFrobSymm gBar := hGBar_eq
      rw [hmap_eq]
      refine ⟨fun hu ↦ hg_irr.not_isUnit ?_, fun {a b} hab ↦ ?_⟩
      · have hu' : IsUnit (mapFrobSymm.symm (mapFrobSymm gBar)) := hu.map mapFrobSymm.symm
        rwa [mapFrobSymm.symm_apply_apply] at hu'
      · have hab' := congrArg mapFrobSymm.symm hab
        rw [map_mul, mapFrobSymm.symm_apply_apply] at hab'
        rcases hg_irr.isUnit_or_isUnit hab' with ha | hb
        · exact Or.inl (by
            have ha' : IsUnit (mapFrobSymm (mapFrobSymm.symm a)) := ha.map mapFrobSymm
            rwa [mapFrobSymm.apply_symm_apply] at ha')
        · exact Or.inr (by
            have hb' : IsUnit (mapFrobSymm (mapFrobSymm.symm b)) := hb.map mapFrobSymm
            rwa [mapFrobSymm.apply_symm_apply] at hb')
    have hGBar_sep : GBar.Separable := PerfectField.separable_of_irreducible hGBar_irr
    let γBar : ResidueField B := (frobeniusEquiv (ResidueField B) p).symm αBar
    have hγBar_pow : γBar ^ p = αBar := frobeniusEquiv_symm_pow_p (ResidueField B) p αBar
    have hGBar_aeval : Polynomial.aeval γBar GBar = 0 := by
      apply (frobeniusEquiv (ResidueField B) p).injective
      rw [map_zero, coe_frobeniusEquiv]
      have hfrob_comm : (frobenius (ResidueField B) p).comp
          (algebraMap (ResidueField A) (ResidueField B)) =
          (algebraMap (ResidueField A) (ResidueField B)).comp (frobenius (ResidueField A) p) := by
        ext r
        simp only [RingHom.comp_apply, frobenius_def, map_pow]
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
        ← Polynomial.eval_map_apply (frobenius (ResidueField B) p), Polynomial.map_map,
        hfrob_comm, ← Polynomial.map_map, hGBar_frob, Polynomial.eval_map_algebraMap]
      change Polynomial.aeval (γBar ^ p) gBar = 0
      rw [hγBar_pow]
      exact hgBar_aeval
    have hGBar_der_ne : Polynomial.aeval γBar GBar.derivative ≠ 0 := by
      intro hder0
      obtain ⟨uP, vP, huvP⟩ := hGBar_sep
      have h1 := congrArg (Polynomial.aeval γBar) huvP
      rw [map_add, map_mul, map_mul, hGBar_aeval, hder0, mul_zero, mul_zero, add_zero,
        map_one] at h1
      exact zero_ne_one h1
    let GB : B[X] := G.map (ValuationSubring.restrictAlgebraMap hAB)
    have hGB_mon : GB.Monic := hG_mon.map _
    obtain ⟨b₀, hb₀⟩ := IsLocalRing.residue_surjective γBar
    have hres_comp : (IsLocalRing.residue B).comp (ValuationSubring.restrictAlgebraMap hAB) =
        (algebraMap (ResidueField A) (ResidueField B)).comp (IsLocalRing.residue A) := by
      ext x
      exact (ValuationSubring.residueFieldMap_residue hAB x).symm
    have hGB_eval_res : IsLocalRing.residue B (GB.eval b₀) = 0 := by
      rw [← Polynomial.eval₂_hom, Polynomial.eval₂_map, hres_comp, ← Polynomial.eval₂_map, hb₀]
      exact hGBar_aeval
    have hGB_der_res : IsLocalRing.residue B (GB.derivative.eval b₀) ≠ 0 := by
      have hder_map : GB.derivative.map (IsLocalRing.residue B) =
          GBar.derivative.map (algebraMap (ResidueField A) (ResidueField B)) := by
        rw [← Polynomial.derivative_map, ← Polynomial.derivative_map]
        congr 1
        rw [Polynomial.map_map, hres_comp, ← Polynomial.map_map]
      rw [← Polynomial.eval_map_apply (IsLocalRing.residue B), hder_map, hb₀,
        Polynomial.eval_map_algebraMap]
      exact hGBar_der_ne
    have hGB_eval_max : GB.eval b₀ ∈ maximalIdeal B :=
      (IsLocalRing.residue_eq_zero_iff _).mp hGB_eval_res
    have hGB_der_unit : IsUnit (GB.derivative.eval b₀) := by
      rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
      exact hGB_der_res
    obtain ⟨β₀, hβ₀_root, hβ₀_mem⟩ :=
      HenselianLocalRing.is_henselian GB hGB_mon b₀ hGB_eval_max hGB_der_unit
    have hβ₀_res : IsLocalRing.residue B β₀ = γBar := by
      rw [← hb₀, ← sub_eq_zero, ← map_sub]
      exact (IsLocalRing.residue_eq_zero_iff _).mpr hβ₀_mem
    have hgB_modP : (p : B) ∣ gB.eval (β₀ ^ p) := by
      have hsum_pow_dvd : ∀ (s : Finset ℕ) (fTerm : ℕ → B),
          (p : B) ∣ (∑ j ∈ s, fTerm j) ^ p - ∑ j ∈ s, (fTerm j) ^ p := by
        intro s fTerm
        classical
        induction s using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty, Finset.sum_empty, zero_pow hp.out.ne_zero, sub_self]
          exact dvd_zero _
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj]
          have hadd_p : (p : B) ∣
              (fTerm j + ∑ l ∈ s, fTerm l) ^ p - ((fTerm j) ^ p + (∑ l ∈ s, fTerm l) ^ p) := by
            refine ⟨∑ k ∈ Finset.Ioo 0 p,
              (fTerm j) ^ k * (∑ l ∈ s, fTerm l) ^ (p - k) * ((p.choose k / p : ℕ) : B), ?_⟩
            rw [add_pow_prime_eq' hp.out]
            ring
          have hsplit : (fTerm j + ∑ l ∈ s, fTerm l) ^ p -
              ((fTerm j) ^ p + ∑ l ∈ s, (fTerm l) ^ p) =
              ((fTerm j + ∑ l ∈ s, fTerm l) ^ p - ((fTerm j) ^ p + (∑ l ∈ s, fTerm l) ^ p)) +
                ((∑ l ∈ s, fTerm l) ^ p - ∑ l ∈ s, (fTerm l) ^ p) := by
            ring
          rw [hsplit]
          exact dvd_add hadd_p ih
      have hGB_zero : (GB.eval β₀) ^ p = 0 := by
        rw [hβ₀_root.eq_zero, zero_pow hp.out.ne_zero]
      have hdvd_diff : (p : B) ∣ gB.eval (β₀ ^ p) - (GB.eval β₀) ^ p := by
        rw [gB.eval_eq_sum_range' (lt_of_eq_of_lt (hg_mon.natDegree_map _ |>.trans hg_deg)
          (Nat.lt_succ_self pb.dim)),
          GB.eval_eq_sum_range' (lt_of_eq_of_lt (hG_mon.natDegree_map _ |>.trans hG_deg)
            (Nat.lt_succ_self pb.dim))]
        have h1 := hsum_pow_dvd (Finset.range (pb.dim + 1)) (fun j ↦ GB.coeff j * β₀ ^ j)
        have h2 : (p : B) ∣
            (∑ j ∈ Finset.range (pb.dim + 1), gB.coeff j * (β₀ ^ p) ^ j) -
              ∑ j ∈ Finset.range (pb.dim + 1), (GB.coeff j * β₀ ^ j) ^ p := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.dvd_sum fun j hj ↦ ?_
          rw [Finset.mem_range, Nat.lt_succ_iff] at hj
          rw [← pow_mul, mul_pow, ← pow_mul, mul_comm j p, ← sub_mul, Polynomial.coeff_map,
            Polynomial.coeff_map]
          refine dvd_mul_of_dvd_left ?_ _
          rcases lt_or_eq_of_le hj with hlt | rfl
          · have hGj : G.coeff j = bCoeff j := by
              rw [hG_coeff j]
              simp only [hlt, ↓reduceIte]
            rw [hGj, ← map_pow, ← map_sub]
            obtain ⟨r, hr⟩ := hbCoeff_dvd j
            exact ⟨ValuationSubring.restrictAlgebraMap hAB r, by rw [hr, map_mul, map_natCast]⟩
          · have hGdim : G.coeff pb.dim = 1 := by
              rw [hG_coeff pb.dim]
              simp
            rw [hGdim, ← hg_deg, hg_mon.coeff_natDegree, map_one, one_pow, sub_self]
            exact dvd_zero _
        have hcomb : (∑ j ∈ Finset.range (pb.dim + 1), gB.coeff j * (β₀ ^ p) ^ j) -
            (∑ j ∈ Finset.range (pb.dim + 1), GB.coeff j * β₀ ^ j) ^ p =
            ((∑ j ∈ Finset.range (pb.dim + 1), gB.coeff j * (β₀ ^ p) ^ j) -
              ∑ j ∈ Finset.range (pb.dim + 1), (GB.coeff j * β₀ ^ j) ^ p) -
              ((∑ j ∈ Finset.range (pb.dim + 1), GB.coeff j * β₀ ^ j) ^ p -
                ∑ j ∈ Finset.range (pb.dim + 1), (GB.coeff j * β₀ ^ j) ^ p) := by
          ring
        rw [hcomb]
        exact dvd_sub h2 h1
      rwa [hGB_zero, sub_zero] at hdvd_diff
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hgB_eval
    have hQ_der : Q.eval α₀ = gB.derivative.eval α₀ := by
      have hd := congrArg Polynomial.derivative hQ
      rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul] at hd
      have hev := congrArg (Polynomial.eval α₀) hd
      simpa using hev.symm
    have hgBar_sep : gBar.Separable := PerfectField.separable_of_irreducible hg_irr
    have hgBar_der_ne : Polynomial.aeval αBar gBar.derivative ≠ 0 := by
      intro hder0
      obtain ⟨uP, vP, huvP⟩ := hgBar_sep
      have h1 := congrArg (Polynomial.aeval αBar) huvP
      rw [map_add, map_mul, map_mul, hgBar_aeval, hder0, mul_zero, mul_zero, add_zero,
        map_one] at h1
      exact zero_ne_one h1
    have hQ_unit : IsUnit (Q.eval (β₀ ^ p)) := by
      rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
      have hres_eq : IsLocalRing.residue B (β₀ ^ p) = IsLocalRing.residue B α₀ := by
        rw [map_pow, hβ₀_res, hγBar_pow]
      rw [← Polynomial.eval_map_apply (IsLocalRing.residue B), hres_eq,
        Polynomial.eval_map_apply (IsLocalRing.residue B), hQ_der]
      have hder_map : gB.derivative.map (IsLocalRing.residue B) =
          gBar.derivative.map (algebraMap (ResidueField A) (ResidueField B)) := by
        rw [← Polynomial.derivative_map, ← Polynomial.derivative_map]
        congr 1
        rw [Polynomial.map_map, hres_comp, ← Polynomial.map_map]
      rw [← Polynomial.eval_map_apply (IsLocalRing.residue B), hder_map,
        Polynomial.eval_map_algebraMap]
      exact hgBar_der_ne
    have hQ_norm : ‖((Q.eval (β₀ ^ p) : B) : E')‖ = 1 := isUnit_valuationSubring_iff.mp hQ_unit
    obtain ⟨cP, hcP⟩ := hgB_modP
    have hgB_norm : ‖((gB.eval (β₀ ^ p) : B) : E')‖ ≤ ‖(p : E')‖ := by
      have hcP_val : ((gB.eval (β₀ ^ p) : B) : E') = (p : E') * (cP : E') := by
        simpa using congrArg (Subtype.val : B → E') hcP
      rw [hcP_val, norm_mul]
      calc
        ‖(p : E')‖ * ‖(cP : E')‖ ≤ ‖(p : E')‖ * 1 :=
          mul_le_mul_of_nonneg_left (mem_valuationSubring_iff.mp cP.2) (norm_nonneg _)
        _ = ‖(p : E')‖ := mul_one _
    have hprod_eval : ((gB.eval (β₀ ^ p) : B) : E') =
        ((β₀ : E') ^ p - pb.gen) * ((Q.eval (β₀ ^ p) : B) : E') := by
      have hev := congrArg (fun x : B ↦ (x : E')) (congrArg (Polynomial.eval (β₀ ^ p)) hQ)
      simpa using hev
    refine ⟨(β₀ : E'), mem_valuationSubring_iff.mp β₀.2, ?_⟩
    rw [norm_sub_rev]
    calc
      ‖(β₀ : E') ^ p - pb.gen‖ =
          ‖(β₀ : E') ^ p - pb.gen‖ * ‖((Q.eval (β₀ ^ p) : B) : E')‖ := by
        rw [hQ_norm, mul_one]
      _ = ‖((gB.eval (β₀ ^ p) : B) : E')‖ := by rw [← norm_mul, ← hprod_eval]
      _ ≤ ‖(p : E')‖ := hgB_norm
  refine ⟨hdef_eq, isPerfectoidField_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro ε hε
    obtain ⟨x₀, hx₀1, hx₀ε⟩ := IsPerfectoidField.exists_one_lt_norm_lt p (K := E) hε
    refine ⟨algebraMap E E' x₀, ?_, ?_⟩
    · rwa [norm_algebraMap']
    · rwa [norm_algebraMap']
  · rw [← map_natCast (algebraMap E E') p, norm_algebraMap']
    exact IsPerfectoidField.norm_natCast_lt_one p E
  · intro zMod
    obtain ⟨xPB, rfl⟩ := Ideal.Quotient.mk_surjective zMod
    have hx_le : ‖(xPB : E')‖ ≤ 1 :=
      isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp xPB.2)
    obtain ⟨c, hc_le, hx_sum⟩ := hint_basis (xPB : E') hx_le
    obtain ⟨β, hβ_le, hβ_diff⟩ := hα_lift
    obtain ⟨y, hy_le, hy_diff⟩ := exists_sum_pow_approx p Finset.univ
      (fun i : Fin pb.dim ↦ c i • pb.gen ^ (i : ℕ)) fun i _ ↦ by
        obtain ⟨d, hd_le, hd_diff⟩ := exists_norm_sub_pow_le_natCast p E (hc_le i)
        refine ⟨d • β ^ (i : ℕ), ?_, ?_⟩
        · rw [norm_smul, norm_pow]
          calc
            ‖d‖ * ‖β‖ ^ (i : ℕ) ≤ 1 * 1 :=
              mul_le_mul hd_le (pow_le_one₀ (norm_nonneg _) hβ_le)
                (pow_nonneg (norm_nonneg _) _) zero_le_one
            _ = 1 := one_mul 1
        · rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← pow_mul, mul_comm (i : ℕ) p, pow_mul,
            ← map_pow]
          have hsplit : algebraMap E E' (c i) * pb.gen ^ (i : ℕ) -
              algebraMap E E' (d ^ p) * (β ^ p) ^ (i : ℕ) =
              algebraMap E E' (c i - d ^ p) * pb.gen ^ (i : ℕ) +
                algebraMap E E' (d ^ p) * (pb.gen ^ (i : ℕ) - (β ^ p) ^ (i : ℕ)) := by
            rw [map_sub]
            ring
          rw [hsplit]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · rw [norm_mul, norm_algebraMap', norm_pow]
            have hp_eq : ‖(p : E)‖ = ‖(p : E')‖ := by
              rw [← map_natCast (algebraMap E E') p, norm_algebraMap']
            calc
              ‖c i - d ^ p‖ * ‖pb.gen‖ ^ (i : ℕ) ≤ ‖(p : E')‖ * 1 :=
                mul_le_mul (hp_eq ▸ hd_diff) (pow_le_one₀ (norm_nonneg _) hα_norm)
                  (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
              _ = ‖(p : E')‖ := mul_one _
          · rw [norm_mul, norm_algebraMap', norm_pow]
            have hβp_le : ‖β ^ p‖ ≤ 1 := by
              rw [norm_pow]
              exact pow_le_one₀ (norm_nonneg _) hβ_le
            have hpow_diff := norm_pow_sub_pow_le_of_norm_le_one hα_norm hβp_le (i : ℕ)
            calc
              ‖d‖ ^ p * ‖pb.gen ^ (i : ℕ) - (β ^ p) ^ (i : ℕ)‖ ≤ 1 * ‖pb.gen - β ^ p‖ :=
                mul_le_mul (pow_le_one₀ (norm_nonneg _) hd_le) hpow_diff (norm_nonneg _)
                  zero_le_one
              _ ≤ 1 * ‖(p : E')‖ := mul_le_mul_of_nonneg_left hβ_diff zero_le_one
              _ = ‖(p : E')‖ := one_mul _
    refine ⟨Ideal.Quotient.mk _
      ⟨y, mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr hy_le)⟩, ?_⟩
    dsimp only
    rw [← map_pow, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton,
      powerBoundedSubring.dvd_iff_norm_le]
    simpa [hx_sum] using hy_diff

/-- **Unramified perfectoid step (tilt degree preservation)**: for a characteristic-zero perfectoid
field `E` and an unramified extension `E' / E` satisfying `[IsPerfectoidField p E']`, `Tilt p E'` is
finite-dimensional over `Tilt p E` with `[Tilt p E' : Tilt p E] = [E' : E]`. -/
theorem Tilt.finiteDimensional_and_finrank_of_unramified_step (p : ℕ) [Fact p.Prime]
    {E : Type u} {E' : Type v} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [CharZero E] [IsPerfectoidField p E] [NontriviallyNormedField E'] [IsUltrametricDist E']
    [CompleteSpace E'] [IsPerfectoidField p E'] [NormedAlgebra E E'] [FiniteDimensional E E']
    (pb : PowerBasis E E') (hα_norm : ‖pb.gen‖ ≤ 1) {g : (valuationSubring E)[X]}
    (hg_mon : g.Monic) (hg_deg : g.natDegree = pb.dim)
    (hg_eval : (g.map ((algebraMap E E').comp (valuationSubring E).subtype)).eval pb.gen = 0)
    (hg_irr : Irreducible (g.map (IsLocalRing.residue (valuationSubring E)))) :
    let _instAlgTilt : Algebra (Tilt p E) (Tilt p E') := (Tilt.mapAlgebra p E E').toAlgebra
    FiniteDimensional (Tilt p E) (Tilt p E') ∧
      Module.finrank (Tilt p E) (Tilt p E') = Module.finrank E E' := by
  let _instAlgTilt : Algebra (Tilt p E) (Tilt p E') := (Tilt.mapAlgebra p E E').toAlgebra
  let _instNATilt : NormedAlgebra (Tilt p E) (Tilt p E') :=
    { _instAlgTilt with
      norm_smul_le := fun r x ↦ by
        change ‖Tilt.mapAlgebra p E E' r * x‖ ≤ ‖r‖ * ‖x‖
        rw [norm_mul, Tilt.norm_mapAlgebra] }
  obtain ⟨hdef, hint_basis⟩ :=
    unramified_step_integral_basis_and_defect pb hα_norm hg_mon hg_deg hg_eval hg_irr
  obtain ⟨αTilt, hαTilt_le, hαTilt_diff⟩ := exists_tilt_sharp_approx p E' hα_norm
  obtain ⟨ϖTilt, hϖTilt_norm⟩ := Tilt.exists_norm_eq p E (p : E)
  have hpE_ne : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hϖ_pos : 0 < ‖ϖTilt‖ := by
    rw [hϖTilt_norm]
    exact norm_pos_iff.mpr hpE_ne
  have hϖ_lt : ‖ϖTilt‖ < 1 := by
    rw [hϖTilt_norm]
    exact IsPerfectoidField.norm_natCast_lt_one p E
  have hϖ_ne : ϖTilt ≠ 0 := norm_pos_iff.mp hϖ_pos
  have hp_norm_eq : ‖(p : E')‖ = ‖(p : E)‖ := by
    rw [← map_natCast (algebraMap E E') p, norm_algebraMap']
  obtain ⟨_instFinTilt, hfin_le⟩ :=
    finiteDimensional_and_finrank_le_of_contraction (F := Tilt p E) (F' := Tilt p E')
      (fun i : Fin pb.dim ↦ αTilt ^ (i : ℕ)) hϖ_pos hϖ_lt one_pos fun x hx ↦ by
        obtain ⟨c, hc_le, hx_sharp⟩ := hint_basis (Tilt.sharp x)
          ((Tilt.norm_eq_norm_sharp x).symm ▸ hx)
        let u : Fin pb.dim → Tilt p E :=
          fun i ↦ (exists_tilt_sharp_approx p E (hc_le i)).choose
        have hu_le : ∀ i, ‖u i‖ ≤ 1 :=
          fun i ↦ (exists_tilt_sharp_approx p E (hc_le i)).choose_spec.1
        have hu_diff : ∀ i, ‖Tilt.sharp (u i) - c i‖ ≤ ‖(p : E)‖ :=
          fun i ↦ (exists_tilt_sharp_approx p E (hc_le i)).choose_spec.2
        let y : Tilt p E' := ∑ i : Fin pb.dim, u i • αTilt ^ (i : ℕ)
        have hterm_le :
            ∀ i ∈ (Finset.univ : Finset (Fin pb.dim)), ‖u i • αTilt ^ (i : ℕ)‖ ≤ 1 := by
          intro i _
          rw [norm_smul, norm_pow]
          calc
            ‖u i‖ * ‖αTilt‖ ^ (i : ℕ) ≤ 1 * 1 :=
              mul_le_mul (hu_le i) (pow_le_one₀ (norm_nonneg _) hαTilt_le)
                (pow_nonneg (norm_nonneg _) _) zero_le_one
            _ = 1 := one_mul 1
        obtain ⟨hy_le, hy_sum_diff⟩ :=
          norm_sharp_sum_sub_sum_sharp_le_natCast p E' Finset.univ
            (fun i : Fin pb.dim ↦ u i • αTilt ^ (i : ℕ)) hterm_le
        let d : Tilt p E' := x - y
        have hd_le : ‖d‖ ≤ 1 := by
          dsimp only [d]
          rw [sub_eq_add_neg]
          exact (IsUltrametricDist.norm_add_le_max x (-y)).trans (max_le hx (by rwa [norm_neg]))
        have hadd_dy : ‖Tilt.sharp (d + y) - (Tilt.sharp d + Tilt.sharp y)‖ ≤ ‖(p : E')‖ :=
          norm_sharp_add_sub_le_natCast p E' hd_le hy_le
        have hd_add_y : d + y = x := sub_add_cancel x y
        rw [hd_add_y] at hadd_dy
        have hsum_terms : ‖(∑ i : Fin pb.dim, Tilt.sharp (u i • αTilt ^ (i : ℕ))) -
            Tilt.sharp x‖ ≤ ‖(p : E')‖ := by
          rw [hx_sharp, ← Finset.sum_sub_distrib]
          classical
          induction (Finset.univ : Finset (Fin pb.dim)) using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty, norm_zero]
            exact norm_nonneg _
          | @insert i s hi ih =>
            rw [Finset.sum_insert hi]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
            rw [Algebra.smul_def, Algebra.smul_def]
            change ‖Tilt.sharp (Tilt.mapAlgebra p E E' (u i) * αTilt ^ (i : ℕ)) -
              algebraMap E E' (c i) * pb.gen ^ (i : ℕ)‖ ≤ ‖(p : E')‖
            rw [map_mul, Tilt.sharp_mapAlgebra, map_pow]
            have hsplit : algebraMap E E' (Tilt.sharp (u i)) * (Tilt.sharp αTilt) ^ (i : ℕ) -
                algebraMap E E' (c i) * pb.gen ^ (i : ℕ) =
                algebraMap E E' (Tilt.sharp (u i) - c i) * (Tilt.sharp αTilt) ^ (i : ℕ) +
                  algebraMap E E' (c i) * ((Tilt.sharp αTilt) ^ (i : ℕ) - pb.gen ^ (i : ℕ)) := by
              rw [map_sub]
              ring
            rw [hsplit]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
            · rw [norm_mul, norm_algebraMap', norm_pow]
              have hTilt_sharp_le : ‖Tilt.sharp αTilt‖ ≤ 1 :=
                (Tilt.norm_eq_norm_sharp αTilt).symm ▸ hαTilt_le
              calc
                ‖Tilt.sharp (u i) - c i‖ * ‖Tilt.sharp αTilt‖ ^ (i : ℕ) ≤ ‖(p : E')‖ * 1 :=
                  mul_le_mul (hp_norm_eq ▸ hu_diff i)
                    (pow_le_one₀ (norm_nonneg _) hTilt_sharp_le)
                    (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
                _ = ‖(p : E')‖ := mul_one _
            · rw [norm_mul, norm_algebraMap']
              have hpow_diff := norm_pow_sub_pow_le_of_norm_le_one
                ((Tilt.norm_eq_norm_sharp αTilt).symm ▸ hαTilt_le) hα_norm (i : ℕ)
              calc
                ‖c i‖ * ‖(Tilt.sharp αTilt) ^ (i : ℕ) - pb.gen ^ (i : ℕ)‖ ≤
                    1 * ‖Tilt.sharp αTilt - pb.gen‖ :=
                  mul_le_mul (hc_le i) hpow_diff (norm_nonneg _) zero_le_one
                _ ≤ 1 * ‖(p : E')‖ := mul_le_mul_of_nonneg_left hαTilt_diff zero_le_one
                _ = ‖(p : E')‖ := one_mul _
        have hd_norm : ‖d‖ ≤ ‖ϖTilt‖ := by
          rw [Tilt.norm_eq_norm_sharp, hϖTilt_norm, ← hp_norm_eq]
          have hsplit : Tilt.sharp d =
              -(Tilt.sharp x - (Tilt.sharp d + Tilt.sharp y)) -
                ((Tilt.sharp y - ∑ i : Fin pb.dim, Tilt.sharp (u i • αTilt ^ (i : ℕ))) +
                  ((∑ i : Fin pb.dim, Tilt.sharp (u i • αTilt ^ (i : ℕ))) - Tilt.sharp x)) := by
            ring
          rw [hsplit, sub_eq_add_neg]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · rw [norm_neg]
            exact hadd_dy
          · rw [norm_neg]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy_sum_diff hsum_terms)
        refine ⟨u, ϖTilt⁻¹ • d, hu_le, ?_, ?_⟩
        · rw [norm_smul, norm_inv]
          exact inv_mul_le_one_of_le₀ hd_norm hϖ_pos.le
        · rw [smul_smul, mul_inv_cancel₀ hϖ_ne, one_smul]
          exact (add_sub_cancel y x).symm
  have hfin_le' : Module.finrank (Tilt p E) (Tilt p E') ≤ Module.finrank E E' := by
    rwa [pb.finrank]
  exact ⟨_instFinTilt, (Tilt.finrank_and_henselianDefect_of_finrank_le p E E' hdef hfin_le').1⟩

end UnramifiedStep

/-! ### 2. Coprime-Radical Perfectoid Extension Step -/

section RadicalStep

private theorem norm_sum_eq_sup_of_distinct_cosets {E : Type u} {E' : Type v}
    [NormedField E] [NormedField E'] [IsUltrametricDist E']
    [NormedAlgebra E E'] {m : ℕ} (hm : 0 < m) {π : E'} (hπ0 : π ≠ 0)
    (hcoset : ∀ k, 1 ≤ k → k < m → ∀ c : E, ‖π‖ ^ k ≠ ‖c‖) (c : Fin m → E) :
    ‖∑ i : Fin m, c i • π ^ (i : ℕ)‖ =
      Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
        (fun i : Fin m ↦ ‖c i‖ * ‖π‖ ^ (i : ℕ)) := by
  have _instNe : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let term : Fin m → E' := fun i ↦ c i • π ^ (i : ℕ)
  have hterm_norm : ∀ i : Fin m, ‖term i‖ = ‖c i‖ * ‖π‖ ^ (i : ℕ) := by
    intro i
    dsimp only [term]
    rw [norm_smul, norm_pow]
  have hle : ‖∑ i : Fin m, term i‖ ≤
      Finset.sup' Finset.univ Finset.univ_nonempty (fun i : Fin m ↦ ‖term i‖) := by
    classical
    let M : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty (fun i : Fin m ↦ ‖term i‖)
    have hM_nonneg : 0 ≤ M :=
      (norm_nonneg (term ⟨0, hm⟩)).trans
        (Finset.le_sup' (fun i : Fin m ↦ ‖term i‖) (Finset.mem_univ ⟨0, hm⟩))
    have hsum_le : ∀ s : Finset (Fin m), (∀ i ∈ s, ‖term i‖ ≤ M) → ‖∑ i ∈ s, term i‖ ≤ M := by
      intro s hs
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, norm_zero]
        exact hM_nonneg
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (hs a (Finset.mem_insert_self a s))
            (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)))
    exact hsum_le Finset.univ fun i _ ↦
      Finset.le_sup' (fun j : Fin m ↦ ‖term j‖) (Finset.mem_univ i)
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin m ↦ ‖term i‖)
  by_cases hc_zero : c i₀ = 0
  · have hsup0 : Finset.sup' Finset.univ Finset.univ_nonempty (fun i : Fin m ↦ ‖term i‖) = 0 := by
      rw [hi₀_max, hterm_norm, hc_zero, norm_zero, zero_mul]
    have heq0 : ‖∑ i : Fin m, term i‖ = 0 := le_antisymm (hsup0 ▸ hle) (norm_nonneg _)
    simp only [hterm_norm] at hsup0
    exact heq0.trans hsup0.symm
  · have hterm_pos : 0 < ‖term i₀‖ := by
      rw [hterm_norm]
      exact mul_pos (norm_pos_iff.mpr hc_zero) (pow_pos (norm_pos_iff.mpr hπ0) _)
    have hstrict : ∀ j : Fin m, j ≠ i₀ → ‖term j‖ < ‖term i₀‖ := by
      intro j hj
      have hle_j : ‖term j‖ ≤ ‖term i₀‖ := by
        rw [← hi₀_max]
        exact Finset.le_sup' (fun l : Fin m ↦ ‖term l‖) (Finset.mem_univ j)
      refine lt_of_le_of_ne hle_j fun heq ↦ ?_
      have hcj0 : c j ≠ 0 := by
        intro h0
        rw [hterm_norm j, h0, norm_zero, zero_mul] at heq
        exact hterm_pos.ne heq
      rw [hterm_norm, hterm_norm] at heq
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hji | hij
      · have hk1 : 1 ≤ (i₀ : ℕ) - (j : ℕ) := Nat.sub_pos_of_lt hji
        have hkm : (i₀ : ℕ) - (j : ℕ) < m := Nat.lt_of_le_of_lt (Nat.sub_le _ _) i₀.2
        have hpow_eq : ‖π‖ ^ ((i₀ : ℕ) - (j : ℕ)) = ‖c j / c i₀‖ := by
          rw [norm_div, eq_div_iff (norm_pos_iff.mpr hc_zero).ne']
          calc
            ‖π‖ ^ ((i₀ : ℕ) - (j : ℕ)) * ‖c i₀‖ =
                (‖c i₀‖ * ‖π‖ ^ (i₀ : ℕ)) / ‖π‖ ^ (j : ℕ) := by
              have hadd : (i₀ : ℕ) - (j : ℕ) + (j : ℕ) = (i₀ : ℕ) := Nat.sub_add_cancel hji.le
              conv_rhs => rw [← hadd, pow_add]
              rw [mul_comm,
                mul_div_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_pos_iff.mpr hπ0).ne')]
            _ = (‖c j‖ * ‖π‖ ^ (j : ℕ)) / ‖π‖ ^ (j : ℕ) := by rw [heq]
            _ = ‖c j‖ := mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_pos_iff.mpr hπ0).ne')
        exact hcoset _ hk1 hkm (c j / c i₀) hpow_eq
      · have hk1 : 1 ≤ (j : ℕ) - (i₀ : ℕ) := Nat.sub_pos_of_lt hij
        have hkm : (j : ℕ) - (i₀ : ℕ) < m := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2
        have hpow_eq : ‖π‖ ^ ((j : ℕ) - (i₀ : ℕ)) = ‖c i₀ / c j‖ := by
          rw [norm_div, eq_div_iff (norm_pos_iff.mpr hcj0).ne']
          calc
            ‖π‖ ^ ((j : ℕ) - (i₀ : ℕ)) * ‖c j‖ =
                (‖c j‖ * ‖π‖ ^ (j : ℕ)) / ‖π‖ ^ (i₀ : ℕ) := by
              have hadd : (j : ℕ) - (i₀ : ℕ) + (i₀ : ℕ) = (j : ℕ) := Nat.sub_add_cancel hij.le
              conv_rhs => rw [← hadd, pow_add]
              rw [mul_comm,
                mul_div_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_pos_iff.mpr hπ0).ne')]
            _ = (‖c i₀‖ * ‖π‖ ^ (i₀ : ℕ)) / ‖π‖ ^ (i₀ : ℕ) := by rw [heq]
            _ = ‖c i₀‖ := mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_pos_iff.mpr hπ0).ne')
        exact hcoset _ hk1 hkm (c i₀ / c j) hpow_eq
    classical
    have hsub_lt : ∀ s : Finset (Fin m), i₀ ∉ s → ‖∑ j ∈ s, term j‖ < ‖term i₀‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.sum_empty, norm_zero]
        exact hterm_pos
      | @insert j s hj ih =>
        intro hnot
        rw [Finset.sum_insert hj]
        have hj_ne : j ≠ i₀ := fun heq ↦ hnot (heq ▸ Finset.mem_insert_self j s)
        have hs_not : i₀ ∉ s := fun hm_s ↦ hnot (Finset.mem_insert_of_mem hm_s)
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
          (max_lt (hstrict j hj_ne) (ih hs_not))
    have herase_lt : ‖∑ j ∈ Finset.univ.erase i₀, term j‖ < ‖term i₀‖ :=
      hsub_lt (Finset.univ.erase i₀) (Finset.notMem_erase i₀ Finset.univ)
    have hsplit_sum : (∑ i : Fin m, term i) + -term i₀ = ∑ j ∈ Finset.univ.erase i₀, term j := by
      rw [← Finset.add_sum_erase Finset.univ term (Finset.mem_univ i₀)]
      abel
    have hlt_max : ‖(∑ i : Fin m, term i) + -term i₀‖ <
        max ‖∑ i : Fin m, term i‖ ‖-term i₀‖ := by
      refine lt_max_of_lt_right ?_
      rw [hsplit_sum, norm_neg]
      exact herase_lt
    have heq_sum : ‖∑ i : Fin m, term i‖ = ‖term i₀‖ := by
      simpa only [norm_neg] using IsUltrametricDist.norm_eq_of_add_norm_lt_max hlt_max
    rw [heq_sum, ← hi₀_max]
    simp only [hterm_norm]

private theorem exists_nat_mul_eq_add_mul_of_coprime {p m : ℕ} (hm : 1 < m)
    (hcop : Nat.Coprime p m) (i : ℕ) :
    ∃ k q : ℕ, p * k = i + m * q := by
  have hm_pos : (0 : ℤ) < (m : ℤ) := mod_cast Nat.zero_lt_of_lt hm
  have hbez : (p : ℤ) * p.gcdA m + (m : ℤ) * p.gcdB m = 1 := by
    have hg := Nat.gcd_eq_gcd_ab p m
    rw [hcop.gcd_eq_one, Nat.cast_one] at hg
    linarith
  let rInt : ℤ := (p.gcdA m) % (m : ℤ)
  have hr_nonneg : 0 ≤ rInt := Int.emod_nonneg _ hm_pos.ne'
  let r : ℕ := rInt.toNat
  have hr_cast : (r : ℤ) = rInt := Int.toNat_of_nonneg hr_nonneg
  have hdvd_one : (m : ℤ) ∣ (p : ℤ) * (r : ℤ) - 1 := by
    rw [hr_cast]
    refine ⟨-(p : ℤ) * ((p.gcdA m) / (m : ℤ)) - p.gcdB m, ?_⟩
    have hdiv := Int.emod_add_mul_ediv (p.gcdA m) (m : ℤ)
    dsimp only [rInt]
    linear_combination (p : ℤ) * hdiv + hbez
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, Nat.cast_zero, mul_zero, zero_sub] at hdvd_one
    have hdvd_nat : m ∣ 1 := Int.natCast_dvd_natCast.mp (dvd_neg.mp hdvd_one)
    have hle1 : m ≤ 1 := Nat.le_of_dvd one_pos hdvd_nat
    omega
  let k : ℕ := r * i
  have hi_le : i ≤ p * k := by
    have hp1 : 1 ≤ p := by
      by_contra hp0
      have hpz : p = 0 := by omega
      rw [hpz, Nat.coprime_zero_left] at hcop
      omega
    calc
      i = 1 * i := (one_mul i).symm
      _ ≤ (p * r) * i := Nat.mul_le_mul_right i (Nat.mul_le_mul hp1 hr_pos)
      _ = p * k := mul_assoc p r i
  obtain ⟨t, ht⟩ := hdvd_one
  have hdvd_diff : (m : ℤ) ∣ (p : ℤ) * (k : ℤ) - (i : ℤ) := by
    refine ⟨t * (i : ℤ), ?_⟩
    dsimp only [k]
    push_cast
    linear_combination (i : ℤ) * ht
  have hdvd_sub : m ∣ p * k - i := by
    rw [← Int.natCast_dvd_natCast, Int.ofNat_sub hi_le]
    exact hdvd_diff
  obtain ⟨q, hq⟩ := hdvd_sub
  refine ⟨k, q, ?_⟩
  omega

/-- **Coprime-radical perfectoid step (perfection and defect `1`)**: if `E' / E` has a power basis
`pb` (`π := pb.gen ≠ 0`, `m := pb.dim`, `Nat.Coprime m p`) satisfying `π ^ m = algebraMap E E' b`
(`b ≠ 0`) and `∀ k, 1 ≤ k → k < m → ∀ c : E, ‖π‖ ^ k ≠ ‖c‖`, then `E' / E` has Henselian defect
`1` and `E'` is a perfectoid field at `p`. -/
theorem henselianDefect_and_isPerfectoidField_of_radical_step (p : ℕ) [hp : Fact p.Prime]
    {E : Type u} {E' : Type v} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [IsPerfectoidField p E] [NontriviallyNormedField E'] [IsUltrametricDist E'] [CompleteSpace E']
    [NormedAlgebra E E'] [FiniteDimensional E E'] (pb : PowerBasis E E') (hπ0 : pb.gen ≠ 0)
    {b : E} (hb0 : b ≠ 0) (hcop : Nat.Coprime pb.dim p)
    (hpow : pb.gen ^ pb.dim = algebraMap E E' b)
    (hcoset : ∀ k, 1 ≤ k → k < pb.dim → ∀ c : E, ‖pb.gen‖ ^ k ≠ ‖c‖) :
    ValuationSubring.henselianDefect (valuationSubring_comap_algebraMap E E') = 1 ∧
      IsPerfectoidField p E' := by
  let A := valuationSubring E
  let B := valuationSubring E'
  let hAB := valuationSubring_comap_algebraMap E E'
  have _instHensA : HenselianLocalRing A := henselianLocalRing_valuationSubring E
  have _instFinQ : Finite (B.ValueGroupˣ ⧸ (ValuationSubring.mapValueGroupUnits hAB).range) :=
    ValuationSubring.finite_valueGroup_quotient hAB
  let cosetMap : Fin pb.dim → B.ValueGroupˣ ⧸ (ValuationSubring.mapValueGroupUnits hAB).range :=
    fun i ↦ QuotientGroup.mk (Units.mk0 (B.valuation (pb.gen ^ (i : ℕ)))
      (B.valuation.ne_zero_iff.mpr (pow_ne_zero _ hπ0)))
  have hcoset_inj : Function.Injective cosetMap := by
    intro i j hij
    by_contra hne
    have hrel : (Units.mk0 (B.valuation (pb.gen ^ (i : ℕ)))
        (B.valuation.ne_zero_iff.mpr (pow_ne_zero _ hπ0)))⁻¹ *
        Units.mk0 (B.valuation (pb.gen ^ (j : ℕ)))
          (B.valuation.ne_zero_iff.mpr (pow_ne_zero _ hπ0)) ∈
        (ValuationSubring.mapValueGroupUnits hAB).range :=
      QuotientGroup.eq.mp hij
    rw [ValuationSubring.mem_range_mapValueGroupUnits_iff hAB] at hrel
    obtain ⟨c, hc0, hc_val⟩ := hrel
    have hc_norm : ‖algebraMap E E' c‖ = ‖(pb.gen ^ (i : ℕ))⁻¹ * pb.gen ^ (j : ℕ)‖ := by
      rw [← valuation_eq_valuation_iff, hc_val]
      change ((Units.mk0 (B.valuation (pb.gen ^ (i : ℕ))) _)⁻¹ *
        Units.mk0 (B.valuation (pb.gen ^ (j : ℕ))) _ : B.ValueGroupˣ).val = _
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0, map_mul, map_inv₀]
    rw [norm_algebraMap', norm_mul, norm_inv, norm_pow, norm_pow] at hc_norm
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hij_lt | hji_lt
    · have hk1 : 1 ≤ (j : ℕ) - (i : ℕ) := Nat.sub_pos_of_lt hij_lt
      have hkm : (j : ℕ) - (i : ℕ) < pb.dim := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2
      have hpow_eq : ‖pb.gen‖ ^ ((j : ℕ) - (i : ℕ)) = ‖c‖ := by
        have hadd : (i : ℕ) + ((j : ℕ) - (i : ℕ)) = (j : ℕ) := Nat.add_sub_of_le hij_lt.le
        rw [← hadd, pow_add, inv_mul_cancel_left₀ (pow_ne_zero _ (norm_pos_iff.mpr hπ0).ne')]
          at hc_norm
        exact hc_norm.symm
      exact hcoset _ hk1 hkm c hpow_eq
    · have hk1 : 1 ≤ (i : ℕ) - (j : ℕ) := Nat.sub_pos_of_lt hji_lt
      have hkm : (i : ℕ) - (j : ℕ) < pb.dim := Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2
      have hpow_eq : ‖pb.gen‖ ^ ((i : ℕ) - (j : ℕ)) = ‖c⁻¹‖ := by
        have hadd : (j : ℕ) + ((i : ℕ) - (j : ℕ)) = (i : ℕ) := Nat.add_sub_of_le hji_lt.le
        rw [← hadd, pow_add, mul_inv_rev,
          inv_mul_cancel_right₀ (pow_ne_zero _ (norm_pos_iff.mpr hπ0).ne')] at hc_norm
        rw [norm_inv, hc_norm, inv_inv]
      exact hcoset _ hk1 hkm c⁻¹ hpow_eq
  have he_ge : pb.dim ≤ ValuationSubring.extRamificationIndex hAB := by
    rw [ValuationSubring.extRamificationIndex_def, Subgroup.index_eq_card]
    have hle := Nat.card_le_card_of_injective cosetMap hcoset_inj
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  have hef_le := ValuationSubring.extRamificationIndex_mul_inertiaDegree_le_finrank hAB
  rw [pb.finrank] at hef_le
  have he_pos := ValuationSubring.extRamificationIndex_pos hAB
  have hf_pos := ValuationSubring.inertiaDegree_pos hAB
  have he_eq : ValuationSubring.extRamificationIndex hAB = pb.dim := by
    nlinarith
  have hf_eq : ValuationSubring.inertiaDegree hAB = 1 := by
    nlinarith
  have hdef_eq : ValuationSubring.henselianDefect hAB = 1 := by
    have host := ValuationSubring.finrank_eq_henselianDefect_mul hAB
    rw [pb.finrank, he_eq, hf_eq, mul_one] at host
    exact Nat.eq_of_mul_eq_mul_right pb.dim_pos (by rw [one_mul, ← host])
  refine ⟨hdef_eq, isPerfectoidField_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro ε hε
    obtain ⟨x₀, hx₀1, hx₀ε⟩ := IsPerfectoidField.exists_one_lt_norm_lt p (K := E) hε
    refine ⟨algebraMap E E' x₀, ?_, ?_⟩
    · rwa [norm_algebraMap']
    · rwa [norm_algebraMap']
  · rw [← map_natCast (algebraMap E E') p, norm_algebraMap']
    exact IsPerfectoidField.norm_natCast_lt_one p E
  · intro zMod
    obtain ⟨xPB, rfl⟩ := Ideal.Quotient.mk_surjective zMod
    have hx_le : ‖(xPB : E')‖ ≤ 1 :=
      isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp xPB.2)
    let c : Fin pb.dim → E := pb.basis.equivFun (xPB : E')
    have hx_sum : (xPB : E') = ∑ i : Fin pb.dim, c i • pb.gen ^ (i : ℕ) := by
      simpa only [pb.coe_basis] using (pb.basis.sum_equivFun (xPB : E')).symm
    have hsup_eq := norm_sum_eq_sup_of_distinct_cosets pb.dim_pos hπ0 hcoset c
    rw [← hx_sum] at hsup_eq
    have hterm_le : ∀ i : Fin pb.dim, ‖c i‖ * ‖pb.gen‖ ^ (i : ℕ) ≤ 1 := fun i ↦
      (Finset.le_sup' (fun j : Fin pb.dim ↦ ‖c j‖ * ‖pb.gen‖ ^ (j : ℕ))
        (Finset.mem_univ i)).trans (hsup_eq ▸ hx_le)
    have hp_norm_eq : ‖(p : E)‖ = ‖(p : E')‖ := by
      rw [← map_natCast (algebraMap E E') p, norm_algebraMap']
    obtain ⟨y, hy_le, hy_diff⟩ := exists_sum_pow_approx p Finset.univ
      (fun i : Fin pb.dim ↦ c i • pb.gen ^ (i : ℕ)) fun i _ ↦ by
        rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hi_pos
        · have hci_le : ‖c i‖ ≤ 1 := by
            simpa [hi0] using hterm_le i
          obtain ⟨d₀, hd₀_le, hd₀_diff⟩ := exists_norm_sub_pow_le_natCast p E hci_le
          refine ⟨algebraMap E E' d₀, ?_, ?_⟩
          · rwa [norm_algebraMap']
          · rw [hi0, pow_zero, Algebra.smul_def, mul_one, ← map_pow, ← map_sub, norm_algebraMap',
              ← hp_norm_eq]
            exact hd₀_diff
        · rcases eq_or_ne (c i) 0 with hci0 | hci_ne
          · refine ⟨0, ?_, ?_⟩
            · rw [norm_zero]
              exact zero_le_one
            · rw [hci0, zero_smul, zero_pow hp.out.ne_zero, sub_self, norm_zero]
              exact norm_nonneg _
          · have hm_gt1 : 1 < pb.dim := lt_of_le_of_lt hi_pos i.2
            have hstrict_lt : ‖c i‖ * ‖pb.gen‖ ^ (i : ℕ) < 1 := by
              refine lt_of_le_of_ne (hterm_le i) fun heq1 ↦ ?_
              have hpow_eq : ‖pb.gen‖ ^ (i : ℕ) = ‖(c i)⁻¹‖ := by
                rw [norm_inv]
                apply mul_left_cancel₀ (norm_pos_iff.mpr hci_ne).ne'
                rw [heq1, mul_inv_cancel₀ (norm_pos_iff.mpr hci_ne).ne']
              exact hcoset (i : ℕ) hi_pos i.2 (c i)⁻¹ hpow_eq
            obtain ⟨k, q, hpk_eq⟩ := exists_nat_mul_eq_add_mul_of_coprime hm_gt1 hcop.symm (i : ℕ)
            let d : E := c i * (b ^ q)⁻¹
            have hd_ne : d ≠ 0 := mul_ne_zero hci_ne (inv_ne_zero (pow_ne_zero q hb0))
            let w : E' := pb.gen ^ k
            have hw_ne : w ≠ 0 := pow_ne_zero k hπ0
            have hterm_rew : c i • pb.gen ^ (i : ℕ) = d • w ^ p := by
              dsimp only [d, w]
              rw [← pow_mul, mul_comm k p, hpk_eq, pow_add, pow_mul, hpow, ← map_pow,
                Algebra.smul_def, Algebra.smul_def, map_mul, map_inv₀]
              have hbq_ne : algebraMap E E' (b ^ q) ≠ 0 :=
                (map_ne_zero (algebraMap E E')).mpr (pow_ne_zero q hb0)
              calc
                algebraMap E E' (c i) * pb.gen ^ (i : ℕ) =
                    algebraMap E E' (c i) *
                      ((algebraMap E E' (b ^ q))⁻¹ *
                        (algebraMap E E' (b ^ q) * pb.gen ^ (i : ℕ))) := by
                  rw [inv_mul_cancel_left₀ hbq_ne]
                _ = algebraMap E E' (c i) * (algebraMap E E' (b ^ q))⁻¹ *
                      (pb.gen ^ (i : ℕ) * algebraMap E E' (b ^ q)) := by
                  ring
            have hdw_lt : ‖d‖ * ‖w‖ ^ p < 1 := by
              have hnorm_eq : ‖d‖ * ‖w‖ ^ p = ‖c i‖ * ‖pb.gen‖ ^ (i : ℕ) := by
                rw [← norm_pow, ← norm_smul, ← hterm_rew, norm_smul, norm_pow]
              rwa [hnorm_eq]
            have hwp_pos : 0 < ‖w‖ ^ p := pow_pos (norm_pos_iff.mpr hw_ne) p
            have hwp_lt_inv : ‖w‖ ^ p < ‖d‖⁻¹ := by
              have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
              refine lt_of_mul_lt_mul_left ?_ hd_pos.le
              rw [mul_inv_cancel₀ hd_pos.ne']
              exact hdw_lt
            obtain ⟨t, ht_gt, ht_lt⟩ := exists_norm_between_perfectoid p E hwp_pos hwp_lt_inv
            obtain ⟨s, hs_pow⟩ := IsPerfectoidField.exists_norm_pow_eq (p := p) t
            have hs_pos : 0 < ‖s‖ := by
              by_contra! hle0
              have hs0 : s = 0 := norm_le_zero_iff.mp hle0
              rw [hs0, norm_zero, zero_pow hp.out.ne_zero] at hs_pow
              linarith
            have hs_ne : s ≠ 0 := norm_pos_iff.mp hs_pos
            have hw_lt_s : ‖w‖ < ‖s‖ :=
              lt_of_pow_lt_pow_left₀ p hs_pos.le (hs_pow.symm ▸ ht_gt)
            have hsw_le : ‖s⁻¹ • w‖ ≤ 1 := by
              rw [norm_smul, norm_inv]
              exact inv_mul_le_one_of_le₀ hw_lt_s.le hs_pos.le
            have hdsp_le : ‖d * s ^ p‖ ≤ 1 := by
              rw [norm_mul, norm_pow, hs_pow]
              have hlt1 : ‖d‖ * ‖t‖ < 1 := by
                calc
                  ‖d‖ * ‖t‖ < ‖d‖ * ‖d‖⁻¹ :=
                    mul_lt_mul_of_pos_left ht_lt (norm_pos_iff.mpr hd_ne)
                  _ = 1 := mul_inv_cancel₀ (norm_pos_iff.mpr hd_ne).ne'
              exact hlt1.le
            obtain ⟨y₀, hy₀_le, hy₀_diff⟩ := exists_norm_sub_pow_le_natCast p E hdsp_le
            refine ⟨y₀ • (s⁻¹ • w), ?_, ?_⟩
            · rw [norm_smul]
              calc
                ‖y₀‖ * ‖s⁻¹ • w‖ ≤ 1 * 1 :=
                  mul_le_mul hy₀_le hsw_le (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            · rw [hterm_rew]
              have hdiff_eq :
                  d • w ^ p - (y₀ • (s⁻¹ • w)) ^ p =
                  algebraMap E E' (d * s ^ p - y₀ ^ p) * (s⁻¹ • w) ^ p := by
                rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, mul_pow, mul_pow,
                  (algebraMap E E').map_sub, (algebraMap E E').map_mul d (s ^ p),
                  (algebraMap E E').map_pow y₀ p, (algebraMap E E').map_pow s p,
                  map_inv₀ (algebraMap E E') s, inv_pow]
                have hsE_ne : algebraMap E E' s ≠ 0 := (map_ne_zero (algebraMap E E')).mpr hs_ne
                have hsp_ne : (algebraMap E E' s) ^ p ≠ 0 := pow_ne_zero p hsE_ne
                calc
                  algebraMap E E' d * w ^ p -
                      (algebraMap E E' y₀) ^ p * (((algebraMap E E' s) ^ p)⁻¹ * w ^ p) =
                    (algebraMap E E' d *
                        ((algebraMap E E' s) ^ p * ((algebraMap E E' s) ^ p)⁻¹) -
                      (algebraMap E E' y₀) ^ p * ((algebraMap E E' s) ^ p)⁻¹) * w ^ p := by
                    rw [mul_inv_cancel₀ hsp_ne, mul_one]
                    ring
                  _ = (algebraMap E E' d * (algebraMap E E' s) ^ p -
                        (algebraMap E E' y₀) ^ p) *
                        (((algebraMap E E' s) ^ p)⁻¹ * w ^ p) := by
                    ring
              rw [hdiff_eq, norm_mul, norm_algebraMap', norm_pow]
              calc
                ‖d * s ^ p - y₀ ^ p‖ * ‖s⁻¹ • w‖ ^ p ≤ ‖(p : E')‖ * 1 :=
                  mul_le_mul (hp_norm_eq ▸ hy₀_diff)
                    (pow_le_one₀ (norm_nonneg _) hsw_le) (pow_nonneg (norm_nonneg _) _)
                    (norm_nonneg _)
                _ = ‖(p : E')‖ := mul_one _
    refine ⟨Ideal.Quotient.mk _
      ⟨y, mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr hy_le)⟩, ?_⟩
    dsimp only
    rw [← map_pow, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton,
      powerBoundedSubring.dvd_iff_norm_le]
    simpa [hx_sum] using hy_diff

/-- **Coprime-radical perfectoid step (tilt degree preservation)**: for a characteristic-zero
perfectoid field `E` and a coprime-radical extension `E' / E` satisfying `[IsPerfectoidField p E']`,
`Tilt p E'` is finite-dimensional over `Tilt p E` with `[Tilt p E' : Tilt p E] = [E' : E]`. -/
theorem Tilt.finiteDimensional_and_finrank_of_radical_step (p : ℕ) [hp : Fact p.Prime]
    {E : Type u} {E' : Type v} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [CharZero E] [IsPerfectoidField p E] [NontriviallyNormedField E'] [IsUltrametricDist E']
    [CompleteSpace E'] [IsPerfectoidField p E'] [NormedAlgebra E E'] [FiniteDimensional E E']
    (pb : PowerBasis E E') (hπ0 : pb.gen ≠ 0) {b : E} (hb0 : b ≠ 0)
    (hcop : Nat.Coprime pb.dim p) (hpow : pb.gen ^ pb.dim = algebraMap E E' b)
    (hcoset : ∀ k, 1 ≤ k → k < pb.dim → ∀ c : E, ‖pb.gen‖ ^ k ≠ ‖c‖) :
    let _instAlgTilt : Algebra (Tilt p E) (Tilt p E') := (Tilt.mapAlgebra p E E').toAlgebra
    FiniteDimensional (Tilt p E) (Tilt p E') ∧
      Module.finrank (Tilt p E) (Tilt p E') = Module.finrank E E' := by
  let _instAlgTilt : Algebra (Tilt p E) (Tilt p E') := (Tilt.mapAlgebra p E E').toAlgebra
  let _instNATilt : NormedAlgebra (Tilt p E) (Tilt p E') :=
    { _instAlgTilt with
      norm_smul_le := fun r x ↦ by
        change ‖Tilt.mapAlgebra p E E' r * x‖ ≤ ‖r‖ * ‖x‖
        rw [norm_mul, Tilt.norm_mapAlgebra] }
  have hdef := (henselianDefect_and_isPerfectoidField_of_radical_step p pb hπ0 hb0 hcop hpow
    hcoset).1
  obtain ⟨ϖ₁, hϖ₁_pos, hϖ₁_lt1, hp_le_ϖ₁⟩ := IsPerfectoidField.exists_norm_natCast_le_norm_pow p E
  have hp_lt_ϖ₁ : ‖(p : E)‖ < ‖ϖ₁‖ :=
    hp_le_ϖ₁.trans_lt (pow_lt_self_of_lt_one₀ hϖ₁_pos hϖ₁_lt1 hp.out.one_lt)
  have hroots : ∀ n : ℕ, ∃ y : E, ‖y‖ ^ (p ^ n) = ‖ϖ₁‖⁻¹ := by
    intro n
    induction n with
    | zero =>
      refine ⟨ϖ₁⁻¹, ?_⟩
      rw [pow_zero, pow_one, norm_inv]
    | succ n ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨z, hz⟩ := IsPerfectoidField.exists_norm_pow_eq (p := p) y
      exact ⟨z, by rw [pow_succ', pow_mul, hz, hy]⟩
  obtain ⟨η, hη_pow⟩ := hroots pb.dim
  have hinv_gt1 : 1 < ‖ϖ₁‖⁻¹ := one_lt_inv_iff₀.mpr ⟨hϖ₁_pos, hϖ₁_lt1⟩
  have hη_pos : 0 < ‖η‖ := by
    by_contra! hle0
    have hη0 : η = 0 := norm_le_zero_iff.mp hle0
    rw [hη0, norm_zero, zero_pow (pow_ne_zero pb.dim hp.out.ne_zero)] at hη_pow
    linarith
  have hη_gt1 : 1 < ‖η‖ := by
    by_contra! hle1
    have hpow_le1 : ‖η‖ ^ (p ^ pb.dim) ≤ 1 := pow_le_one₀ hη_pos.le hle1
    linarith
  have hη_m_lt : ‖η‖ ^ pb.dim < ‖ϖ₁‖⁻¹ := by
    rw [← hη_pow]
    exact pow_lt_pow_right₀ hη_gt1 (Nat.lt_pow_self hp.out.one_lt)
  have hlog_η_pos : 0 < Real.log ‖η‖ := Real.log_pos hη_gt1
  set kScale : ℤ := ⌈Real.log ‖pb.gen‖ / Real.log ‖η‖⌉
  have hk_ge : Real.log ‖pb.gen‖ / Real.log ‖η‖ ≤ (kScale : ℝ) := Int.le_ceil _
  have hk_lt : (kScale : ℝ) < Real.log ‖pb.gen‖ / Real.log ‖η‖ + 1 := Int.ceil_lt_add_one _
  let sScale : E := η ^ (-kScale)
  have hsScale_pos : 0 < ‖sScale‖ := by
    dsimp only [sScale]
    rw [norm_zpow]
    exact zpow_pos hη_pos (-kScale)
  have hsScale_ne : sScale ≠ 0 := norm_pos_iff.mp hsScale_pos
  let π' : E' := sScale • pb.gen
  have hπ'_ne : π' ≠ 0 := smul_ne_zero hsScale_ne hπ0
  have hπ'_pos : 0 < ‖π'‖ := norm_pos_iff.mpr hπ'_ne
  have hπ'_log : Real.log ‖π'‖ = Real.log ‖pb.gen‖ - (kScale : ℝ) * Real.log ‖η‖ := by
    dsimp only [π', sScale]
    rw [norm_smul, norm_zpow, Real.log_mul (zpow_pos hη_pos _).ne' (norm_pos_iff.mpr hπ0).ne',
      Real.log_zpow]
    push_cast
    ring
  have hπ'_le1 : ‖π'‖ ≤ 1 := by
    have hlog_le0 : Real.log ‖π'‖ ≤ 0 := by
      have hm := (div_le_iff₀ hlog_η_pos).mp hk_ge
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_le0
    rwa [Real.exp_log hπ'_pos, Real.exp_zero] at hexp
  have hη_inv_lt_π' : ‖η‖⁻¹ < ‖π'‖ := by
    have hlog_gt : -Real.log ‖η‖ < Real.log ‖π'‖ := by
      have hm := mul_lt_mul_of_pos_right hk_lt hlog_η_pos
      rw [add_mul, div_mul_cancel₀ _ hlog_η_pos.ne', one_mul] at hm
      linarith
    have hexp := Real.exp_lt_exp.mpr hlog_gt
    rwa [← Real.log_inv, Real.exp_log (inv_pos.mpr hη_pos), Real.exp_log hπ'_pos] at hexp
  have hϖ₁_lt_π'_pow : ‖ϖ₁‖ < ‖π'‖ ^ pb.dim := by
    have h1 : ‖ϖ₁‖ < (‖η‖⁻¹) ^ pb.dim := by
      rw [inv_pow]
      exact (lt_inv_comm₀ (pow_pos hη_pos pb.dim) hϖ₁_pos).mp hη_m_lt
    exact h1.trans (pow_lt_pow_left₀ hη_inv_lt_π' (inv_nonneg.mpr hη_pos.le) pb.dim_ne_zero)
  have hcoset' : ∀ k, 1 ≤ k → k < pb.dim → ∀ c : E, ‖π'‖ ^ k ≠ ‖c‖ := by
    intro k hk1 hkm c hc_eq
    dsimp only [π'] at hc_eq
    rw [norm_smul, mul_pow] at hc_eq
    have hpow_eq : ‖pb.gen‖ ^ k = ‖c / sScale ^ k‖ := by
      rw [norm_div, norm_pow, eq_div_iff (pow_ne_zero k hsScale_pos.ne'), mul_comm]
      exact hc_eq
    exact hcoset k hk1 hkm (c / sScale ^ k) hpow_eq
  obtain ⟨πTilt, hπTilt_le, hπTilt_diff⟩ := exists_tilt_sharp_approx p E' hπ'_le1
  obtain ⟨ϖ₁Tilt, hϖ₁Tilt_norm⟩ := Tilt.exists_norm_eq p E ϖ₁
  obtain ⟨ϖ₀Tilt, hϖ₀Tilt_norm⟩ := Tilt.exists_norm_eq p E (p : E)
  have hpE_ne : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hϖ₀_pos : 0 < ‖ϖ₀Tilt‖ := hϖ₀Tilt_norm.symm ▸ norm_pos_iff.mpr hpE_ne
  have hϖ₁Tilt_pos : 0 < ‖ϖ₁Tilt‖ := hϖ₁Tilt_norm.symm ▸ hϖ₁_pos
  have hϖ₀_ne : ϖ₀Tilt ≠ 0 := norm_pos_iff.mp hϖ₀_pos
  have hϖ₁Tilt_ne : ϖ₁Tilt ≠ 0 := norm_pos_iff.mp hϖ₁Tilt_pos
  let ρ : Tilt p E := ϖ₀Tilt / ϖ₁Tilt
  have hρ_pos : 0 < ‖ρ‖ := by
    dsimp only [ρ]
    rw [norm_div]
    exact div_pos hϖ₀_pos hϖ₁Tilt_pos
  have hρ_lt1 : ‖ρ‖ < 1 := by
    dsimp only [ρ]
    rw [norm_div, hϖ₀Tilt_norm, hϖ₁Tilt_norm]
    exact (div_lt_one hϖ₁_pos).mpr hp_lt_ϖ₁
  have hp_norm_eq : ‖(p : E')‖ = ‖(p : E)‖ := by
    rw [← map_natCast (algebraMap E E') p, norm_algebraMap']
  obtain ⟨_instFinTilt, hfin_le⟩ :=
    finiteDimensional_and_finrank_le_of_contraction (F := Tilt p E) (F' := Tilt p E')
      (fun i : Fin pb.dim ↦ πTilt ^ (i : ℕ)) hρ_pos hρ_lt1 (inv_pos.mpr hϖ₁Tilt_pos)
      fun x hx ↦ by
        let w₁ : E := Tilt.sharp ϖ₁Tilt
        have hw₁_norm : ‖w₁‖ = ‖ϖ₁‖ := by
          dsimp only [w₁]
          rw [← Tilt.norm_eq_norm_sharp, hϖ₁Tilt_norm]
        let z : E' := w₁ • Tilt.sharp x
        have hz_norm : ‖z‖ ≤ ‖ϖ₁‖ := by
          dsimp only [z]
          rw [norm_smul, hw₁_norm, ← Tilt.norm_eq_norm_sharp]
          calc
            ‖ϖ₁‖ * ‖x‖ ≤ ‖ϖ₁‖ * 1 := mul_le_mul_of_nonneg_left hx hϖ₁_pos.le
            _ = ‖ϖ₁‖ := mul_one _
        let c₀ : Fin pb.dim → E := pb.basis.equivFun z
        let a : Fin pb.dim → E := fun i ↦ c₀ i * (sScale ^ (i : ℕ))⁻¹
        have hz_sum : z = ∑ i : Fin pb.dim, a i • (π') ^ (i : ℕ) := by
          have hrepr : z = ∑ i : Fin pb.dim, c₀ i • pb.gen ^ (i : ℕ) := by
            simpa only [pb.coe_basis] using (pb.basis.sum_equivFun z).symm
          rw [hrepr]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [a, π']
          rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, mul_pow, map_mul, map_inv₀,
            map_pow]
          have hs_pow_ne : (algebraMap E E' sScale) ^ (i : ℕ) ≠ 0 :=
            pow_ne_zero _ ((map_ne_zero (algebraMap E E')).mpr hsScale_ne)
          calc
            algebraMap E E' (c₀ i) * pb.gen ^ (i : ℕ) =
                algebraMap E E' (c₀ i) *
                  (((algebraMap E E' sScale) ^ (i : ℕ))⁻¹ *
                    ((algebraMap E E' sScale) ^ (i : ℕ) * pb.gen ^ (i : ℕ))) := by
              rw [inv_mul_cancel_left₀ hs_pow_ne]
            _ = algebraMap E E' (c₀ i) * ((algebraMap E E' sScale) ^ (i : ℕ))⁻¹ *
                  ((algebraMap E E' sScale) ^ (i : ℕ) * pb.gen ^ (i : ℕ)) := by
              ring
        have hsup_a := norm_sum_eq_sup_of_distinct_cosets pb.dim_pos hπ'_ne hcoset' a
        rw [← hz_sum] at hsup_a
        have ha_le : ∀ i : Fin pb.dim, ‖a i‖ ≤ 1 := by
          intro i
          have hterm_le : ‖a i‖ * ‖π'‖ ^ (i : ℕ) ≤ ‖ϖ₁‖ :=
            (Finset.le_sup' (fun j : Fin pb.dim ↦ ‖a j‖ * ‖π'‖ ^ (j : ℕ))
              (Finset.mem_univ i)).trans (hsup_a ▸ hz_norm)
          have hpow_ge : ‖π'‖ ^ pb.dim ≤ ‖π'‖ ^ (i : ℕ) :=
            pow_le_pow_of_le_one hπ'_pos.le hπ'_le1 i.2.le
          have hlt_pow : ‖a i‖ * ‖π'‖ ^ (i : ℕ) < ‖π'‖ ^ (i : ℕ) :=
            hterm_le.trans_lt (hϖ₁_lt_π'_pow.trans_le hpow_ge)
          exact le_of_lt ((mul_lt_iff_lt_one_left (pow_pos hπ'_pos (i : ℕ))).mp hlt_pow)
        let u : Fin pb.dim → Tilt p E :=
          fun i ↦ (exists_tilt_sharp_approx p E (ha_le i)).choose
        have hu_le : ∀ i, ‖u i‖ ≤ 1 :=
          fun i ↦ (exists_tilt_sharp_approx p E (ha_le i)).choose_spec.1
        have hu_diff : ∀ i, ‖Tilt.sharp (u i) - a i‖ ≤ ‖(p : E)‖ :=
          fun i ↦ (exists_tilt_sharp_approx p E (ha_le i)).choose_spec.2
        let yScaled : Tilt p E' := ∑ i : Fin pb.dim, u i • πTilt ^ (i : ℕ)
        have hterm_le :
            ∀ i ∈ (Finset.univ : Finset (Fin pb.dim)), ‖u i • πTilt ^ (i : ℕ)‖ ≤ 1 := by
          intro i _
          rw [norm_smul, norm_pow]
          calc
            ‖u i‖ * ‖πTilt‖ ^ (i : ℕ) ≤ 1 * 1 :=
              mul_le_mul (hu_le i) (pow_le_one₀ (norm_nonneg _) hπTilt_le)
                (pow_nonneg (norm_nonneg _) _) zero_le_one
            _ = 1 := one_mul 1
        obtain ⟨hy_le, hy_sum_diff⟩ :=
          norm_sharp_sum_sub_sum_sharp_le_natCast p E' Finset.univ
            (fun i : Fin pb.dim ↦ u i • πTilt ^ (i : ℕ)) hterm_le
        let xScaled : Tilt p E' := ϖ₁Tilt • x
        have hxScaled_le : ‖xScaled‖ ≤ 1 := by
          dsimp only [xScaled]
          rw [norm_smul, hϖ₁Tilt_norm]
          calc
            ‖ϖ₁‖ * ‖x‖ ≤ 1 * 1 := mul_le_mul hϖ₁_lt1.le hx (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have hxScaled_sharp : Tilt.sharp xScaled = z := by
          dsimp only [xScaled, z]
          rw [Algebra.smul_def, Algebra.smul_def]
          change Tilt.sharp (Tilt.mapAlgebra p E E' ϖ₁Tilt * x) = algebraMap E E' w₁ * Tilt.sharp x
          rw [map_mul, Tilt.sharp_mapAlgebra]
        let dScaled : Tilt p E' := xScaled - yScaled
        have hdScaled_le : ‖dScaled‖ ≤ 1 := by
          dsimp only [dScaled]
          rw [sub_eq_add_neg]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans
            (max_le hxScaled_le (by rwa [norm_neg]))
        have hadd_dy :
            ‖Tilt.sharp (dScaled + yScaled) - (Tilt.sharp dScaled + Tilt.sharp yScaled)‖ ≤
              ‖(p : E')‖ :=
          norm_sharp_add_sub_le_natCast p E' hdScaled_le hy_le
        rw [sub_add_cancel] at hadd_dy
        have hsum_terms : ‖(∑ i : Fin pb.dim, Tilt.sharp (u i • πTilt ^ (i : ℕ))) -
            Tilt.sharp xScaled‖ ≤ ‖(p : E')‖ := by
          rw [hxScaled_sharp, hz_sum, ← Finset.sum_sub_distrib]
          classical
          induction (Finset.univ : Finset (Fin pb.dim)) using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty, norm_zero]
            exact norm_nonneg _
          | @insert i s hi ih =>
            rw [Finset.sum_insert hi]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
            rw [Algebra.smul_def, Algebra.smul_def]
            change ‖Tilt.sharp (Tilt.mapAlgebra p E E' (u i) * πTilt ^ (i : ℕ)) -
              algebraMap E E' (a i) * (π') ^ (i : ℕ)‖ ≤ ‖(p : E')‖
            rw [map_mul, Tilt.sharp_mapAlgebra, map_pow]
            have hsplit : algebraMap E E' (Tilt.sharp (u i)) * (Tilt.sharp πTilt) ^ (i : ℕ) -
                algebraMap E E' (a i) * (π') ^ (i : ℕ) =
                algebraMap E E' (Tilt.sharp (u i) - a i) * (Tilt.sharp πTilt) ^ (i : ℕ) +
                  algebraMap E E' (a i) * ((Tilt.sharp πTilt) ^ (i : ℕ) - (π') ^ (i : ℕ)) := by
              rw [map_sub]
              ring
            rw [hsplit]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
            · rw [norm_mul, norm_algebraMap', norm_pow]
              have hπTilt_sharp_le : ‖Tilt.sharp πTilt‖ ≤ 1 :=
                (Tilt.norm_eq_norm_sharp πTilt).symm ▸ hπTilt_le
              calc
                ‖Tilt.sharp (u i) - a i‖ * ‖Tilt.sharp πTilt‖ ^ (i : ℕ) ≤ ‖(p : E')‖ * 1 :=
                  mul_le_mul (hp_norm_eq ▸ hu_diff i)
                    (pow_le_one₀ (norm_nonneg _) hπTilt_sharp_le)
                    (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
                _ = ‖(p : E')‖ := mul_one _
            · rw [norm_mul, norm_algebraMap']
              have hpow_diff := norm_pow_sub_pow_le_of_norm_le_one
                ((Tilt.norm_eq_norm_sharp πTilt).symm ▸ hπTilt_le) hπ'_le1 (i : ℕ)
              calc
                ‖a i‖ * ‖(Tilt.sharp πTilt) ^ (i : ℕ) - (π') ^ (i : ℕ)‖ ≤
                    1 * ‖Tilt.sharp πTilt - π'‖ :=
                  mul_le_mul (ha_le i) hpow_diff (norm_nonneg _) zero_le_one
                _ ≤ 1 * ‖(p : E')‖ := mul_le_mul_of_nonneg_left hπTilt_diff zero_le_one
                _ = ‖(p : E')‖ := one_mul _
        have hdScaled_norm : ‖dScaled‖ ≤ ‖ϖ₀Tilt‖ := by
          rw [Tilt.norm_eq_norm_sharp, hϖ₀Tilt_norm, ← hp_norm_eq]
          have hsplit : Tilt.sharp dScaled =
              -(Tilt.sharp xScaled - (Tilt.sharp dScaled + Tilt.sharp yScaled)) -
                ((Tilt.sharp yScaled -
                    ∑ i : Fin pb.dim, Tilt.sharp (u i • πTilt ^ (i : ℕ))) +
                  ((∑ i : Fin pb.dim, Tilt.sharp (u i • πTilt ^ (i : ℕ))) -
                    Tilt.sharp xScaled)) := by
            ring
          rw [hsplit, sub_eq_add_neg]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · rw [norm_neg]
            exact hadd_dy
          · rw [norm_neg]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy_sum_diff hsum_terms)
        refine ⟨fun i ↦ u i / ϖ₁Tilt, ϖ₀Tilt⁻¹ • dScaled, fun i ↦ ?_, ?_, ?_⟩
        · rw [norm_div, div_eq_mul_inv]
          exact mul_le_of_le_one_left (inv_nonneg.mpr hϖ₁Tilt_pos.le) (hu_le i)
        · rw [norm_smul, norm_inv]
          exact inv_mul_le_one_of_le₀ hdScaled_norm hϖ₀_pos.le
        · have hx_recover : x = ϖ₁Tilt⁻¹ • (yScaled + dScaled) := by
            have hadd_eq : yScaled + dScaled = ϖ₁Tilt • x := add_sub_cancel yScaled xScaled
            rw [hadd_eq, smul_smul, inv_mul_cancel₀ hϖ₁Tilt_ne, one_smul]
          rw [hx_recover, smul_add, Finset.smul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only
            rw [smul_smul, div_eq_inv_mul]
          · dsimp only [ρ]
            rw [smul_smul]
            congr 1
            rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hϖ₀_ne, one_mul]
  have hfin_le' : Module.finrank (Tilt p E) (Tilt p E') ≤ Module.finrank E E' := by
    rwa [pb.finrank]
  exact ⟨_instFinTilt, (Tilt.finrank_and_henselianDefect_of_finrank_le p E E' hdef hfin_le').1⟩

end RadicalStep

end PerfectoidField
