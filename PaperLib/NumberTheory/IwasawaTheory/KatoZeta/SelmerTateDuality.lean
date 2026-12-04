module

public import PaperLib.NumberTheory.Selmer.Defs
public import PaperLib.NumberTheory.Selmer.Duality
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Bloch–Kato Local Conditions, Dual-Exponential Orthogonality, and Kato Divisibility

This module develops the Bloch–Kato Selmer hierarchy, Poitou–Tate dual-exponential orthogonality,
rational Bloch–Kato Selmer collapse, integral Tamagawa annihilation, one-sided Iwasawa polynomial
divisibility, concrete realizations over `ℚ`, `ℤ`, and `Polynomial ℚ`, and rank-one BSD sharpness
atop `PaperLib.NumberTheory.Selmer.Defs` and `PaperLib.NumberTheory.Selmer.Duality`
(Bloch–Kato 1990 *Grothendieck Festschrift* Vol. I, §3, §5, and Kato 2004 *Astérisque* 295, §12,
§14).

## Main declarations

* `BlochKatoLocalFamily`, `BlochKatoDualLocalFamily`, `blochKatoSelmerStructure`,
  `pRelaxedBlochKatoStructure`, `pStrictBlochKatoStructure`, `blochKatoDualStructure`: primal/dual
  Bloch–Kato local families and induced `LinearSelmerStructure` constructors.
* `selmerModule_blochKato_eq_inf_ker_dualExp`, `relaxedQuotientEquivRangeDualExp`,
  `areDualSelmer_blochKato`, `areDualSelmer_pRelaxedBlochKato`: dual-exponential kernel presentation
  of `Sel_f` inside `Sel_{p-rel}` and local Tate orthogonality.
* `localPairing_at_p_eq_zero_of_pRelaxed`, `deRhamPairing_dualExp_eq_zero_of_pRelaxed`,
  `blochKatoDual_eq_pStrictDual_of_dualExp_ne_zero`,
  `blochKato_and_dual_collapse_of_dualExp_ne_zero`,
  `selfDual_blochKato_collapse_of_dualExp_ne_zero`: Poitou–Tate vanishing at `vp` and rational
  Bloch–Kato Selmer collapse when `dualExpMap (loc vp z) ≠ 0`.
* `integral_tamagawa_annihilates_locDual_at_p`, `annihilator_product_smul_blochKatoDual_eq_zero`,
  `exists_iwasawa_pid_generator_dvd_zeta_polynomial`,
  `iwasawa_coprime_elementary_prod_dvd_zeta_polynomial`: integral Tamagawa annihilation, strict-`p`
  product annihilator, and one-sided Iwasawa polynomial divisibility.
* `exists_rational_blochKato_collapse_rat`, `exists_quotient_torsion_blochKato_realization`,
  `exists_integral_six_torsion_selmer_int`, `exists_iwasawa_one_sided_divisibility_ratPoly`,
  `exists_rank_one_bsd_sharpness_rat`: concrete producers over `ℚ`, `ℤ`, `Polynomial ℚ` and BSD
  rank-one sharpness.
-/

@[expose] public section

namespace NumberTheory.IwasawaTheory.KatoZeta

/-! ### Section 1: Bloch–Kato Local Families, Induced Selmer Structures, and Tate Orthogonality -/

section PrimalFamily

variable (R V : Type*) (vp : V) (Hloc Hinert : V → Type*) (TangentCotangent : Type*) [CommRing R]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
  [∀ v, AddCommGroup (Hinert v)] [∀ v, Module R (Hinert v)]
  [AddCommGroup TangentCotangent] [Module R TangentCotangent]

/-- Primal Bloch–Kato local family over `R` anchored at `vp` with `bkExpSub ≤ H¹_f ≤ bkGeomSub`. -/
structure BlochKatoLocalFamily where
  /-- Inertia restriction homomorphism `res_{I_v} : Hloc v →ₗ[R] Hinert v` at place `v`. -/
  inertiaRes : ∀ v : V, Hloc v →ₗ[R] Hinert v
  /-- Dual-exponential / crystalline comparison homomorphism `exp* : Hloc vp →ₗ[R] D_cotan`. -/
  dualExpMap : Hloc vp →ₗ[R] TangentCotangent
  /-- Exponential Bloch–Kato submodule `H¹_e(vp) ≤ Hloc vp`. -/
  bkExpSub : Submodule R (Hloc vp)
  /-- Geometric (de Rham) Bloch–Kato submodule `H¹_g(vp) ≤ Hloc vp`. -/
  bkGeomSub : Submodule R (Hloc vp)
  /-- Local inclusion `H¹_e(vp) ≤ H¹_f(vp) = ker dualExpMap`. -/
  bkExpSub_le_ker_dualExpMap : bkExpSub ≤ LinearMap.ker dualExpMap
  /-- Local inclusion `H¹_f(vp) = ker dualExpMap ≤ H¹_g(vp)`. -/
  ker_dualExpMap_le_bkGeomSub : LinearMap.ker dualExpMap ≤ bkGeomSub

variable {R V vp Hloc Hinert TangentCotangent}

namespace BlochKatoLocalFamily

variable (F : BlochKatoLocalFamily R V vp Hloc Hinert TangentCotangent)

/-- The unramified local submodule `H¹_ur(v) := ker (inertiaRes v)` at place `v : V`. -/
def unramifiedSub (v : V) : Submodule R (Hloc v) := LinearMap.ker (F.inertiaRes v)

/-- Definitional characterization of `F.unramifiedSub v` as `LinearMap.ker (F.inertiaRes v)`. -/
@[simp] theorem unramifiedSub_eq_ker_inertiaRes (v : V) :
    F.unramifiedSub v = LinearMap.ker (F.inertiaRes v) := rfl

/-- The finite Bloch–Kato submodule `H¹_f(vp) := ker dualExpMap` at `vp`. -/
def bkFinSub : Submodule R (Hloc vp) := LinearMap.ker F.dualExpMap

/-- Definitional characterization of `F.bkFinSub` as `LinearMap.ker F.dualExpMap`. -/
@[simp] theorem bkFinSub_eq_ker_dualExpMap : F.bkFinSub = LinearMap.ker F.dualExpMap := rfl

/-- Membership in `F.bkFinSub` is vanishing under `F.dualExpMap`. -/
theorem mem_bkFinSub_iff {x : Hloc vp} : x ∈ F.bkFinSub ↔ F.dualExpMap x = 0 := Iff.rfl

/-- Local inclusion `H¹_e(vp) ≤ H¹_f(vp)` at `vp`. -/
theorem bkExpSub_le_bkFinSub : F.bkExpSub ≤ F.bkFinSub := F.bkExpSub_le_ker_dualExpMap

/-- Local inclusion `H¹_f(vp) ≤ H¹_g(vp)` at `vp`. -/
theorem bkFinSub_le_bkGeomSub : F.bkFinSub ≤ F.bkGeomSub := F.ker_dualExpMap_le_bkGeomSub

/-- Transitive local inclusion `H¹_e(vp) ≤ H¹_g(vp)` at `vp`. -/
theorem bkExpSub_le_bkGeomSub : F.bkExpSub ≤ F.bkGeomSub :=
  F.bkExpSub_le_bkFinSub.trans F.bkFinSub_le_bkGeomSub

/-- Placewise exponential condition `H¹_e(v)`: `bkExpSub` at `vp` and `unramifiedSub v` outside. -/
noncomputable def localExpCond (v : V) : Submodule R (Hloc v) := by
  classical
  exact if h : v = vp then h ▸ F.bkExpSub else F.unramifiedSub v

/-- At `vp`, `F.localExpCond vp` equals `F.bkExpSub`. -/
@[simp] theorem localExpCond_at_p : F.localExpCond vp = F.bkExpSub := by simp [localExpCond]

/-- Away from `vp`, `F.localExpCond v` equals `F.unramifiedSub v`. -/
theorem localExpCond_of_ne {v : V} (hv : v ≠ vp) : F.localExpCond v = F.unramifiedSub v := by
  simp [localExpCond, hv]

/-- Placewise finite condition `H¹_f(v)`: `bkFinSub` at `vp` and `unramifiedSub v` outside. -/
noncomputable def localFinCond (v : V) : Submodule R (Hloc v) := by
  classical
  exact if h : v = vp then h ▸ F.bkFinSub else F.unramifiedSub v

/-- At `vp`, `F.localFinCond vp` equals `F.bkFinSub`. -/
@[simp] theorem localFinCond_at_p : F.localFinCond vp = F.bkFinSub := by simp [localFinCond]

/-- Away from `vp`, `F.localFinCond v` equals `F.unramifiedSub v`. -/
theorem localFinCond_of_ne {v : V} (hv : v ≠ vp) : F.localFinCond v = F.unramifiedSub v := by
  simp [localFinCond, hv]

/-- Placewise geometric condition `H¹_g(v)`: `bkGeomSub` at `vp` and `unramifiedSub v` outside. -/
noncomputable def localGeomCond (v : V) : Submodule R (Hloc v) := by
  classical
  exact if h : v = vp then h ▸ F.bkGeomSub else F.unramifiedSub v

/-- At `vp`, `F.localGeomCond vp` equals `F.bkGeomSub`. -/
@[simp] theorem localGeomCond_at_p : F.localGeomCond vp = F.bkGeomSub := by simp [localGeomCond]

/-- Away from `vp`, `F.localGeomCond v` equals `F.unramifiedSub v`. -/
theorem localGeomCond_of_ne {v : V} (hv : v ≠ vp) : F.localGeomCond v = F.unramifiedSub v := by
  simp [localGeomCond, hv]

end BlochKatoLocalFamily

section PrimalSelmerConstructors

variable (F : BlochKatoLocalFamily R V vp Hloc Hinert TangentCotangent)

/-- The exponential Bloch–Kato `LinearSelmerStructure` (`H¹_e` at all places). -/
noncomputable def blochKatoExpSelmerStructure : LinearSelmerStructure R Hloc := ⟨F.localExpCond⟩

/-- The finite Bloch–Kato `LinearSelmerStructure` (`H¹_f` at all places). -/
noncomputable def blochKatoSelmerStructure : LinearSelmerStructure R Hloc := ⟨F.localFinCond⟩

/-- The geometric Bloch–Kato `LinearSelmerStructure` (`H¹_g` at all places). -/
noncomputable def blochKatoGeomSelmerStructure : LinearSelmerStructure R Hloc := ⟨F.localGeomCond⟩

/-- The `{p}`-relaxed Bloch–Kato `LinearSelmerStructure` (`⊤` at `vp`, `H¹_ur` outside). -/
noncomputable def pRelaxedBlochKatoStructure : LinearSelmerStructure R Hloc :=
  (blochKatoSelmerStructure F).relax {vp}

/-- Definitional identification of `pRelaxedBlochKatoStructure F` with `{vp}`-relaxation. -/
@[simp] theorem pRelaxedBlochKatoStructure_eq_relax :
    pRelaxedBlochKatoStructure F = (blochKatoSelmerStructure F).relax {vp} := rfl

/-- The `{p}`-strict Bloch–Kato `LinearSelmerStructure` (`⊥` at `vp`, `H¹_ur` outside). -/
noncomputable def pStrictBlochKatoStructure : LinearSelmerStructure R Hloc :=
  (blochKatoSelmerStructure F).strictify {vp}

/-- Definitional identification of `pStrictBlochKatoStructure F` with `{vp}`-strictification. -/
@[simp] theorem pStrictBlochKatoStructure_eq_strictify :
    pStrictBlochKatoStructure F = (blochKatoSelmerStructure F).strictify {vp} := rfl

/-- At `vp`, `blochKatoSelmerStructure F` cuts out `LinearMap.ker F.dualExpMap`. -/
theorem blochKatoSelmerStructure_localCond_at_p :
    (blochKatoSelmerStructure F).localCond vp = LinearMap.ker F.dualExpMap := F.localFinCond_at_p

/-- Away from `vp`, `blochKatoSelmerStructure F` cuts out `F.unramifiedSub v`. -/
theorem blochKatoSelmerStructure_localCond_of_ne {v : V} (hv : v ≠ vp) :
    (blochKatoSelmerStructure F).localCond v = F.unramifiedSub v := F.localFinCond_of_ne hv

/-- Lattice refinement `pStrictBlochKatoStructure F ≤ blochKatoExpSelmerStructure F`. -/
theorem pStrict_le_blochKatoExp : pStrictBlochKatoStructure F ≤ blochKatoExpSelmerStructure F := by
  intro v
  by_cases hv : v = vp
  · subst v
    rw [pStrictBlochKatoStructure_eq_strictify,
      LinearSelmerStructure.strictify_localCond_of_mem (Set.mem_singleton vp)]
    exact bot_le
  · rw [pStrictBlochKatoStructure_eq_strictify,
      LinearSelmerStructure.strictify_localCond_of_notMem (Set.mem_singleton_iff.not.mpr hv),
      blochKatoSelmerStructure_localCond_of_ne F hv]
    exact (F.localExpCond_of_ne hv).ge

/-- Lattice refinement `blochKatoExpSelmerStructure F ≤ blochKatoSelmerStructure F`. -/
theorem blochKatoExp_le_blochKato : blochKatoExpSelmerStructure F ≤ blochKatoSelmerStructure F := by
  intro v
  by_cases hv : v = vp
  · exact hv ▸ (F.localExpCond_at_p.trans_le F.bkExpSub_le_ker_dualExpMap).trans_eq
      F.localFinCond_at_p.symm
  · exact (F.localExpCond_of_ne hv).trans_le (F.localFinCond_of_ne hv).ge

/-- Lattice refinement `blochKatoSelmerStructure F ≤ blochKatoGeomSelmerStructure F`. -/
theorem blochKato_le_blochKatoGeom :
    blochKatoSelmerStructure F ≤ blochKatoGeomSelmerStructure F := by
  intro v
  by_cases hv : v = vp
  · exact hv ▸ (F.localFinCond_at_p.trans_le F.ker_dualExpMap_le_bkGeomSub).trans_eq
      F.localGeomCond_at_p.symm
  · exact (F.localFinCond_of_ne hv).trans_le (F.localGeomCond_of_ne hv).ge

/-- Lattice refinement `blochKatoGeomSelmerStructure F ≤ pRelaxedBlochKatoStructure F`. -/
theorem blochKatoGeom_le_pRelaxed :
    blochKatoGeomSelmerStructure F ≤ pRelaxedBlochKatoStructure F := by
  intro v
  by_cases hv : v = vp
  · subst v
    rw [pRelaxedBlochKatoStructure_eq_relax,
      LinearSelmerStructure.relax_localCond_of_mem (Set.mem_singleton vp)]
    exact le_top
  · rw [pRelaxedBlochKatoStructure_eq_relax,
      LinearSelmerStructure.relax_localCond_of_notMem (Set.mem_singleton_iff.not.mpr hv),
      blochKatoSelmerStructure_localCond_of_ne F hv]
    exact (F.localGeomCond_of_ne hv).le

/-- Lattice refinement `pStrictBlochKatoStructure F ≤ blochKatoSelmerStructure F`. -/
theorem pStrict_le_blochKato : pStrictBlochKatoStructure F ≤ blochKatoSelmerStructure F :=
  (blochKatoSelmerStructure F).strictify_le {vp}

/-- Lattice refinement `blochKatoSelmerStructure F ≤ pRelaxedBlochKatoStructure F`. -/
theorem blochKato_le_pRelaxed : blochKatoSelmerStructure F ≤ pRelaxedBlochKatoStructure F :=
  (blochKatoSelmerStructure F).le_relax {vp}

end PrimalSelmerConstructors

section PrimalGlobal

variable {Hglob : Type*} [AddCommGroup Hglob] [Module R Hglob]
  (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) (F : BlochKatoLocalFamily R V vp Hloc Hinert TangentCotangent)

/-- Global Selmer inclusion `Sel_{p-str} ≤ Sel_f`. -/
theorem selmerModule_pStrict_le_blochKato : selmerModule loc (pStrictBlochKatoStructure F) ≤
    selmerModule loc (blochKatoSelmerStructure F) :=
  selmerModule_mono_of_le (pStrict_le_blochKato F)

/-- Global Selmer inclusion `Sel_f ≤ Sel_{p-rel}`. -/
theorem selmerModule_blochKato_le_pRelaxed : selmerModule loc (blochKatoSelmerStructure F) ≤
    selmerModule loc (pRelaxedBlochKatoStructure F) :=
  selmerModule_mono_of_le (blochKato_le_pRelaxed F)

/-- Global Bloch–Kato Selmer chain `Sel_{p-str} ≤ Sel_e ≤ Sel_f ≤ Sel_g ≤ Sel_{p-rel}`. -/
theorem selmerModule_blochKato_chain : selmerModule loc (pStrictBlochKatoStructure F) ≤
      selmerModule loc (blochKatoExpSelmerStructure F) ∧
    selmerModule loc (blochKatoExpSelmerStructure F) ≤
      selmerModule loc (blochKatoSelmerStructure F) ∧
    selmerModule loc (blochKatoSelmerStructure F) ≤
      selmerModule loc (blochKatoGeomSelmerStructure F) ∧
    selmerModule loc (blochKatoGeomSelmerStructure F) ≤
      selmerModule loc (pRelaxedBlochKatoStructure F) :=
  ⟨selmerModule_mono_of_le (pStrict_le_blochKatoExp F),
    selmerModule_mono_of_le (blochKatoExp_le_blochKato F),
    selmerModule_mono_of_le (blochKato_le_blochKatoGeom F),
    selmerModule_mono_of_le (blochKatoGeom_le_pRelaxed F)⟩

/-- Membership in `Sel_{p-rel}` is equivalent to `loc v z ∈ F.unramifiedSub v` for all `v ≠ vp`. -/
theorem mem_pRelaxedBlochKato_iff {z : Hglob} :
    z ∈ selmerModule loc (pRelaxedBlochKatoStructure F) ↔
      ∀ v : V, v ≠ vp → loc v z ∈ F.unramifiedSub v := by
  rw [pRelaxedBlochKatoStructure_eq_relax, mem_selmerModule_relax_iff]
  refine forall_congr' fun v ↦ ?_
  rw [Set.mem_singleton_iff]
  exact ⟨fun h hv ↦ blochKatoSelmerStructure_localCond_of_ne F hv ▸ h hv,
    fun h hv ↦ (blochKatoSelmerStructure_localCond_of_ne F hv).symm ▸ h hv⟩

/-- Membership in `Sel_{p-str}` is membership in `Sel_f` together with `loc vp z = 0`. -/
theorem mem_pStrictBlochKato_iff {z : Hglob} :
    z ∈ selmerModule loc (pStrictBlochKatoStructure F) ↔
      z ∈ selmerModule loc (blochKatoSelmerStructure F) ∧ loc vp z = 0 := by
  rw [pStrictBlochKatoStructure_eq_strictify, mem_selmerModule_strictify_iff,
    Set.forall_mem_singleton]

/-- The global dual-exponential homomorphism `exp* ∘ loc_{vp} : Hglob →ₗ[R] TangentCotangent`. -/
def globalDualExpMap : Hglob →ₗ[R] TangentCotangent := F.dualExpMap.comp (loc vp)

/-- `z ∈ Sel_f` holds iff `z ∈ Sel_{p-rel}` and `F.dualExpMap (loc vp z) = 0`. -/
theorem mem_blochKato_iff_pRelaxed_and_dualExp_eq_zero {z : Hglob} :
    z ∈ selmerModule loc (blochKatoSelmerStructure F) ↔
      z ∈ selmerModule loc (pRelaxedBlochKatoStructure F) ∧ F.dualExpMap (loc vp z) = 0 := by
  rw [mem_selmerModule_iff, mem_pRelaxedBlochKato_iff]
  refine ⟨fun h ↦ ⟨fun v hv ↦ blochKatoSelmerStructure_localCond_of_ne F hv ▸ h v,
    LinearMap.mem_ker.mp (blochKatoSelmerStructure_localCond_at_p F ▸ h vp)⟩,
    fun ⟨htame, hp⟩ v ↦ ?_⟩
  by_cases hv : v = vp
  · subst hv
    exact (blochKatoSelmerStructure_localCond_at_p F).symm ▸ LinearMap.mem_ker.mpr hp
  · exact (blochKatoSelmerStructure_localCond_of_ne F hv).symm ▸ htame v hv

/-- Exact intersection `Sel_f = Sel_{p-rel} ⊓ LinearMap.ker (F.dualExpMap.comp (loc vp))`. -/
theorem selmerModule_blochKato_eq_inf_ker_dualExp :
    selmerModule loc (blochKatoSelmerStructure F) =
      selmerModule loc (pRelaxedBlochKatoStructure F) ⊓
        LinearMap.ker (F.dualExpMap.comp (loc vp)) := by
  ext z
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.comp_apply]
  exact mem_blochKato_iff_pRelaxed_and_dualExp_eq_zero loc F

/-- The restricted dual-exponential map on `selmerModule loc (pRelaxedBlochKatoStructure F)`. -/
noncomputable def relaxedDualExpMap :
    selmerModule loc (pRelaxedBlochKatoStructure F) →ₗ[R] TangentCotangent :=
  (globalDualExpMap loc F).comp (selmerModule loc (pRelaxedBlochKatoStructure F)).subtype

/-- Evaluation of `relaxedDualExpMap loc F` on `z ∈ Sel_{p-rel}`. -/
theorem relaxedDualExpMap_apply (z : selmerModule loc (pRelaxedBlochKatoStructure F)) :
    relaxedDualExpMap loc F z = F.dualExpMap (loc vp z.1) := rfl

/-- `ker (relaxedDualExpMap loc F)` is the subtype preimage of `Sel_f` in `Sel_{p-rel}`. -/
theorem ker_relaxedDualExpMap : LinearMap.ker (relaxedDualExpMap loc F) =
    (selmerModule loc (blochKatoSelmerStructure F)).comap
      (selmerModule loc (pRelaxedBlochKatoStructure F)).subtype := by
  ext z
  rw [LinearMap.mem_ker, relaxedDualExpMap_apply, Submodule.mem_comap, Submodule.coe_subtype,
    mem_blochKato_iff_pRelaxed_and_dualExp_eq_zero]
  exact ⟨fun hz ↦ ⟨z.2, hz⟩, fun hz ↦ hz.2⟩

/-- Pushing `LinearMap.ker (relaxedDualExpMap loc F)` forward to `Hglob` recovers `Sel_f`. -/
theorem map_subtype_ker_relaxedDualExpMap : (LinearMap.ker (relaxedDualExpMap loc F)).map
      (selmerModule loc (pRelaxedBlochKatoStructure F)).subtype =
    selmerModule loc (blochKatoSelmerStructure F) := by
  rw [ker_relaxedDualExpMap]
  exact Submodule.map_comap_eq_self (by
    rw [Submodule.range_subtype]
    exact selmerModule_blochKato_le_pRelaxed loc F)

/-- Canonical `R`-linear equivalence identifying `Sel_{p-rel} / Sel_f` with `im(exp*_rel)`. -/
noncomputable def relaxedQuotientEquivRangeDualExp :
    (selmerModule loc (pRelaxedBlochKatoStructure F) ⧸
        (selmerModule loc (blochKatoSelmerStructure F)).comap
          (selmerModule loc (pRelaxedBlochKatoStructure F)).subtype) ≃ₗ[R]
      LinearMap.range (relaxedDualExpMap loc F) :=
  (Submodule.quotEquivOfEq _ _ (ker_relaxedDualExpMap loc F).symm).trans
    (relaxedDualExpMap loc F).quotKerEquivRange

/-- Evaluating `relaxedQuotientEquivRangeDualExp loc F` on `Submodule.Quotient.mk z`. -/
theorem relaxedQuotientEquivRangeDualExp_apply_mk
    (z : selmerModule loc (pRelaxedBlochKatoStructure F)) :
    (relaxedQuotientEquivRangeDualExp loc F (Submodule.Quotient.mk z) : TangentCotangent) =
      F.dualExpMap (loc vp z.1) := rfl

end PrimalGlobal

end PrimalFamily

section DualFamilyAndOrthogonality

variable (R V : Type*) (vp : V) (HlocDual HinertDual : V → Type*) (DualTangent : Type*) [CommRing R]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module R (HlocDual v)]
  [∀ v, AddCommGroup (HinertDual v)] [∀ v, Module R (HinertDual v)]
  [AddCommGroup DualTangent] [Module R DualTangent]

/-- Dual Bloch–Kato local family over `R` anchored at `vp` with `bkExpMap` into `dualFinSub`. -/
structure BlochKatoDualLocalFamily where
  /-- Dual inertia restriction homomorphism `res*_{I_v} : HlocDual v →ₗ[R] HinertDual v`. -/
  inertiaRes : ∀ v : V, HlocDual v →ₗ[R] HinertDual v
  /-- Bloch–Kato exponential map `exp : DualTangent →ₗ[R] HlocDual vp` at `vp`. -/
  bkExpMap : DualTangent →ₗ[R] HlocDual vp
  /-- Dual finite Bloch–Kato submodule `H¹_f(vp)* ≤ HlocDual vp`. -/
  dualFinSub : Submodule R (HlocDual vp)
  /-- Local inclusion `im(exp) ≤ dualFinSub`. -/
  range_bkExpMap_le_dualFinSub : LinearMap.range bkExpMap ≤ dualFinSub

variable {R V vp HlocDual HinertDual DualTangent}

namespace BlochKatoDualLocalFamily

variable (G : BlochKatoDualLocalFamily R V vp HlocDual HinertDual DualTangent)

/-- Dual unramified submodule `H¹_ur(v)* := ker (inertiaRes v)` at place `v : V`. -/
def unramifiedSub (v : V) : Submodule R (HlocDual v) := LinearMap.ker (G.inertiaRes v)

/-- Definitional characterization of `BlochKatoDualLocalFamily.unramifiedSub`. -/
@[simp] theorem dualUnramifiedSub_eq_ker_inertiaRes (v : V) :
    G.unramifiedSub v = LinearMap.ker (G.inertiaRes v) := rfl

/-- Placewise dual finite condition: `G.dualFinSub` at `vp` and `G.unramifiedSub v` outside. -/
noncomputable def localFinCond (v : V) : Submodule R (HlocDual v) := by
  classical
  exact if h : v = vp then h ▸ G.dualFinSub else G.unramifiedSub v

/-- At `vp`, `G.localFinCond vp` equals `G.dualFinSub`. -/
@[simp] theorem localDualFinCond_at_p : G.localFinCond vp = G.dualFinSub := by simp [localFinCond]

/-- Away from `vp`, `G.localFinCond v` equals `G.unramifiedSub v`. -/
theorem localDualFinCond_of_ne {v : V} (hv : v ≠ vp) : G.localFinCond v = G.unramifiedSub v := by
  simp [localFinCond, hv]

end BlochKatoDualLocalFamily

section DualConstructors

variable (G : BlochKatoDualLocalFamily R V vp HlocDual HinertDual DualTangent)

/-- The dual Bloch–Kato `LinearSelmerStructure` (`H¹_f(V*(1))` at all places). -/
noncomputable def blochKatoDualStructure : LinearSelmerStructure R HlocDual := ⟨G.localFinCond⟩

/-- The `{p}`-relaxed dual Bloch–Kato `LinearSelmerStructure` (`⊤` at `vp`, `H¹_ur*` outside). -/
noncomputable def pRelaxedDualStructure : LinearSelmerStructure R HlocDual :=
  (blochKatoDualStructure G).relax {vp}

/-- Definitional identification of `pRelaxedDualStructure G` with `{vp}`-relaxation. -/
@[simp] theorem pRelaxedDualStructure_eq_relax :
    pRelaxedDualStructure G = (blochKatoDualStructure G).relax {vp} := rfl

/-- The `{p}`-strict dual Bloch–Kato `LinearSelmerStructure` (`⊥` at `vp`, `H¹_ur*` outside). -/
noncomputable def pStrictDualStructure : LinearSelmerStructure R HlocDual :=
  (blochKatoDualStructure G).strictify {vp}

/-- Definitional identification of `pStrictDualStructure G` with `{vp}`-strictification. -/
@[simp] theorem pStrictDualStructure_eq_strictify :
    pStrictDualStructure G = (blochKatoDualStructure G).strictify {vp} := rfl

/-- At `vp`, `blochKatoDualStructure G` cuts out `G.dualFinSub`. -/
theorem blochKatoDualStructure_localCond_at_p :
    (blochKatoDualStructure G).localCond vp = G.dualFinSub := G.localDualFinCond_at_p

/-- Away from `vp`, `blochKatoDualStructure G` cuts out `G.unramifiedSub v`. -/
theorem blochKatoDualStructure_localCond_of_ne {v : V} (hv : v ≠ vp) :
    (blochKatoDualStructure G).localCond v = G.unramifiedSub v := G.localDualFinCond_of_ne hv

/-- Membership in `Sel*_{p-str}` is membership in `Sel*_f` together with `locDual vp s = 0`. -/
theorem mem_pStrictDual_iff {HglobDual : Type*} [AddCommGroup HglobDual] [Module R HglobDual]
    (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v) {s : HglobDual} :
    s ∈ selmerModule locDual (pStrictDualStructure G) ↔
      s ∈ selmerModule locDual (blochKatoDualStructure G) ∧ locDual vp s = 0 := by
  rw [pStrictDualStructure_eq_strictify, mem_selmerModule_strictify_iff, Set.forall_mem_singleton]

end DualConstructors

section TateOrthogonality

variable {Hloc Hinert : V → Type*} {TangentCotangent D : Type*}
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
  [∀ v, AddCommGroup (Hinert v)] [∀ v, Module R (Hinert v)]
  [AddCommGroup TangentCotangent] [Module R TangentCotangent] [AddCommGroup D] [Module R D]
  (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
  (F : BlochKatoLocalFamily R V vp Hloc Hinert TangentCotangent)
  (G : BlochKatoDualLocalFamily R V vp HlocDual HinertDual DualTangent)

/-- De Rham / dual-exponential adjunction implies `im(exp) ≤ (F.bkFinSub)^⊥` under `B vp`. -/
theorem range_bkExpMap_le_orthogonal_bkFinSub (BdR : TangentCotangent →ₗ[R] DualTangent →ₗ[R] D)
    (hadj : ∀ (x : Hloc vp) (ω : DualTangent), B vp x (G.bkExpMap ω) = BdR (F.dualExpMap x) ω) :
    LinearMap.range G.bkExpMap ≤ F.bkFinSub.orthogonalBilin (B vp) := by
  rintro _ ⟨ω, rfl⟩ x hx
  rw [hadj x ω, F.mem_bkFinSub_iff.mp hx, map_zero, LinearMap.zero_apply]

/-- When `im(exp) = G.dualFinSub` and `(ker exp*)^⊥ ≤ im(exp)`, `(F.bkFinSub)^⊥ = G.dualFinSub`. -/
theorem orthogonal_bkFinSub_eq_dualFinSub (BdR : TangentCotangent →ₗ[R] DualTangent →ₗ[R] D)
    (hadj : ∀ (x : Hloc vp) (ω : DualTangent), B vp x (G.bkExpMap ω) = BdR (F.dualExpMap x) ω)
    (hsurj : G.dualFinSub ≤ LinearMap.range G.bkExpMap)
    (horth_le : F.bkFinSub.orthogonalBilin (B vp) ≤ LinearMap.range G.bkExpMap) :
    F.bkFinSub.orthogonalBilin (B vp) = G.dualFinSub :=
  (le_antisymm horth_le (range_bkExpMap_le_orthogonal_bkFinSub B F G BdR hadj)).trans
    (le_antisymm G.range_bkExpMap_le_dualFinSub hsurj)

/-- Bloch–Kato local Tate duality: `(blochKatoSelmerStructure F)^{*_B} = blochKatoDualStructure G`.
-/
theorem dualSelmerStructure_blochKato_eq
    (htame : ∀ v : V, v ≠ vp → (F.unramifiedSub v).orthogonalBilin (B v) = G.unramifiedSub v)
    (hp : F.bkFinSub.orthogonalBilin (B vp) = G.dualFinSub) :
    dualSelmerStructure B (blochKatoSelmerStructure F) = blochKatoDualStructure G := by
  refine LinearSelmerStructure.ext (funext fun v ↦ ?_)
  rw [dualSelmerStructure_localCond]
  by_cases hv : v = vp
  · subst hv
    rw [blochKatoSelmerStructure_localCond_at_p, ← F.bkFinSub_eq_ker_dualExpMap, hp,
      blochKatoDualStructure_localCond_at_p]
  · rw [blochKatoSelmerStructure_localCond_of_ne F hv, htame v hv,
      blochKatoDualStructure_localCond_of_ne G hv]

/-- `AreDualSelmer` compatibility of `blochKatoSelmerStructure F` and `blochKatoDualStructure G`. -/
theorem areDualSelmer_blochKato
    (htame : ∀ v : V, v ≠ vp → (F.unramifiedSub v).orthogonalBilin (B v) = G.unramifiedSub v)
    (hp : F.bkFinSub.orthogonalBilin (B vp) = G.dualFinSub) :
    AreDualSelmer B (blochKatoSelmerStructure F) (blochKatoDualStructure G) :=
  areDualSelmer_iff.mpr (dualSelmerStructure_blochKato_eq B F G htame hp).symm

/-- Unconditional strict-to-relaxed duality: `(F_{p-str})^{*_B} = F*_{p-rel}`. -/
theorem dualSelmerStructure_pStrictBlochKato_eq
    (htame : ∀ v : V, v ≠ vp → (F.unramifiedSub v).orthogonalBilin (B v) = G.unramifiedSub v)
    (hp : F.bkFinSub.orthogonalBilin (B vp) = G.dualFinSub) :
    dualSelmerStructure B (pStrictBlochKatoStructure F) = pRelaxedDualStructure G := by
  rw [pStrictBlochKatoStructure_eq_strictify, dualSelmerStructure_strictify,
    dualSelmerStructure_blochKato_eq B F G htame hp, pRelaxedDualStructure_eq_relax]

/-- `AreDualSelmer` compatibility of `pStrictBlochKatoStructure F` and `pRelaxedDualStructure G`. -/
theorem areDualSelmer_pStrictBlochKato
    (htame : ∀ v : V, v ≠ vp → (F.unramifiedSub v).orthogonalBilin (B v) = G.unramifiedSub v)
    (hp : F.bkFinSub.orthogonalBilin (B vp) = G.dualFinSub) :
    AreDualSelmer B (pStrictBlochKatoStructure F) (pRelaxedDualStructure G) :=
  areDualSelmer_iff.mpr (dualSelmerStructure_pStrictBlochKato_eq B F G htame hp).symm

/-- Relaxed-to-strict duality under right-separability at `vp`: `(F_{p-rel})^{*_B} = F*_{p-str}`. -/
theorem dualSelmerStructure_pRelaxedBlochKato_eq
    (htame : ∀ v : V, v ≠ vp → (F.unramifiedSub v).orthogonalBilin (B v) = G.unramifiedSub v)
    (hp : F.bkFinSub.orthogonalBilin (B vp) = G.dualFinSub) (hsep : (B vp).SeparatingRight) :
    dualSelmerStructure B (pRelaxedBlochKatoStructure F) = pStrictDualStructure G := by
  rw [pRelaxedBlochKatoStructure_eq_relax,
    dualSelmerStructure_relax_of_separatingRight B (blochKatoSelmerStructure F)
      (fun v hv ↦ Set.mem_singleton_iff.mp hv ▸ hsep),
    dualSelmerStructure_blochKato_eq B F G htame hp, pStrictDualStructure_eq_strictify]

/-- `AreDualSelmer` compatibility of `pRelaxedBlochKatoStructure` and `pStrictDualStructure`. -/
theorem areDualSelmer_pRelaxedBlochKato
    (htame : ∀ v : V, v ≠ vp → (F.unramifiedSub v).orthogonalBilin (B v) = G.unramifiedSub v)
    (hp : F.bkFinSub.orthogonalBilin (B vp) = G.dualFinSub) (hsep : (B vp).SeparatingRight) :
    AreDualSelmer B (pRelaxedBlochKatoStructure F) (pStrictDualStructure G) :=
  areDualSelmer_iff.mpr (dualSelmerStructure_pRelaxedBlochKato_eq B F G htame hp hsep).symm

end TateOrthogonality

end DualFamilyAndOrthogonality

/-! ### Section 2: Poitou–Tate Reciprocity Orthogonality and Rational Selmer Collapse -/

section CommRingReciprocity

variable {R V Hglob HglobDual D TangentCotangent DualTangent : Type*}
  {vp : V} {Hloc Hinert HlocDual HinertDual : V → Type*} [CommRing R]
  [AddCommGroup Hglob] [Module R Hglob] [AddCommGroup HglobDual] [Module R HglobDual]
  [AddCommGroup D] [Module R D] [AddCommGroup TangentCotangent] [Module R TangentCotangent]
  [AddCommGroup DualTangent] [Module R DualTangent]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
  [∀ v, AddCommGroup (Hinert v)] [∀ v, Module R (Hinert v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module R (HlocDual v)]
  [∀ v, AddCommGroup (HinertDual v)] [∀ v, Module R (HinertDual v)]

section DualPairReciprocity

variable (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
  (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
  (F : BlochKatoLocalFamily R V vp Hloc Hinert TangentCotangent)
  (G : BlochKatoDualLocalFamily R V vp HlocDual HinertDual DualTangent)

/-- Tame local vanishing: `B v (loc v z) (locDual v s) = 0` for `v ≠ vp`, `z ∈ Sel_{p-rel}`, and
`s ∈ Sel*_f`. -/
theorem tame_localPairing_eq_zero_of_pRelaxed
    (htame : ∀ v : V, v ≠ vp → G.unramifiedSub v ≤ (F.unramifiedSub v).orthogonalBilin (B v))
    {z : Hglob} (hz : z ∈ selmerModule loc (pRelaxedBlochKatoStructure F))
    {s : HglobDual} (hs : s ∈ selmerModule locDual (blochKatoDualStructure G))
    {v : V} (hv : v ≠ vp) : B v (loc v z) (locDual v s) = 0 :=
  htame v hv (blochKatoDualStructure_localCond_of_ne G hv ▸ mem_selmerModule_iff.mp hs v)
    (loc v z) ((mem_pRelaxedBlochKato_iff loc F).mp hz v hv)

/-- Poitou–Tate reciprocity forced vanishing at `vp`: every `z ∈ Sel_{p-rel}` and `s ∈ Sel*_f`
satisfy `B vp (loc vp z) (locDual vp s) = 0`. -/
theorem localPairing_at_p_eq_zero_of_pRelaxed (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (htame : ∀ v : V, v ≠ vp → G.unramifiedSub v ≤ (F.unramifiedSub v).orthogonalBilin (B v))
    {z : Hglob} (hz : z ∈ selmerModule loc (pRelaxedBlochKatoStructure F))
    {s : HglobDual} (hs : s ∈ selmerModule locDual (blochKatoDualStructure G)) :
    B vp (loc vp z) (locDual vp s) = 0 := by
  have hsingle : (∑ᶠ v : V, B v (loc v z) (locDual v s)) = B vp (loc vp z) (locDual vp s) :=
    finsum_eq_single (fun v : V ↦ B v (loc v z) (locDual v s)) vp
      (fun v hv ↦ tame_localPairing_eq_zero_of_pRelaxed B loc locDual F G htame hz hs hv)
  rw [← hsingle, hrec.finsum_eq_zero z s]

/-- Single-place reciprocity vanishing at `vp` from `AreDualSelmer`. -/
theorem localPairing_at_p_eq_zero_of_areDualSelmer (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (hdual : AreDualSelmer B (blochKatoSelmerStructure F) (blochKatoDualStructure G))
    {z : Hglob} (hz : z ∈ selmerModule loc (pRelaxedBlochKatoStructure F))
    {s : HglobDual} (hs : s ∈ selmerModule locDual (blochKatoDualStructure G)) :
    B vp (loc vp z) (locDual vp s) = 0 := by
  rw [areDualSelmer_iff] at hdual
  exact localPairing_eq_zero_of_mem_relax_singleton hrec vp
    (pRelaxedBlochKatoStructure_eq_relax F ▸ hz) (hdual ▸ hs)

/-- De Rham / dual-exponential adjunction transfer: global reciprocity forces
`BdR (F.dualExpMap (loc vp z)) ω = 0` whenever `G.bkExpMap ω = locDual vp s`. -/
theorem deRhamPairing_dualExp_eq_zero_of_pRelaxed (BdR : TangentCotangent →ₗ[R] DualTangent →ₗ[R] D)
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (htame : ∀ v : V, v ≠ vp → G.unramifiedSub v ≤ (F.unramifiedSub v).orthogonalBilin (B v))
    (hadj : ∀ (x : Hloc vp) (ω : DualTangent), B vp x (G.bkExpMap ω) = BdR (F.dualExpMap x) ω)
    {z : Hglob} (hz : z ∈ selmerModule loc (pRelaxedBlochKatoStructure F))
    {s : HglobDual} (hs : s ∈ selmerModule locDual (blochKatoDualStructure G))
    {ω : DualTangent} (hω : G.bkExpMap ω = locDual vp s) :
    BdR (F.dualExpMap (loc vp z)) ω = 0 := by
  rw [← hadj (loc vp z) ω, hω]
  exact localPairing_at_p_eq_zero_of_pRelaxed B loc locDual F G hrec htame hz hs

end DualPairReciprocity

/-- Under reciprocity, `poitouTatePairing` at `{vp}` annihilates `{vp}`-relaxed obstructions. -/
theorem poitouTatePairing_singleton_p_eq_zero (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (F : BlochKatoLocalFamily R V vp Hloc Hinert TangentCotangent)
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (z : selmerModule loc ((blochKatoSelmerStructure F).relax (({vp} : Finset V) : Set V)))
    (sbar : selmerModule locDual (dualSelmerStructure B (blochKatoSelmerStructure F)) ⧸
      (selmerModule locDual ((dualSelmerStructure B (blochKatoSelmerStructure F)).strictify
        (({vp} : Finset V) : Set V))).comap
        (selmerModule locDual (dualSelmerStructure B (blochKatoSelmerStructure F))).subtype) :
    poitouTatePairing B locDual (blochKatoSelmerStructure F) ({vp} : Finset V)
      (relaxObstructionMap loc (blochKatoSelmerStructure F) (({vp} : Finset V) : Set V) z)
      sbar = 0 :=
  poitouTatePairing_relaxObstructionMap_eq_zero hrec (blochKatoSelmerStructure F) ({vp} : Finset V)
    z sbar

end CommRingReciprocity

section FieldCollapse

variable {E V Hglob HglobDual D TangentCotangent DualTangent : Type*}
  {vp : V} {Hloc Hinert HlocDual HinertDual : V → Type*} [Field E]
  [AddCommGroup Hglob] [Module E Hglob] [AddCommGroup HglobDual] [Module E HglobDual]
  [AddCommGroup D] [Module E D] [AddCommGroup TangentCotangent] [Module E TangentCotangent]
  [AddCommGroup DualTangent] [Module E DualTangent]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module E (Hloc v)]
  [∀ v, AddCommGroup (Hinert v)] [∀ v, Module E (Hinert v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module E (HlocDual v)]
  [∀ v, AddCommGroup (HinertDual v)] [∀ v, Module E (HinertDual v)]

private lemma dualTangent_eq_zero_of_bdR_eq_zero [FiniteDimensional E DualTangent]
    (hdim : Module.finrank E DualTangent = 1) (BdR : TangentCotangent →ₗ[E] DualTangent →ₗ[E] D)
    (hBdR : BdR.SeparatingLeft) {η : TangentCotangent} (hη : η ≠ 0)
    {ω : DualTangent} (hω0 : BdR η ω = 0) : ω = 0 := by
  by_contra hω_ne
  have hspan_top : Submodule.span E ({ω} : Set DualTangent) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hω_ne, hdim]
  refine hη (hBdR η fun ω' ↦ ?_)
  rcases Submodule.mem_span_singleton.mp (hspan_top.symm ▸ Submodule.mem_top : ω' ∈ _) with ⟨c, rfl⟩
  rw [map_smul, hω0, smul_zero]

/-- Primal Bloch–Kato Selmer vanishing when `dim_E Sel_{p-rel} ≤ 1` and `exp*(loc vp z) ≠ 0`. -/
theorem blochKato_eq_bot_of_finrank_pRelaxed_le_one (loc : ∀ v : V, Hglob →ₗ[E] Hloc v)
    (F : BlochKatoLocalFamily E V vp Hloc Hinert TangentCotangent)
    [FiniteDimensional E (selmerModule loc (pRelaxedBlochKatoStructure F))]
    (hrk : Module.finrank E (selmerModule loc (pRelaxedBlochKatoStructure F)) ≤ 1)
    {z : Hglob} (hz : z ∈ selmerModule loc (pRelaxedBlochKatoStructure F))
    (hz_ne : F.dualExpMap (loc vp z) ≠ 0) :
    selmerModule loc (blochKatoSelmerStructure F) = ⊥ ∧
      selmerModule loc (blochKatoSelmerStructure F) =
        selmerModule loc (pStrictBlochKatoStructure F) ∧
      FiniteDimensional E (selmerModule loc (blochKatoSelmerStructure F)) ∧
      Module.finrank E (selmerModule loc (blochKatoSelmerStructure F)) = 0 := by
  let zSub : selmerModule loc (pRelaxedBlochKatoStructure F) := ⟨z, hz⟩
  have hzSub_ne : zSub ≠ 0 := fun h0 ↦ hz_ne (by
    have hz0 : z = 0 := congrArg Subtype.val h0
    rw [hz0, map_zero, map_zero])
  have hspan_top :
      Submodule.span E ({zSub} : Set (selmerModule loc (pRelaxedBlochKatoStructure F))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := finrank_span_singleton (K := E) hzSub_ne
    have hge : 1 ≤ Module.finrank E (selmerModule loc (pRelaxedBlochKatoStructure F)) :=
      h1 ▸ Submodule.finrank_le _
    omega
  have hbk_bot : selmerModule loc (blochKatoSelmerStructure F) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [mem_blochKato_iff_pRelaxed_and_dualExp_eq_zero] at hx
    rcases Submodule.mem_span_singleton.mp
        (hspan_top.symm ▸ Submodule.mem_top : (⟨x, hx.1⟩ : selmerModule loc _) ∈ _) with ⟨c, hc⟩
    have hval : x = c • z := (congrArg Subtype.val hc).symm
    have hcz : c • F.dualExpMap (loc vp z) = 0 := by
      rw [← map_smul, ← map_smul, ← hval]
      exact hx.2
    rcases smul_eq_zero.mp hcz with rfl | hfalse
    · exact (hval.trans (zero_smul E z)).symm ▸ Submodule.zero_mem ⊥
    · exact False.elim (hz_ne hfalse)
  have hstr_bot : selmerModule loc (pStrictBlochKatoStructure F) = ⊥ :=
    le_bot_iff.mp ((selmerModule_pStrict_le_blochKato loc F).trans hbk_bot.le)
  have hfin : FiniteDimensional E (selmerModule loc (blochKatoSelmerStructure F)) := by
    rw [hbk_bot]
    infer_instance
  exact ⟨hbk_bot, hbk_bot.trans hstr_bot.symm, hfin, hbk_bot.symm ▸ finrank_bot E Hglob⟩

section DualCollapse

variable (B : ∀ v : V, Hloc v →ₗ[E] HlocDual v →ₗ[E] D)
  (loc : ∀ v : V, Hglob →ₗ[E] Hloc v) (locDual : ∀ v : V, HglobDual →ₗ[E] HlocDual v)
  (F : BlochKatoLocalFamily E V vp Hloc Hinert TangentCotangent)
  (G : BlochKatoDualLocalFamily E V vp HlocDual HinertDual DualTangent)
  (BdR : TangentCotangent →ₗ[E] DualTangent →ₗ[E] D)

/-- Kato's local vanishing at `vp` from `F.dualExpMap (loc vp z) ≠ 0` (Kato 2004, Theorem 14.2(1)).
-/
theorem locDual_at_p_eq_zero_of_dualExp_ne_zero [FiniteDimensional E DualTangent]
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (htame : ∀ v : V, v ≠ vp → G.unramifiedSub v ≤ (F.unramifiedSub v).orthogonalBilin (B v))
    (hadj : ∀ (x : Hloc vp) (ω : DualTangent), B vp x (G.bkExpMap ω) = BdR (F.dualExpMap x) ω)
    (hsurj : G.dualFinSub ≤ LinearMap.range G.bkExpMap) (hBdR : BdR.SeparatingLeft)
    (hdim : Module.finrank E DualTangent = 1)
    {z : Hglob} (hz : z ∈ selmerModule loc (pRelaxedBlochKatoStructure F))
    (hz_ne : F.dualExpMap (loc vp z) ≠ 0)
    {s : HglobDual} (hs : s ∈ selmerModule locDual (blochKatoDualStructure G)) :
    locDual vp s = 0 := by
  rcases hsurj (blochKatoDualStructure_localCond_at_p G ▸ mem_selmerModule_iff.mp hs vp) with
    ⟨ω, hω⟩
  have hbdR0 : BdR (F.dualExpMap (loc vp z)) ω = 0 :=
    deRhamPairing_dualExp_eq_zero_of_pRelaxed B loc locDual F G BdR hrec htame hadj hz hs hω
  rw [← hω, dualTangent_eq_zero_of_bdR_eq_zero hdim BdR hBdR hz_ne hbdR0, map_zero]

/-- Rational dual Bloch–Kato reduction: `exp*(loc vp z) ≠ 0` gives `Sel*_f = Sel*_{p-str}`. -/
theorem blochKatoDual_eq_pStrictDual_of_dualExp_ne_zero [FiniteDimensional E DualTangent]
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (htame : ∀ v : V, v ≠ vp → G.unramifiedSub v ≤ (F.unramifiedSub v).orthogonalBilin (B v))
    (hadj : ∀ (x : Hloc vp) (ω : DualTangent), B vp x (G.bkExpMap ω) = BdR (F.dualExpMap x) ω)
    (hsurj : G.dualFinSub ≤ LinearMap.range G.bkExpMap) (hBdR : BdR.SeparatingLeft)
    (hdim : Module.finrank E DualTangent = 1)
    {z : Hglob} (hz : z ∈ selmerModule loc (pRelaxedBlochKatoStructure F))
    (hz_ne : F.dualExpMap (loc vp z) ≠ 0) :
    selmerModule locDual (blochKatoDualStructure G) =
      selmerModule locDual (pStrictDualStructure G) :=
  le_antisymm (fun _ hs ↦ (mem_pStrictDual_iff G locDual).mpr ⟨hs,
    locDual_at_p_eq_zero_of_dualExp_ne_zero B loc locDual F G BdR hrec htame hadj hsurj hBdR hdim
      hz hz_ne hs⟩)
    (pStrictDualStructure_eq_strictify G ▸
      selmerModule_strictify_le locDual (blochKatoDualStructure G) {vp})

/-- Vanishing of `Sel*_f` (`finrank = 0`) when `Sel*_{p-str} = ⊥` and `exp*(loc vp z) ≠ 0`. -/
theorem blochKatoDual_eq_bot_of_dualExp_ne_zero [FiniteDimensional E DualTangent]
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (htame : ∀ v : V, v ≠ vp → G.unramifiedSub v ≤ (F.unramifiedSub v).orthogonalBilin (B v))
    (hadj : ∀ (x : Hloc vp) (ω : DualTangent), B vp x (G.bkExpMap ω) = BdR (F.dualExpMap x) ω)
    (hsurj : G.dualFinSub ≤ LinearMap.range G.bkExpMap) (hBdR : BdR.SeparatingLeft)
    (hdim : Module.finrank E DualTangent = 1)
    {z : Hglob} (hz : z ∈ selmerModule loc (pRelaxedBlochKatoStructure F))
    (hz_ne : F.dualExpMap (loc vp z) ≠ 0)
    (hstr : selmerModule locDual (pStrictDualStructure G) = ⊥) :
    selmerModule locDual (blochKatoDualStructure G) = ⊥ ∧
      FiniteDimensional E (selmerModule locDual (blochKatoDualStructure G)) ∧
      Module.finrank E (selmerModule locDual (blochKatoDualStructure G)) = 0 := by
  have hbot : selmerModule locDual (blochKatoDualStructure G) = ⊥ :=
    (blochKatoDual_eq_pStrictDual_of_dualExp_ne_zero B loc locDual F G BdR hrec htame hadj hsurj
      hBdR hdim hz hz_ne).trans hstr
  have hfin : FiniteDimensional E (selmerModule locDual (blochKatoDualStructure G)) := by
    rw [hbot]
    infer_instance
  exact ⟨hbot, hfin, hbot.symm ▸ finrank_bot E HglobDual⟩

/-- Combined Kato Rational Bloch–Kato Selmer Collapse Theorem (Kato 2004, Theorem 14.2(1)). -/
theorem blochKato_and_dual_collapse_of_dualExp_ne_zero [FiniteDimensional E DualTangent]
    [FiniteDimensional E (selmerModule loc (pRelaxedBlochKatoStructure F))]
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (htame : ∀ v : V, v ≠ vp → G.unramifiedSub v ≤ (F.unramifiedSub v).orthogonalBilin (B v))
    (hadj : ∀ (x : Hloc vp) (ω : DualTangent), B vp x (G.bkExpMap ω) = BdR (F.dualExpMap x) ω)
    (hsurj : G.dualFinSub ≤ LinearMap.range G.bkExpMap) (hBdR : BdR.SeparatingLeft)
    (hdim : Module.finrank E DualTangent = 1)
    (hrk : Module.finrank E (selmerModule loc (pRelaxedBlochKatoStructure F)) ≤ 1)
    (hstr : selmerModule locDual (pStrictDualStructure G) = ⊥)
    {z : Hglob} (hz : z ∈ selmerModule loc (pRelaxedBlochKatoStructure F))
    (hz_ne : F.dualExpMap (loc vp z) ≠ 0) :
    selmerModule locDual (blochKatoDualStructure G) = ⊥ ∧
      FiniteDimensional E (selmerModule locDual (blochKatoDualStructure G)) ∧
      Module.finrank E (selmerModule locDual (blochKatoDualStructure G)) = 0 ∧
      selmerModule loc (blochKatoSelmerStructure F) = ⊥ ∧
      selmerModule loc (blochKatoSelmerStructure F) =
        selmerModule loc (pStrictBlochKatoStructure F) ∧
      FiniteDimensional E (selmerModule loc (blochKatoSelmerStructure F)) ∧
      Module.finrank E (selmerModule loc (blochKatoSelmerStructure F)) = 0 := by
  have hdual := blochKatoDual_eq_bot_of_dualExp_ne_zero B loc locDual F G BdR hrec htame hadj hsurj
    hBdR hdim hz hz_ne hstr
  have hprim := blochKato_eq_bot_of_finrank_pRelaxed_le_one loc F hrk hz hz_ne
  exact ⟨hdual.1, hdual.2.1, hdual.2.2, hprim.1, hprim.2.1, hprim.2.2.1, hprim.2.2.2⟩

end DualCollapse

/-- Self-dual central-critical Bloch–Kato Selmer collapse (`F*_BK = F_BK`, `locDual = loc`). -/
theorem selfDual_blochKato_collapse_of_dualExp_ne_zero {Hinert₂ : V → Type*}
    [∀ v, AddCommGroup (Hinert₂ v)] [∀ v, Module E (Hinert₂ v)] [FiniteDimensional E DualTangent]
    (B : ∀ v : V, Hloc v →ₗ[E] Hloc v →ₗ[E] D) (loc : ∀ v : V, Hglob →ₗ[E] Hloc v)
    (F : BlochKatoLocalFamily E V vp Hloc Hinert TangentCotangent)
    (G : BlochKatoDualLocalFamily E V vp Hloc Hinert₂ DualTangent)
    (BdR : TangentCotangent →ₗ[E] DualTangent →ₗ[E] D)
    (hself : blochKatoDualStructure G = blochKatoSelmerStructure F)
    (hrec : SatisfiesGlobalReciprocity B loc loc)
    (htame : ∀ v : V, v ≠ vp → G.unramifiedSub v ≤ (F.unramifiedSub v).orthogonalBilin (B v))
    (hadj : ∀ (x : Hloc vp) (ω : DualTangent), B vp x (G.bkExpMap ω) = BdR (F.dualExpMap x) ω)
    (hdim : Module.finrank E DualTangent = 1) (hsurj : G.dualFinSub ≤ LinearMap.range G.bkExpMap)
    (hBdR : BdR.SeparatingLeft) {z : Hglob}
    (hz : z ∈ selmerModule loc (pRelaxedBlochKatoStructure F))
    (hz_ne : F.dualExpMap (loc vp z) ≠ 0) :
    selmerModule loc (blochKatoSelmerStructure F) =
        selmerModule loc (pStrictBlochKatoStructure F) ∧
      (selmerModule loc (pStrictBlochKatoStructure F) = ⊥ →
        selmerModule loc (blochKatoSelmerStructure F) = ⊥ ∧
          FiniteDimensional E (selmerModule loc (blochKatoSelmerStructure F)) ∧
          Module.finrank E (selmerModule loc (blochKatoSelmerStructure F)) = 0) := by
  have hpstr_eq : pStrictDualStructure G = pStrictBlochKatoStructure F := by
    rw [pStrictDualStructure_eq_strictify, hself, pStrictBlochKatoStructure_eq_strictify]
  have heq : selmerModule loc (blochKatoSelmerStructure F) =
      selmerModule loc (pStrictBlochKatoStructure F) := hself ▸ hpstr_eq ▸
    blochKatoDual_eq_pStrictDual_of_dualExp_ne_zero B loc loc F G BdR hrec htame hadj hsurj hBdR
      hdim hz hz_ne
  refine ⟨heq, fun hbot ↦ ?_⟩
  have hbk_bot : selmerModule loc (blochKatoSelmerStructure F) = ⊥ := heq.trans hbot
  have hfin : FiniteDimensional E (selmerModule loc (blochKatoSelmerStructure F)) := by
    rw [hbk_bot]
    infer_instance
  exact ⟨hbk_bot, hfin, hbk_bot.symm ▸ finrank_bot E Hglob⟩

end FieldCollapse

/-! ### Section 3: Integral Index Annihilation and One-Sided Iwasawa Polynomial Divisibility -/

section IntegralAnnihilation

variable {R V Hglob HglobDual D TangentCotangent DualTangent : Type*}
  {vp : V} {Hloc Hinert HlocDual HinertDual : V → Type*} [CommRing R]
  [AddCommGroup Hglob] [Module R Hglob] [AddCommGroup HglobDual] [Module R HglobDual]
  [AddCommGroup D] [Module R D] [AddCommGroup TangentCotangent] [Module R TangentCotangent]
  [AddCommGroup DualTangent] [Module R DualTangent]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
  [∀ v, AddCommGroup (Hinert v)] [∀ v, Module R (Hinert v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module R (HlocDual v)]
  [∀ v, AddCommGroup (HinertDual v)] [∀ v, Module R (HinertDual v)]

section TamagawaLocalAnnihilation

variable (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
  (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
  (F : BlochKatoLocalFamily R V vp Hloc Hinert TangentCotangent)
  (G : BlochKatoDualLocalFamily R V vp HlocDual HinertDual DualTangent)

/-- Away-from-`p` Tamagawa local vanishing under `∏ w ∈ S, c w`. -/
theorem tamagawa_tame_localPairing_eq_zero (S : Finset V) (c : V → R)
    (hgood : ∀ v : V, v ≠ vp → v ∉ S →
      G.unramifiedSub v ≤ (F.unramifiedSub v).orthogonalBilin (B v))
    (hbad : ∀ v ∈ S, ∀ y ∈ G.unramifiedSub v, c v • y ∈ (F.unramifiedSub v).orthogonalBilin (B v))
    {z : Hglob} (hz : z ∈ selmerModule loc (pRelaxedBlochKatoStructure F))
    {s : HglobDual} (hs : s ∈ selmerModule locDual (blochKatoDualStructure G))
    {v : V} (hv : v ≠ vp) : B v (loc v z) (locDual v ((∏ w ∈ S, c w) • s)) = 0 := by
  classical
  have hz_ur : loc v z ∈ F.unramifiedSub v := (mem_pRelaxedBlochKato_iff loc F).mp hz v hv
  have hs_ur : locDual v s ∈ G.unramifiedSub v :=
    blochKatoDualStructure_localCond_of_ne G hv ▸ mem_selmerModule_iff.mp hs v
  by_cases hvS : v ∈ S
  · rw [← Finset.mul_prod_erase S c hvS, mul_comm (c v), mul_smul, map_smul, map_smul]
    have hcv := hbad v hvS (locDual v s) hs_ur (loc v z) hz_ur
    rw [map_smul (locDual v), hcv, smul_zero]
  · rw [map_smul, map_smul, hgood v hv hvS hs_ur (loc v z) hz_ur, smul_zero]

/-- Under global reciprocity, `∏ w ∈ S, c w` annihilates `B vp (loc vp z) (locDual vp s)`. -/
theorem tamagawa_localPairing_at_p_eq_zero (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (S : Finset V) (c : V → R)
    (hgood : ∀ v : V, v ≠ vp → v ∉ S →
      G.unramifiedSub v ≤ (F.unramifiedSub v).orthogonalBilin (B v))
    (hbad : ∀ v ∈ S, ∀ y ∈ G.unramifiedSub v, c v • y ∈ (F.unramifiedSub v).orthogonalBilin (B v))
    {z : Hglob} (hz : z ∈ selmerModule loc (pRelaxedBlochKatoStructure F))
    {s : HglobDual} (hs : s ∈ selmerModule locDual (blochKatoDualStructure G)) :
    (∏ w ∈ S, c w) • B vp (loc vp z) (locDual vp s) = 0 := by
  let cS : R := ∏ w ∈ S, c w
  have hsingle : (∑ᶠ v : V, B v (loc v z) (locDual v (cS • s))) =
      B vp (loc vp z) (locDual vp (cS • s)) :=
    finsum_eq_single (fun v : V ↦ B v (loc v z) (locDual v (cS • s))) vp
      (fun v hv ↦ tamagawa_tame_localPairing_eq_zero B loc locDual F G S c hgood hbad hz hs hv)
  have hsum0 : B vp (loc vp z) (locDual vp (cS • s)) = 0 := by
    rw [← hsingle, hrec.finsum_eq_zero z (cS • s)]
  rwa [map_smul, map_smul] at hsum0

/-- Integral `L`-value and Tamagawa local annihilation theorem (Kato 2004, Theorem 14.2(2)). -/
theorem integral_tamagawa_annihilates_locDual_at_p
    (BdR : TangentCotangent →ₗ[R] DualTangent →ₗ[R] D)
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (hadj : ∀ (x : Hloc vp) (ω : DualTangent), B vp x (G.bkExpMap ω) = BdR (F.dualExpMap x) ω)
    (η₀ : TangentCotangent) (hη₀ : Function.Injective (BdR η₀))
    (S : Finset V) (c : V → R) (cp L_val : R)
    (hgood : ∀ v : V, v ≠ vp → v ∉ S →
      G.unramifiedSub v ≤ (F.unramifiedSub v).orthogonalBilin (B v))
    (hbad : ∀ v ∈ S, ∀ y ∈ G.unramifiedSub v, c v • y ∈ (F.unramifiedSub v).orthogonalBilin (B v))
    (hcp : ∀ u ∈ G.dualFinSub, cp • u ∈ LinearMap.range G.bkExpMap)
    {z : Hglob} (hz : z ∈ selmerModule loc (pRelaxedBlochKatoStructure F))
    (hz_lval : F.dualExpMap (loc vp z) = L_val • η₀)
    {s : HglobDual} (hs : s ∈ selmerModule locDual (blochKatoDualStructure G)) :
    (L_val * cp * ∏ w ∈ S, c w) • locDual vp s = 0 := by
  let cS : R := ∏ w ∈ S, c w
  have hs_fin : locDual vp s ∈ G.dualFinSub :=
    blochKatoDualStructure_localCond_at_p G ▸ mem_selmerModule_iff.mp hs vp
  rcases hcp (locDual vp s) hs_fin with ⟨ω, hω⟩
  have hp0 := tamagawa_localPairing_at_p_eq_zero B loc locDual F G hrec S c hgood hbad hz hs
  have hbdR_zero : BdR η₀ ((L_val * cS) • ω) = 0 := by
    calc
      BdR η₀ ((L_val * cS) • ω) = cS • (L_val • BdR η₀ ω) := by
        rw [map_smul, mul_comm L_val cS, mul_smul]
      _ = cS • BdR (F.dualExpMap (loc vp z)) ω := by rw [hz_lval, LinearMap.map_smul₂]
      _ = cp • (cS • B vp (loc vp z) (locDual vp s)) := by rw [← hadj, hω, map_smul, smul_comm]
      _ = 0 := by rw [hp0, smul_zero]
  have hexp0 : G.bkExpMap ((L_val * cS) • ω) = 0 := by
    rw [hη₀ (hbdR_zero.trans (map_zero (BdR η₀)).symm), map_zero]
  rw [map_smul, hω, smul_smul] at hexp0
  have hmul : L_val * cp * cS = L_val * cS * cp := by ring
  exact hmul ▸ hexp0

/-- Unramified / surjective specialization (`S = ∅`, `cp = 1`): `L_val • locDual vp s = 0`. -/
theorem integral_lval_annihilates_locDual_at_p (BdR : TangentCotangent →ₗ[R] DualTangent →ₗ[R] D)
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (htame : ∀ v : V, v ≠ vp → G.unramifiedSub v ≤ (F.unramifiedSub v).orthogonalBilin (B v))
    (hadj : ∀ (x : Hloc vp) (ω : DualTangent), B vp x (G.bkExpMap ω) = BdR (F.dualExpMap x) ω)
    (η₀ : TangentCotangent) (hη₀ : Function.Injective (BdR η₀))
    (hsurj : G.dualFinSub ≤ LinearMap.range G.bkExpMap) (L_val : R)
    {z : Hglob} (hz : z ∈ selmerModule loc (pRelaxedBlochKatoStructure F))
    (hz_lval : F.dualExpMap (loc vp z) = L_val • η₀)
    {s : HglobDual} (hs : s ∈ selmerModule locDual (blochKatoDualStructure G)) :
    L_val • locDual vp s = 0 := by
  simpa using integral_tamagawa_annihilates_locDual_at_p B loc locDual F G BdR hrec hadj η₀ hη₀
    (∅ : Finset V) (fun _ ↦ (1 : R)) (1 : R) L_val (fun v hv _ ↦ htame v hv)
    (fun _ hv ↦ False.elim (Finset.notMem_empty _ hv))
    (fun u hu ↦ by
      rw [one_smul]
      exact hsurj hu) hz hz_lval hs

/-- Ideal inclusion `Ideal.span {L_val} ≤ (Submodule.map (locDual vp) Sel*_f).annihilator`. -/
theorem span_lval_le_annihilator_locDual_selmer (BdR : TangentCotangent →ₗ[R] DualTangent →ₗ[R] D)
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (htame : ∀ v : V, v ≠ vp → G.unramifiedSub v ≤ (F.unramifiedSub v).orthogonalBilin (B v))
    (hadj : ∀ (x : Hloc vp) (ω : DualTangent), B vp x (G.bkExpMap ω) = BdR (F.dualExpMap x) ω)
    (η₀ : TangentCotangent) (hη₀ : Function.Injective (BdR η₀))
    (hsurj : G.dualFinSub ≤ LinearMap.range G.bkExpMap) (L_val : R)
    {z : Hglob} (hz : z ∈ selmerModule loc (pRelaxedBlochKatoStructure F))
    (hz_lval : F.dualExpMap (loc vp z) = L_val • η₀) :
    Ideal.span ({L_val} : Set R) ≤ (Submodule.map (locDual vp)
      (selmerModule locDual (blochKatoDualStructure G))).annihilator := by
  rw [Ideal.span_singleton_le_iff_mem, Submodule.mem_annihilator]
  rintro _ ⟨s, hs, rfl⟩
  exact integral_lval_annihilates_locDual_at_p B loc locDual F G BdR hrec htame hadj η₀ hη₀ hsurj
    L_val hz hz_lval hs

end TamagawaLocalAnnihilation

/-- Exact annihilator product theorem: `(ann_p * ann_strict) • s = 0` on `Sel*_f`. -/
theorem annihilator_product_smul_blochKatoDual_eq_zero
    (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (G : BlochKatoDualLocalFamily R V vp HlocDual HinertDual DualTangent) {ann_p ann_strict : R}
    (hp : ∀ s ∈ selmerModule locDual (blochKatoDualStructure G), ann_p • locDual vp s = 0)
    (hstr : ∀ t ∈ selmerModule locDual (pStrictDualStructure G), ann_strict • t = 0)
    {s : HglobDual} (hs : s ∈ selmerModule locDual (blochKatoDualStructure G)) :
    (ann_p * ann_strict) • s = 0 := by
  rw [mul_comm, mul_smul]
  exact hstr (ann_p • s) ((mem_pStrictDual_iff G locDual).mpr
    ⟨Submodule.smul_mem _ ann_p hs, (map_smul (locDual vp) ann_p s).trans (hp s hs)⟩)

/-- Membership form of the exact annihilator product theorem. -/
theorem mul_mem_annihilator_blochKatoDual (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (G : BlochKatoDualLocalFamily R V vp HlocDual HinertDual DualTangent) {ann_p ann_strict : R}
    (hp : ann_p ∈
      (Submodule.map (locDual vp) (selmerModule locDual (blochKatoDualStructure G))).annihilator)
    (hstr : ann_strict ∈ (selmerModule locDual (pStrictDualStructure G)).annihilator) :
    ann_p * ann_strict ∈ (selmerModule locDual (blochKatoDualStructure G)).annihilator :=
  Submodule.mem_annihilator.mpr fun _ hs ↦ annihilator_product_smul_blochKatoDual_eq_zero locDual G
    (fun s' hs' ↦ Submodule.mem_annihilator.mp hp (locDual vp s') ⟨s', hs', rfl⟩)
    (fun t ht ↦ Submodule.mem_annihilator.mp hstr t ht) hs

end IntegralAnnihilation

section IwasawaPolynomialDivisibility

variable {E V Hglob HglobDual D TangentCotangent DualTangent : Type*}
  {vp : V} {Hloc Hinert HlocDual HinertDual : V → Type*} [Field E]
  [AddCommGroup Hglob] [Module (Polynomial E) Hglob]
  [AddCommGroup HglobDual] [Module (Polynomial E) HglobDual]
  [AddCommGroup D] [Module (Polynomial E) D]
  [AddCommGroup TangentCotangent] [Module (Polynomial E) TangentCotangent]
  [AddCommGroup DualTangent] [Module (Polynomial E) DualTangent]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module (Polynomial E) (Hloc v)]
  [∀ v, AddCommGroup (Hinert v)] [∀ v, Module (Polynomial E) (Hinert v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module (Polynomial E) (HlocDual v)]
  [∀ v, AddCommGroup (HinertDual v)] [∀ v, Module (Polynomial E) (HinertDual v)]
  (B : ∀ v : V, Hloc v →ₗ[Polynomial E] HlocDual v →ₗ[Polynomial E] D)
  (loc : ∀ v : V, Hglob →ₗ[Polynomial E] Hloc v)
  (locDual : ∀ v : V, HglobDual →ₗ[Polynomial E] HlocDual v)
  (F : BlochKatoLocalFamily (Polynomial E) V vp Hloc Hinert TangentCotangent)
  (G : BlochKatoDualLocalFamily (Polynomial E) V vp HlocDual HinertDual DualTangent)
  (BdR : TangentCotangent →ₗ[Polynomial E] DualTangent →ₗ[Polynomial E] D)
  (η₀ : TangentCotangent)

/-- Over `Polynomial E`, `exp*(loc vp z) = f_zeta • η₀` forces `f_zeta • locDual vp s = 0`. -/
theorem iwasawa_zeta_polynomial_annihilates_locDual
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (htame : ∀ v : V, v ≠ vp → G.unramifiedSub v ≤ (F.unramifiedSub v).orthogonalBilin (B v))
    (hadj : ∀ (x : Hloc vp) (ω : DualTangent), B vp x (G.bkExpMap ω) = BdR (F.dualExpMap x) ω)
    (hη₀ : Function.Injective (BdR η₀)) (hsurj : G.dualFinSub ≤ LinearMap.range G.bkExpMap)
    (f_zeta : Polynomial E) {z : Hglob} (hz : z ∈ selmerModule loc (pRelaxedBlochKatoStructure F))
    (hz_f : F.dualExpMap (loc vp z) = f_zeta • η₀)
    {s : HglobDual} (hs : s ∈ selmerModule locDual (blochKatoDualStructure G)) :
    f_zeta • locDual vp s = 0 :=
  integral_lval_annihilates_locDual_at_p B loc locDual F G BdR hrec htame hadj η₀ hη₀ hsurj f_zeta
    hz hz_f hs

/-- One-sided PID generator divisibility over `Polynomial E` (Kato 2004, Theorem 12.5(4)). -/
theorem iwasawa_pid_generator_dvd_zeta_polynomial
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (htame : ∀ v : V, v ≠ vp → G.unramifiedSub v ≤ (F.unramifiedSub v).orthogonalBilin (B v))
    (hadj : ∀ (x : Hloc vp) (ω : DualTangent), B vp x (G.bkExpMap ω) = BdR (F.dualExpMap x) ω)
    (hη₀ : Function.Injective (BdR η₀)) (hsurj : G.dualFinSub ≤ LinearMap.range G.bkExpMap)
    {f_zeta g_loc : Polynomial E} (hf_ne : f_zeta ≠ 0)
    {z : Hglob} (hz : z ∈ selmerModule loc (pRelaxedBlochKatoStructure F))
    (hz_f : F.dualExpMap (loc vp z) = f_zeta • η₀)
    (hg_span : Ideal.span ({g_loc} : Set (Polynomial E)) =
      (Submodule.map (locDual vp) (selmerModule locDual (blochKatoDualStructure G))).annihilator) :
    g_loc ≠ 0 ∧ g_loc ∣ f_zeta := by
  have hle := span_lval_le_annihilator_locDual_selmer B loc locDual F G BdR hrec htame hadj η₀ hη₀
    hsurj f_zeta hz hz_f
  rw [← hg_span, Ideal.span_singleton_le_span_singleton] at hle
  exact ⟨fun hg0 ↦ hf_ne (zero_dvd_iff.mp (hg0 ▸ hle)), hle⟩

/-- Unconditional PID generator existence and divisibility over `Polynomial E`. -/
theorem exists_iwasawa_pid_generator_dvd_zeta_polynomial
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (htame : ∀ v : V, v ≠ vp → G.unramifiedSub v ≤ (F.unramifiedSub v).orthogonalBilin (B v))
    (hadj : ∀ (x : Hloc vp) (ω : DualTangent), B vp x (G.bkExpMap ω) = BdR (F.dualExpMap x) ω)
    (hη₀ : Function.Injective (BdR η₀)) (hsurj : G.dualFinSub ≤ LinearMap.range G.bkExpMap)
    {f_zeta : Polynomial E} (hf_ne : f_zeta ≠ 0)
    {z : Hglob} (hz : z ∈ selmerModule loc (pRelaxedBlochKatoStructure F))
    (hz_f : F.dualExpMap (loc vp z) = f_zeta • η₀) :
    ∃ g_loc : Polynomial E,
      Ideal.span ({g_loc} : Set (Polynomial E)) = (Submodule.map (locDual vp)
        (selmerModule locDual (blochKatoDualStructure G))).annihilator ∧
        g_loc ≠ 0 ∧ g_loc ∣ f_zeta := by
  let I :=
    (Submodule.map (locDual vp) (selmerModule locDual (blochKatoDualStructure G))).annihilator
  have hspan : Ideal.span ({Submodule.IsPrincipal.generator I} : Set (Polynomial E)) = I :=
    Ideal.span_singleton_generator I
  have hdvd := iwasawa_pid_generator_dvd_zeta_polynomial B loc locDual F G BdR η₀ hrec htame hadj
    hη₀ hsurj hf_ne hz hz_f hspan
  exact ⟨Submodule.IsPrincipal.generator I, hspan, hdvd.1, hdvd.2⟩

/-- Cyclic characteristic-factor divisibility `g_char ∣ f_zeta` over `Polynomial E`. -/
theorem iwasawa_cyclic_char_dvd_zeta_polynomial
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (htame : ∀ v : V, v ≠ vp → G.unramifiedSub v ≤ (F.unramifiedSub v).orthogonalBilin (B v))
    (hadj : ∀ (x : Hloc vp) (ω : DualTangent), B vp x (G.bkExpMap ω) = BdR (F.dualExpMap x) ω)
    (hη₀ : Function.Injective (BdR η₀)) (hsurj : G.dualFinSub ≤ LinearMap.range G.bkExpMap)
    (f_zeta g_char : Polynomial E)
    {z : Hglob} (hz : z ∈ selmerModule loc (pRelaxedBlochKatoStructure F))
    (hz_f : F.dualExpMap (loc vp z) = f_zeta • η₀)
    {s : HglobDual} (hs : s ∈ selmerModule locDual (blochKatoDualStructure G))
    (hcyc : ∀ P : Polynomial E, P • locDual vp s = 0 → g_char ∣ P) : g_char ∣ f_zeta :=
  hcyc f_zeta (iwasawa_zeta_polynomial_annihilates_locDual B loc locDual F G BdR η₀ hrec htame hadj
    hη₀ hsurj f_zeta hz hz_f hs)

/-- Pairwise-coprime elementary module product divisibility `∏ i ∈ I, g i ∣ f_zeta` over
`Polynomial E`. -/
theorem iwasawa_coprime_elementary_prod_dvd_zeta_polynomial {ι : Type*}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (htame : ∀ v : V, v ≠ vp → G.unramifiedSub v ≤ (F.unramifiedSub v).orthogonalBilin (B v))
    (hadj : ∀ (x : Hloc vp) (ω : DualTangent), B vp x (G.bkExpMap ω) = BdR (F.dualExpMap x) ω)
    (hη₀ : Function.Injective (BdR η₀)) (hsurj : G.dualFinSub ≤ LinearMap.range G.bkExpMap)
    (f_zeta : Polynomial E) {z : Hglob} (hz : z ∈ selmerModule loc (pRelaxedBlochKatoStructure F))
    (hz_f : F.dualExpMap (loc vp z) = f_zeta • η₀)
    (I : Finset ι) (g : ι → Polynomial E) (s : ι → HglobDual)
    (hcop : (I : Set ι).Pairwise fun i j ↦ IsCoprime (g i) (g j))
    (hs_mem : ∀ i ∈ I, s i ∈ selmerModule locDual (blochKatoDualStructure G))
    (hcyc : ∀ i ∈ I, ∀ P : Polynomial E, P • locDual vp (s i) = 0 → g i ∣ P) :
    (∏ i ∈ I, g i) ∣ f_zeta :=
  Finset.prod_dvd_of_coprime hcop fun i hi ↦
    iwasawa_cyclic_char_dvd_zeta_polynomial B loc locDual F G BdR η₀ hrec htame hadj hη₀ hsurj
      f_zeta (g i) hz hz_f (hs_mem i hi) (hcyc i hi)

/-- Global Selmer PID generator divisibility `g_Sel ≠ 0 ∧ g_Sel ∣ f_zeta * g_strict`. -/
theorem iwasawa_global_pid_generator_dvd_mul_strict
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (htame : ∀ v : V, v ≠ vp → G.unramifiedSub v ≤ (F.unramifiedSub v).orthogonalBilin (B v))
    (hadj : ∀ (x : Hloc vp) (ω : DualTangent), B vp x (G.bkExpMap ω) = BdR (F.dualExpMap x) ω)
    (hη₀ : Function.Injective (BdR η₀)) (hsurj : G.dualFinSub ≤ LinearMap.range G.bkExpMap)
    {f_zeta g_strict g_Sel : Polynomial E} (hf_ne : f_zeta ≠ 0) (hg_str_ne : g_strict ≠ 0)
    (hstr : g_strict ∈ (selmerModule locDual (pStrictDualStructure G)).annihilator)
    {z : Hglob} (hz : z ∈ selmerModule loc (pRelaxedBlochKatoStructure F))
    (hz_f : F.dualExpMap (loc vp z) = f_zeta • η₀)
    (hg_span : Ideal.span ({g_Sel} : Set (Polynomial E)) =
      (selmerModule locDual (blochKatoDualStructure G)).annihilator) :
    g_Sel ≠ 0 ∧ g_Sel ∣ f_zeta * g_strict := by
  have hp_mem := (Ideal.span_singleton_le_iff_mem _).mp
    (span_lval_le_annihilator_locDual_selmer B loc locDual F G BdR hrec htame hadj η₀ hη₀ hsurj
      f_zeta hz hz_f)
  have hmul_mem := mul_mem_annihilator_blochKatoDual locDual G hp_mem hstr
  rw [← hg_span, Ideal.mem_span_singleton] at hmul_mem
  exact ⟨fun hg0 ↦ mul_ne_zero hf_ne hg_str_ne (zero_dvd_iff.mp (hg0 ▸ hmul_mem)), hmul_mem⟩

end IwasawaPolynomialDivisibility

/-! ### Section 4: Concrete Arithmetic Realizations and Rank-One BSD Sharpness -/

section ConcreteRealizationsAndSharpness

/-- Standard symmetric hyperbolic `ℚ`-bilinear form `H((x₁, x₂), (y₁, y₂)) = x₁ y₂ + x₂ y₁`. -/
def ratHyperbolicForm : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  ((LinearMap.lsmul ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ)).compl₂ (LinearMap.snd ℚ ℚ ℚ) +
    ((LinearMap.lsmul ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ)).compl₂ (LinearMap.fst ℚ ℚ ℚ)

/-- Explicit coordinate formula for `ratHyperbolicForm`. -/
theorem ratHyperbolicForm_apply (x y : ℚ × ℚ) : ratHyperbolicForm x y = x.1 * y.2 + x.2 * y.1 := rfl

/-- Signed hyperbolic Tate pairing family on `Bool`: `+H` at `true` and `-H` at `false`. -/
def ratSignedHyperbolicPairing (b : Bool) : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  if b then ratHyperbolicForm else -ratHyperbolicForm

/-- Primal hyperbolic `BlochKatoLocalFamily` over `ℚ` on `Bool` anchored at `true`. -/
def ratBlochKatoFamily : BlochKatoLocalFamily ℚ Bool true (fun _ ↦ ℚ × ℚ) (fun _ ↦ ℚ) ℚ :=
  ⟨fun _ ↦ LinearMap.snd ℚ ℚ ℚ, LinearMap.snd ℚ ℚ ℚ, ⊥, ⊤, bot_le, le_top⟩

/-- Dual hyperbolic `BlochKatoDualLocalFamily` over `ℚ` on `Bool` anchored at `true`. -/
def ratBlochKatoDualFamily : BlochKatoDualLocalFamily ℚ Bool true (fun _ ↦ ℚ × ℚ) (fun _ ↦ ℚ) ℚ :=
  ⟨fun _ ↦ LinearMap.snd ℚ ℚ ℚ, LinearMap.inl ℚ ℚ ℚ, LinearMap.range (LinearMap.inl ℚ ℚ ℚ), le_rfl⟩

private lemma ratSignedHyperbolicPairing_eq_zero_iff (b : Bool) (x y : ℚ × ℚ) :
    ratSignedHyperbolicPairing b x y = 0 ↔ x.1 * y.2 + x.2 * y.1 = 0 := by
  cases b
  · change -(x.1 * y.2 + x.2 * y.1) = 0 ↔ x.1 * y.2 + x.2 * y.1 = 0
    exact neg_eq_zero
  · exact Iff.rfl

private lemma range_inl_eq_ker_snd_rat :
    LinearMap.range (LinearMap.inl ℚ ℚ ℚ) = LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) := by
  ext ⟨a, b⟩
  simp only [LinearMap.mem_range, LinearMap.inl_apply, Prod.mk.injEq, LinearMap.mem_ker,
    LinearMap.snd_apply]
  exact ⟨fun ⟨_, _, hb⟩ ↦ hb.symm, fun hb ↦ ⟨a, rfl, hb.symm⟩⟩

private lemma ker_snd_orthogonal_ratSignedHyperbolic (b : Bool) :
    (LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)).orthogonalBilin (ratSignedHyperbolicPairing b) =
      LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) := by
  ext ⟨y₁, y₂⟩
  rw [Submodule.mem_orthogonalBilin]
  refine ⟨fun hy ↦ ?_, fun hy x hx ↦ ?_⟩
  · simpa [ratSignedHyperbolicPairing_eq_zero_iff] using hy (1, 0) (by simp)
  · have hy₂ : y₂ = 0 := LinearMap.mem_ker.mp hy
    have hx₂ : x.2 = 0 := LinearMap.mem_ker.mp hx
    simp [ratSignedHyperbolicPairing_eq_zero_iff, hx₂, hy₂]

/-- Right-separability of `ratSignedHyperbolicPairing b` at each place `b : Bool`. -/
theorem ratSignedHyperbolicPairing_separatingRight (b : Bool) :
    (ratSignedHyperbolicPairing b).SeparatingRight := by
  rintro ⟨y₁, y₂⟩ hy
  exact Prod.ext (by simpa [ratSignedHyperbolicPairing_eq_zero_iff] using hy (0, 1))
    (by simpa [ratSignedHyperbolicPairing_eq_zero_iff] using hy (1, 0))

private lemma ratBlochKatoDual_eq_primal :
    blochKatoDualStructure ratBlochKatoDualFamily =
      blochKatoSelmerStructure ratBlochKatoFamily := by
  refine LinearSelmerStructure.ext (funext fun b ↦ ?_)
  cases b
  · rw [blochKatoDualStructure_localCond_of_ne _ Bool.false_ne_true,
      blochKatoSelmerStructure_localCond_of_ne _ Bool.false_ne_true]
    rfl
  · rw [blochKatoDualStructure_localCond_at_p, blochKatoSelmerStructure_localCond_at_p]
    exact range_inl_eq_ker_snd_rat

/-- Strict local filtration `{0} = bkExpSub < bkFinSub < bkGeomSub = ℚ × ℚ`, exact `AreDualSelmer`
compatibility, and `IsLagrangian` self-duality of `ratBlochKatoFamily`. -/
theorem ratBlochKatoFamily_strict_filtration :
    ratBlochKatoFamily.bkExpSub < ratBlochKatoFamily.bkFinSub ∧
      ratBlochKatoFamily.bkFinSub < ratBlochKatoFamily.bkGeomSub ∧
      AreDualSelmer ratSignedHyperbolicPairing
        (blochKatoSelmerStructure ratBlochKatoFamily)
        (blochKatoDualStructure ratBlochKatoDualFamily) ∧
      (blochKatoSelmerStructure ratBlochKatoFamily).IsLagrangian ratSignedHyperbolicPairing := by
  have hlt₁ : ratBlochKatoFamily.bkExpSub < ratBlochKatoFamily.bkFinSub := by
    refine lt_of_le_of_ne ratBlochKatoFamily.bkExpSub_le_bkFinSub fun hEq ↦ ?_
    have hmem : ((1 : ℚ), (0 : ℚ)) ∈ ratBlochKatoFamily.bkFinSub := by simp [ratBlochKatoFamily]
    rw [← hEq] at hmem
    change ((1 : ℚ), (0 : ℚ)) ∈ (⊥ : Submodule ℚ (ℚ × ℚ)) at hmem
    exact one_ne_zero (Prod.mk.inj ((Submodule.mem_bot ℚ).mp hmem)).1
  have hlt₂ : ratBlochKatoFamily.bkFinSub < ratBlochKatoFamily.bkGeomSub := by
    refine lt_of_le_of_ne ratBlochKatoFamily.bkFinSub_le_bkGeomSub fun hEq ↦ ?_
    have hmem : ((0 : ℚ), (1 : ℚ)) ∈ ratBlochKatoFamily.bkGeomSub := Submodule.mem_top
    exact one_ne_zero (ratBlochKatoFamily.mem_bkFinSub_iff.mp (hEq ▸ hmem))
  have hdual : AreDualSelmer ratSignedHyperbolicPairing
      (blochKatoSelmerStructure ratBlochKatoFamily)
      (blochKatoDualStructure ratBlochKatoDualFamily) := by
    refine areDualSelmer_blochKato _ _ _ (fun v _ ↦ ker_snd_orthogonal_ratSignedHyperbolic v) ?_
    rw [ratBlochKatoFamily.bkFinSub_eq_ker_dualExpMap]
    change (LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)).orthogonalBilin
      (ratSignedHyperbolicPairing true) = LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
    rw [ker_snd_orthogonal_ratSignedHyperbolic true, range_inl_eq_ker_snd_rat]
  exact ⟨hlt₁, hlt₂, hdual, LinearSelmerStructure.isLagrangian_iff.mpr
    (ratBlochKatoDual_eq_primal.symm.trans (areDualSelmer_iff.mp hdual))⟩

/-- Unconditional concrete producer over `ℚ`: nonvanishing `exp*(loc true z) ≠ 0` collapses both
`Sel_f` and `Sel*_f` to `⊥` (`finrank = 0`). -/
theorem exists_rational_blochKato_collapse_rat : ∃ (loc : Bool → ℚ →ₗ[ℚ] (ℚ × ℚ)) (z : ℚ),
    SatisfiesGlobalReciprocity ratSignedHyperbolicPairing loc loc ∧
      z ∈ selmerModule loc (pRelaxedBlochKatoStructure ratBlochKatoFamily) ∧
      ratBlochKatoFamily.dualExpMap (loc true z) ≠ 0 ∧
      selmerModule loc (blochKatoDualStructure ratBlochKatoDualFamily) = ⊥ ∧
      FiniteDimensional ℚ (selmerModule loc (blochKatoSelmerStructure ratBlochKatoFamily)) ∧
      Module.finrank ℚ (selmerModule loc (blochKatoSelmerStructure ratBlochKatoFamily)) = 0 := by
  let loc : Bool → ℚ →ₗ[ℚ] (ℚ × ℚ) := fun b ↦ if b then LinearMap.inr ℚ ℚ ℚ else LinearMap.inl ℚ ℚ ℚ
  have hrec : SatisfiesGlobalReciprocity ratSignedHyperbolicPairing loc loc := by
    rw [satisfiesGlobalReciprocity_iff]
    refine fun a b ↦ ⟨Set.toFinite _, ?_⟩
    rw [finsum_eq_sum_of_fintype]
    simp [loc, ratSignedHyperbolicPairing, ratHyperbolicForm_apply]
  have hz : (1 : ℚ) ∈ selmerModule loc (pRelaxedBlochKatoStructure ratBlochKatoFamily) := by
    rw [mem_pRelaxedBlochKato_iff]
    rintro (_ | _) hv
    · simp [loc, ratBlochKatoFamily]
    · exact False.elim (hv rfl)
  have hz_ne : ratBlochKatoFamily.dualExpMap (loc true (1 : ℚ)) ≠ 0 := by
    simp [loc, ratBlochKatoFamily]
  have hstr_bot : selmerModule loc (pStrictBlochKatoStructure ratBlochKatoFamily) = ⊥ :=
    eq_bot_iff.mpr fun a ha ↦
      (Submodule.mem_bot ℚ).mpr (Prod.mk.inj ((mem_pStrictBlochKato_iff _ _).mp ha).2).2
  have hcol := selfDual_blochKato_collapse_of_dualExp_ne_zero ratSignedHyperbolicPairing loc
    ratBlochKatoFamily ratBlochKatoDualFamily (LinearMap.lsmul ℚ ℚ) ratBlochKatoDual_eq_primal hrec
    (fun v _ ↦ (ker_snd_orthogonal_ratSignedHyperbolic v).ge)
    (fun x ω ↦ by
      change (x.1 * 0 + x.2 * ω) = x.2 * ω
      ring)
    (Module.finrank_self ℚ) le_rfl (fun η hη ↦ by simpa using hη 1) hz hz_ne
  rcases hcol.2 hstr_bot with ⟨hbk_bot, hfin, hrk0⟩
  exact ⟨loc, 1, hrec, hz, hz_ne, ratBlochKatoDual_eq_primal.symm ▸ hbk_bot, hfin, hrk0⟩

/-- Cyclic quotient `R ⧸ Ideal.span {g}` used as a discrete Pontryagin-style dual Selmer carrier. -/
abbrev torsionQuotient {R : Type*} [CommRing R] (g : R) : Type _ := R ⧸ Ideal.span ({g} : Set R)

/-- Signed scalar-multiplication pairing between `R` and `torsionQuotient g` on `Bool`. -/
def torsionQuotientPairing {R : Type*} [CommRing R] (g : R) (b : Bool) :
    R →ₗ[R] torsionQuotient g →ₗ[R] torsionQuotient g :=
  if b then LinearMap.lsmul R (torsionQuotient g) else -LinearMap.lsmul R (torsionQuotient g)

/-- Global localization on `Bool` multiplying by `r` at `true` and vanishing at `false`. -/
def torsionQuotientLoc {R : Type*} [CommRing R] (r : R) (b : Bool) : R →ₗ[R] R :=
  if b then r • LinearMap.id else 0

/-- Primal `BlochKatoLocalFamily` on `R` with trivial unramified/finite kernels and `exp* = id`. -/
def torsionQuotientPrimalFamily (R : Type*) [CommRing R] :
    BlochKatoLocalFamily R Bool true (fun _ ↦ R) (fun _ ↦ R) R :=
  ⟨fun _ ↦ LinearMap.id, LinearMap.id, ⊥, ⊤, bot_le, le_top⟩

/-- Dual `BlochKatoDualLocalFamily` on `torsionQuotient g` with `exp = id` and `dualFinSub = ⊤`. -/
def torsionQuotientDualFamily {R : Type*} [CommRing R] (g : R) :
    BlochKatoDualLocalFamily R Bool true
      (fun _ ↦ torsionQuotient g) (fun _ ↦ torsionQuotient g) (torsionQuotient g) :=
  ⟨fun _ ↦ 0, LinearMap.id, ⊤, le_top⟩

/-- General torsion-quotient Bloch–Kato producer over any commutative ring `R` when `g ∣ r`. -/
theorem exists_quotient_torsion_blochKato_realization {R : Type*} [CommRing R] {r g : R}
    (hdvd : g ∣ r) : ∃ (z : R) (s : torsionQuotient g),
    SatisfiesGlobalReciprocity (torsionQuotientPairing g) (torsionQuotientLoc r)
        (fun _ ↦ LinearMap.id) ∧
      AreDualSelmer (torsionQuotientPairing g)
        (blochKatoSelmerStructure (torsionQuotientPrimalFamily R))
        (blochKatoDualStructure (torsionQuotientDualFamily g)) ∧
      z ∈ selmerModule (torsionQuotientLoc r)
        (pRelaxedBlochKatoStructure (torsionQuotientPrimalFamily R)) ∧
      (torsionQuotientPrimalFamily R).dualExpMap (torsionQuotientLoc r true z) = r • (1 : R) ∧
      s ∈ selmerModule (fun _ ↦ LinearMap.id)
        (blochKatoDualStructure (torsionQuotientDualFamily g)) ∧
      (∀ a : R, a • s = 0 ↔ g ∣ a) ∧ r • s = 0 := by
  let s : torsionQuotient g := Ideal.Quotient.mk (Ideal.span ({g} : Set R)) 1
  have hr_smul : ∀ y : torsionQuotient g, r • y = 0 := fun y ↦
    Submodule.Quotient.induction_on _ y fun k ↦ by
      change Ideal.Quotient.mk (Ideal.span ({g} : Set R)) (r * k) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact hdvd.trans (dvd_mul_right r k)
  have hrec : SatisfiesGlobalReciprocity (torsionQuotientPairing g) (torsionQuotientLoc r)
      (fun _ ↦ LinearMap.id) := by
    rw [satisfiesGlobalReciprocity_iff]
    refine fun a y ↦ ⟨Set.toFinite _, ?_⟩
    rw [finsum_eq_sum_of_fintype]
    simp only [Fintype.sum_bool, torsionQuotientPairing, torsionQuotientLoc, ↓reduceIte,
      Bool.false_eq_true, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.lsmul_apply,
      LinearMap.zero_apply, LinearMap.neg_apply, zero_smul, neg_zero, add_zero]
    rw [smul_eq_mul, mul_comm, mul_smul, hr_smul, smul_zero]
  have hdual : AreDualSelmer (torsionQuotientPairing g)
      (blochKatoSelmerStructure (torsionQuotientPrimalFamily R))
      (blochKatoDualStructure (torsionQuotientDualFamily g)) :=
    areDualSelmer_blochKato _ _ _ (fun _ _ ↦ Submodule.ext fun _ ↦ by
      simp [torsionQuotientPrimalFamily, torsionQuotientDualFamily])
      (Submodule.ext fun _ ↦ by simp [torsionQuotientPrimalFamily, torsionQuotientDualFamily])
  have hz : (1 : R) ∈ selmerModule (torsionQuotientLoc r)
      (pRelaxedBlochKatoStructure (torsionQuotientPrimalFamily R)) := by
    rw [mem_pRelaxedBlochKato_iff]
    rintro (_ | _) hv
    · simp [torsionQuotientLoc, torsionQuotientPrimalFamily]
    · exact False.elim (hv rfl)
  have hs_mem : s ∈ selmerModule (fun _ ↦ LinearMap.id)
      (blochKatoDualStructure (torsionQuotientDualFamily g)) := by
    rw [mem_selmerModule_iff]
    rintro (_ | _)
    · rw [blochKatoDualStructure_localCond_of_ne _ Bool.false_ne_true]
      simp [torsionQuotientDualFamily]
    · rw [blochKatoDualStructure_localCond_at_p]
      exact Submodule.mem_top
  have hann : ∀ a : R, a • s = 0 ↔ g ∣ a := fun a ↦ by
    change Ideal.Quotient.mk (Ideal.span ({g} : Set R)) (a * 1) = 0 ↔ g ∣ a
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨1, s, hrec, hdual, hz, by simp [torsionQuotientPrimalFamily, torsionQuotientLoc], hs_mem,
    hann, hr_smul s⟩

/-- Unconditional concrete producer over `ℤ`: `torsionQuotient (6 : ℤ)` realizes a dual Selmer class
`s ∈ Sel*_f` of exact order `6` (`2 • s ≠ 0`, `3 • s ≠ 0`, `6 • s = 0`). -/
theorem exists_integral_six_torsion_selmer_int : ∃ (z : ℤ) (s : torsionQuotient (6 : ℤ)),
    SatisfiesGlobalReciprocity (torsionQuotientPairing (6 : ℤ)) (torsionQuotientLoc (6 : ℤ))
        (fun _ ↦ LinearMap.id) ∧
      AreDualSelmer (torsionQuotientPairing (6 : ℤ))
        (blochKatoSelmerStructure (torsionQuotientPrimalFamily ℤ))
        (blochKatoDualStructure (torsionQuotientDualFamily (6 : ℤ))) ∧
      z ∈ selmerModule (torsionQuotientLoc (6 : ℤ))
        (pRelaxedBlochKatoStructure (torsionQuotientPrimalFamily ℤ)) ∧
      (torsionQuotientPrimalFamily ℤ).dualExpMap (torsionQuotientLoc (6 : ℤ) true z) =
        (6 : ℤ) • (1 : ℤ) ∧
      s ∈ selmerModule (fun _ ↦ LinearMap.id)
        (blochKatoDualStructure (torsionQuotientDualFamily (6 : ℤ))) ∧
      (∀ d ∈ ({2, 3} : Finset ℤ), d • s ≠ 0) ∧ (6 : ℤ) • s = 0 := by
  rcases exists_quotient_torsion_blochKato_realization (dvd_refl (6 : ℤ)) with
    ⟨z, s, hrec, hdual, hz, hzl, hs, hann, h6⟩
  refine ⟨z, s, hrec, hdual, hz, hzl, hs, fun d hd h0 ↦ ?_, h6⟩
  rcases (hann d).mp h0 with ⟨k, hk⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  omega

/-- Unconditional concrete producer over `Polynomial ℚ`: `f_zeta = (X + 1) * (X + 2)` and
`g_char = X + 1` witness strict one-sided divisibility `g_char ∣ f_zeta` with `¬ f_zeta ∣ g_char`.
-/
theorem exists_iwasawa_one_sided_divisibility_ratPoly :
    let f_zeta : Polynomial ℚ := (Polynomial.X + 1) * (Polynomial.X + 2)
    let g_char : Polynomial ℚ := Polynomial.X + 1
    ∃ (z : Polynomial ℚ) (s : torsionQuotient g_char),
      SatisfiesGlobalReciprocity (torsionQuotientPairing g_char) (torsionQuotientLoc f_zeta)
          (fun _ ↦ LinearMap.id) ∧
        z ∈ selmerModule (torsionQuotientLoc f_zeta)
          (pRelaxedBlochKatoStructure (torsionQuotientPrimalFamily (Polynomial ℚ))) ∧
        (torsionQuotientPrimalFamily (Polynomial ℚ)).dualExpMap
          (torsionQuotientLoc f_zeta true z) = f_zeta • (1 : Polynomial ℚ) ∧
        s ∈ selmerModule (fun _ ↦ LinearMap.id)
          (blochKatoDualStructure (torsionQuotientDualFamily g_char)) ∧
        s ≠ 0 ∧ g_char ∣ f_zeta ∧ ¬ (f_zeta ∣ g_char) := by
  intro f_zeta g_char
  have hdvd : g_char ∣ f_zeta := ⟨Polynomial.X + 2, rfl⟩
  rcases exists_quotient_torsion_blochKato_realization hdvd with
    ⟨z, s, hrec, _, hz, hzl, hs, hann, _⟩
  have hs_ne : s ≠ 0 := fun h0 ↦ by
    rcases (hann 1).mp ((one_smul (Polynomial ℚ) s).trans h0) with ⟨q, hq⟩
    have hev := congrArg (Polynomial.eval (-1 : ℚ)) hq
    simp only [g_char, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X] at hev
    norm_num at hev
  have hndvd : ¬ (f_zeta ∣ g_char) := fun ⟨q, hq⟩ ↦ by
    have hev := congrArg (Polynomial.eval (-2 : ℚ)) hq
    simp only [f_zeta, g_char, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat] at hev
    norm_num at hev
  exact ⟨z, s, hrec, hz, hzl, hs, hs_ne, hdvd, hndvd⟩

/-- Sharpness counterexample in the BSD rank-one vanishing regime (`dualExpMap (loc true z) = 0`):
`Sel_{p-str} = ⊥`, yet both `Sel_f` and `Sel*_f` have `ℚ`-dimension `1` (`≠ ⊥`). -/
theorem exists_rank_one_bsd_sharpness_rat : ∃ (loc : Bool → ℚ →ₗ[ℚ] (ℚ × ℚ)),
    SatisfiesGlobalReciprocity ratSignedHyperbolicPairing loc loc ∧
      selmerModule loc (pStrictBlochKatoStructure ratBlochKatoFamily) = ⊥ ∧
      (∀ z ∈ selmerModule loc (pRelaxedBlochKatoStructure ratBlochKatoFamily),
        ratBlochKatoFamily.dualExpMap (loc true z) = 0) ∧
      FiniteDimensional ℚ (selmerModule loc (blochKatoSelmerStructure ratBlochKatoFamily)) ∧
      Module.finrank ℚ (selmerModule loc (blochKatoSelmerStructure ratBlochKatoFamily)) = 1 ∧
      FiniteDimensional ℚ (selmerModule loc (blochKatoDualStructure ratBlochKatoDualFamily)) ∧
      Module.finrank ℚ (selmerModule loc (blochKatoDualStructure ratBlochKatoDualFamily)) = 1 := by
  let loc : Bool → ℚ →ₗ[ℚ] (ℚ × ℚ) := fun _ ↦ LinearMap.inl ℚ ℚ ℚ
  have hrec : SatisfiesGlobalReciprocity ratSignedHyperbolicPairing loc loc := by
    rw [satisfiesGlobalReciprocity_iff]
    refine fun a b ↦ ⟨Set.toFinite _, ?_⟩
    rw [finsum_eq_sum_of_fintype]
    simp [loc, ratSignedHyperbolicPairing, ratHyperbolicForm_apply]
  have hpstr_bot : selmerModule loc (pStrictBlochKatoStructure ratBlochKatoFamily) = ⊥ :=
    eq_bot_iff.mpr fun a ha ↦
      (Submodule.mem_bot ℚ).mpr (Prod.mk.inj ((mem_pStrictBlochKato_iff _ _).mp ha).2).1
  have hbk_top : selmerModule loc (blochKatoSelmerStructure ratBlochKatoFamily) = ⊤ := by
    rw [eq_top_iff]
    rintro a -
    rw [mem_selmerModule_iff]
    rintro (_ | _)
    · rw [blochKatoSelmerStructure_localCond_of_ne _ Bool.false_ne_true]
      simp [loc, ratBlochKatoFamily]
    · rw [blochKatoSelmerStructure_localCond_at_p]
      simp [loc, ratBlochKatoFamily]
  have hrk_prim :
      Module.finrank ℚ (selmerModule loc (blochKatoSelmerStructure ratBlochKatoFamily)) = 1 := by
    rw [hbk_top, finrank_top]
    exact Module.finrank_self ℚ
  exact ⟨loc, hrec, hpstr_bot, fun _ _ ↦ rfl, inferInstance, hrk_prim, inferInstance,
    ratBlochKatoDual_eq_primal.symm ▸ hrk_prim⟩

end ConcreteRealizationsAndSharpness

end NumberTheory.IwasawaTheory.KatoZeta
