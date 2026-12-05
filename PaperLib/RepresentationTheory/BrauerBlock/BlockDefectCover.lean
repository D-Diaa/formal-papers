module

public import PaperLib.RepresentationTheory.BrauerBlock.DefectGroup
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import TauCeti.Algebra.MonoidAlgebra.Basis

/-!
# Normal-Subgroup Block Orbit Sums and Defect Groups Across Coprime Index

For a field $F$ and normal subgroup $N \trianglelefteq G$ of a finite group $G$, summing each
$G$-conjugation orbit of $\mathrm{Bl}(N)$ gives complete orthogonal central idempotents
`MonoidAlgebra.conjOrbitSum (MonoidAlgebra.mapDomain N.subtype e)` of $F[G]$, so each
$b \in \mathrm{Bl}(G)$ covers a unique $G$-orbit of $\mathrm{Bl}(N)$ ($b e_{\mathcal{O}} = b$).
Via $(G \times G)$-bimodule retraction into $\mathrm{Ind}_{\Delta(D_B)}^{G \times G}(F)$, local
coset-twisted $F[N \times N]$-summands, Krull--Schmidt retraction, and Rosenberg's lemma, we prove
$|D_e| \le |D_B|$ unconditionally, and $D_B =_G D_e$ ($|D_B| = |D_e|$) when `IsUnit (N.index : F)`.

## Main declarations

* `MonoidAlgebra.conjOrbitSum`, `MonoidAlgebra.conjOrbitSum_mem_center`,
  `MonoidAlgebra.conjOrbitSum_eq_subgroupRelativeTraceMap`: $G$-orbit sums and stabilizer traces.
* `MonoidAlgebra.exists_completeOrthogonalIdempotents_conjOrbitSum`,
  `MonoidAlgebra.exists_isBlockIdempotent_mul_conjOrbitSum_eq`,
  `MonoidAlgebra.conjOrbitSum_eq_of_mul_conjOrbitSum_eq`: block orbit partition and covering.
* `MonoidAlgebra.natCard_defectGroup_le_of_mul_conjOrbitSum_eq`,
  `MonoidAlgebra.isDefectGroup_map_subtype_of_isUnit_index`,
  `MonoidAlgebra.isDefectGroup_map_subtype_of_not_dvd_index`,
  `MonoidAlgebra.natCard_defectGroup_eq_of_not_dvd_index`,
  `MonoidAlgebra.defectGroup_alternating_perm_fin_three_and_cyclic_two`: defect equality & witness.
-/

public section

open scoped MonoidAlgebra MonoidAlgebra.Conj Pointwise

universe u v

namespace MonoidAlgebra

section ConjOrbitSum

/-- Sum of the $G$-conjugation orbit $\{g \cdot z \mid g \in G\}$ of $z \in k[G]$. -/
noncomputable def conjOrbitSum {k : Type u} {G : Type v} [CommRing k] [Group G] [Finite G]
    (z : k[G]) : k[G] := by
  classical let _ := Fintype.ofFinite G; exact ∑ x ∈ Finset.univ.image (fun g : G ↦ g • z), x

/-- Explicit `Finset.image` formula for `MonoidAlgebra.conjOrbitSum`. -/
theorem conjOrbitSum_def {k : Type u} {G : Type v} [CommRing k] [Group G] [Fintype G]
    [DecidableEq k[G]] (z : k[G]) :
    conjOrbitSum z = ∑ x ∈ Finset.univ.image (fun g : G ↦ g • z), x := by
  rw [conjOrbitSum]; congr!

variable {k : Type u} {G : Type v} [CommRing k] [Group G] [Finite G]

/-- On central elements $z \in Z(k[G])$, `conjOrbitSum z = z`. -/
theorem conjOrbitSum_of_mem_center {z : k[G]} (hz : z ∈ Subalgebra.center k k[G]) :
    conjOrbitSum z = z := by
  classical
  let _ := Fintype.ofFinite G; rw [conjOrbitSum_def]
  have hz_fix : z ∈ MulAction.fixedPointsSubmodule k k[G] (⊤ : Subgroup G) :=
    (fixedPointsSubmodule_top_eq_center (k := k) (G := G)).symm ▸
      (hz : z ∈ (Subalgebra.center k k[G]).toSubmodule)
  have himg : (Finset.univ.image fun g : G ↦ g • z) = {z} := by
    ext x; simp only [show ∀ g : G, g • z = z from fun g ↦ hz_fix ⟨g, Subgroup.mem_top g⟩,
      Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨_, hx⟩ ↦ hx.symm, fun hx ↦ ⟨1, hx.symm⟩⟩
  rw [himg, Finset.sum_singleton]

@[simp, grind =]
theorem conjOrbitSum_zero : conjOrbitSum (0 : k[G]) = 0 :=
  conjOrbitSum_of_mem_center (Subalgebra.zero_mem _)

@[simp, grind =]
theorem conjOrbitSum_one : conjOrbitSum (1 : k[G]) = 1 :=
  conjOrbitSum_of_mem_center (Subalgebra.one_mem _)

@[simp, grind =]
theorem smul_conjOrbitSum (g : G) (z : k[G]) : g • conjOrbitSum z = conjOrbitSum z := by
  classical
  let _ := Fintype.ofFinite G; rw [conjOrbitSum_def, Finset.smul_sum]
  refine Finset.sum_bij (fun x _ ↦ g • x) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ (MulAction.injective g) h) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  · rcases Finset.mem_image.mp hx with ⟨h, -, rfl⟩
    exact Finset.mem_image.mpr ⟨g * h, Finset.mem_univ _, mul_smul g h z⟩
  · rcases Finset.mem_image.mp hx with ⟨h, -, rfl⟩
    exact ⟨(g⁻¹ * h) • z, Finset.mem_image.mpr ⟨g⁻¹ * h, Finset.mem_univ _, rfl⟩,
      by rw [← mul_smul, mul_inv_cancel_left]⟩

@[simp, grind =]
theorem conjOrbitSum_smul (g : G) (z : k[G]) : conjOrbitSum (g • z) = conjOrbitSum z := by
  classical
  let _ := Fintype.ofFinite G; rw [conjOrbitSum_def]; congr 1; ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨h, hx⟩ ↦ ⟨h * g, by rwa [mul_smul]⟩,
    fun ⟨h, hx⟩ ↦ ⟨h * g⁻¹, by rwa [mul_smul, inv_smul_smul]⟩⟩

/-- For every $z \in k[G]$, `conjOrbitSum z` belongs to `Subalgebra.center k k[G]`. -/
theorem conjOrbitSum_mem_center (z : k[G]) : conjOrbitSum z ∈ Subalgebra.center k k[G] := by
  rw [← Subalgebra.mem_toSubmodule, ← fixedPointsSubmodule_top_eq_center,
    MulAction.mem_fixedPointsSubmodule_iff]; exact fun ⟨g, _⟩ ↦ smul_conjOrbitSum g z

/-- Orbit-stabilizer expansion of `conjOrbitSum z` over `G ⧸ MulAction.stabilizer G z`. -/
theorem conjOrbitSum_eq_sum_quotient_stabilizer (z : k[G])
    [Fintype (G ⧸ MulAction.stabilizer G z)] :
    conjOrbitSum z = ∑ q : G ⧸ MulAction.stabilizer G z, (Quotient.out q : G) • z := by
  classical
  let _ := Fintype.ofFinite G; rw [conjOrbitSum_def]; symm
  have hfix : z ∈ MulAction.fixedPointsSubmodule k k[G] (MulAction.stabilizer G z) :=
    MulAction.mem_fixedPointsSubmodule_iff.mpr fun u ↦ MulAction.mem_stabilizer_iff.mp u.2
  refine Finset.sum_bij (fun q _ ↦ (Quotient.out q : G) • z)
    (fun q _ ↦ Finset.mem_image.mpr ⟨Quotient.out q, Finset.mem_univ _, rfl⟩)
    (fun q₁ _ q₂ _ h ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  · rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]; exact QuotientGroup.eq.mpr
      (MulAction.mem_stabilizer_iff.mpr (by rw [mul_smul, inv_smul_eq_iff]; exact h.symm))
  · rcases Finset.mem_image.mp hx with ⟨g, -, rfl⟩; exact ⟨QuotientGroup.mk g, Finset.mem_univ _,
      (MulAction.smul_eq_quotientOut_smul_of_quotientGroup_mk_eq ⟨z, hfix⟩ rfl).symm⟩

/-- Identification of `conjOrbitSum z` with the relative trace $\mathrm{Tr}_{I_G(z)}^G(z)$. -/
theorem conjOrbitSum_eq_subgroupRelativeTraceMap (z : k[G])
    [Fintype ((⊤ : Subgroup G) ⧸ (MulAction.stabilizer G z).subgroupOf ⊤)] :
    conjOrbitSum z = (MulAction.subgroupRelativeTraceMap k k[G] ⊤ (MulAction.stabilizer G z)
      ⟨z, MulAction.mem_fixedPointsSubmodule_iff.mpr fun u ↦
        MulAction.mem_stabilizer_iff.mp u.2⟩ : k[G]) := by
  let _ : Fintype (G ⧸ MulAction.stabilizer G z) := Fintype.ofFinite _
  rw [conjOrbitSum_eq_sum_quotient_stabilizer,
    MulAction.subgroupRelativeTraceMap_top_coe_eq_sum_quotient]

end ConjOrbitSum

section NormalBlockOrbits

private theorem block_mul_eq_zero_of_ne {A : Type*} [Ring A] {b₁ b₂ : A}
    (hb₁ : Ring.IsBlockIdempotent b₁) (hb₂ : Ring.IsBlockIdempotent b₂) (hne : b₁ ≠ b₂) :
    b₁ * b₂ = 0 := by
  rcases hb₁.mul_eq_zero_or_eq hb₂.mem_centralIdempotents with h0 | h1
  · exact (TauCeti.mul_comm_of_mem_centralIdempotents hb₁.mem_centralIdempotents b₂).trans h0
  · exact (hb₂.mul_eq_zero_or_eq hb₁.mem_centralIdempotents).resolve_right fun h2 ↦ hne
      (h1.symm.trans ((TauCeti.mul_comm_of_mem_centralIdempotents
        hb₂.mem_centralIdempotents b₁).trans h2))

/-- Conjugating an element from $N \trianglelefteq G$ transports via `MulAut.conjNormal`. -/
theorem conj_smul_mapDomain_subtype {k : Type u} {G : Type v} [CommRing k] [Group G]
    (N : Subgroup G) [N.Normal] (g : G) (x : k[N]) :
    g • mapDomain N.subtype x = mapDomain N.subtype (domCongr k k (MulAut.conjNormal g) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, smul_add, ha, hb, map_add, mapDomain_add]
  | single n r => rw [mapDomain_single, conj_smul_single, domCongr_single, mapDomain_single]; rfl

private def topQuotEquiv {H : Type*} [Group H] (P : Subgroup H) :
    (⊤ : Subgroup H) ⧸ P.subgroupOf ⊤ ≃ H ⧸ P :=
  Quotient.congr Subgroup.topEquiv.toEquiv fun _ _ ↦ by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]; rfl

private theorem subgroup_map_symm_map {H K : Type*} [Group H] [Group K] (α : H ≃* K)
    (P : Subgroup H) : (P.map (α : H →* K)).map (α.symm : K →* H) = P := by
  rw [Subgroup.map_map]; convert Subgroup.map_id P; ext; simp

private theorem subgroup_map_self_map {H K : Type*} [Group H] [Group K] (α : H ≃* K)
    (Q : Subgroup K) : (Q.map (α.symm : K →* H)).map (α : H →* K) = Q := by
  rw [Subgroup.map_map]; convert Subgroup.map_id Q; ext; simp

private theorem domCongr_mem_centralRelTrace {k H K : Type*} [CommRing k] [Group H] [Group K]
    (β : H ≃* K) {P : Subgroup H} {w : k[H]} (hw : w ∈ centralRelTrace k H P) :
    domCongr k k β w ∈ centralRelTrace k K (P.map β.toMonoidHom) := by
  classical
  have hconj (h : H) (x : k[H]) : domCongr k k β (h • x) = (β h) • domCongr k k β x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]
    | single m r =>
      rw [conj_smul_single, domCongr_single, domCongr_single, conj_smul_single, map_mul, map_mul,
        map_inv]
  let ePQ : H ⧸ P ≃ K ⧸ P.map β.toMonoidHom := Quotient.congr β.toEquiv fun x y ↦ by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    change x⁻¹ * y ∈ P ↔ (β x)⁻¹ * β y ∈ P.map β.toMonoidHom; rw [← map_inv, ← map_mul]
    exact ⟨Subgroup.mem_map_of_mem _, fun ⟨p, hp, hpe⟩ ↦ β.injective hpe ▸ hp⟩
  by_cases hfin : Finite ((⊤ : Subgroup H) ⧸ P.subgroupOf ⊤)
  · have : Finite (H ⧸ P) := Finite.of_equiv _ (topQuotEquiv P)
    let _ := Fintype.ofFinite (H ⧸ P); let _ := Fintype.ofEquiv (H ⧸ P) ePQ
    rcases mem_centralRelTrace_iff_sum_quotient.mp hw with ⟨a, rfl⟩
    let a' : MulAction.fixedPointsSubmodule k k[K] (P.map β.toMonoidHom) :=
      ⟨domCongr k k β a.1, MulAction.mem_fixedPointsSubmodule_iff.mpr fun u ↦ by
        rcases Subgroup.mem_map.mp u.2 with ⟨p, hp, hpu⟩
        change (u : K) • domCongr k k β a.1 = domCongr k k β a.1
        rw [← hpu, MulEquiv.coe_toMonoidHom, ← hconj p a.1,
          MulAction.mem_fixedPointsSubmodule_iff.mp a.2 ⟨p, hp⟩]⟩
    refine mem_centralRelTrace_iff_sum_quotient.mpr ⟨a', ?_⟩
    rw [map_sum, ← ePQ.sum_comp]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hmk : (QuotientGroup.mk (β (Quotient.out q)) : K ⧸ P.map β.toMonoidHom) = ePQ q := by
      nth_rw 2 [← QuotientGroup.out_eq' q]; rfl
    rw [hconj, MulAction.smul_eq_quotientOut_smul_of_quotientGroup_mk_eq a' hmk]
  · have hnotK : ¬ Finite ((⊤ : Subgroup K) ⧸ (P.map β.toMonoidHom).subgroupOf ⊤) := fun hfK ↦
      hfin (@Finite.of_equiv _ _ hfK
        (((topQuotEquiv _).trans ePQ.symm).trans (topQuotEquiv P).symm))
    rw [centralRelTrace_eq_bot_of_not_finite hfin, Submodule.mem_bot] at hw
    rw [centralRelTrace_eq_bot_of_not_finite hnotK, Submodule.mem_bot, hw, map_zero]

/-- Transport of `centralRelTrace` along a group isomorphism $\alpha : H \simeq^* K$. -/
@[simp, grind =]
theorem domCongr_mem_centralRelTrace_iff {k H K : Type*} [CommRing k] [Group H] [Group K]
    (α : H ≃* K) {Q : Subgroup H} {z : k[H]} :
    domCongr k k α z ∈ centralRelTrace k K (Q.map (α : H →* K)) ↔ z ∈ centralRelTrace k H Q := by
  refine ⟨fun h ↦ ?_, domCongr_mem_centralRelTrace α⟩
  have h1 := domCongr_mem_centralRelTrace α.symm h
  have hdom (x : k[H]) : domCongr k k α.symm (domCongr k k α x) = x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single m r => simp [domCongr_single]
  rwa [show (Q.map (α : H →* K)).map α.symm.toMonoidHom = Q from subgroup_map_symm_map α Q,
    hdom z] at h1

/-- Transport of `IsDefectGroup` along a group isomorphism $\alpha : H \simeq^* K$. -/
@[grind =]
theorem isDefectGroup_domCongr_iff {k H K : Type*} [CommRing k] [Group H] [Group K]
    (α : H ≃* K) {D : Subgroup H} {b : k[H]} :
    IsDefectGroup (domCongr k k α b) (D.map (α : H →* K)) ↔ IsDefectGroup b D := by
  rw [isDefectGroup_iff, isDefectGroup_iff, domCongr_mem_centralRelTrace_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmin P hPle hbP ↦ ?_, fun hmin Q hQle hbQ ↦ ?_⟩
  · rw [← subgroup_map_symm_map α P, hmin (P.map (α : H →* K)) (Subgroup.map_mono hPle)
      ((domCongr_mem_centralRelTrace_iff α).mpr hbP), subgroup_map_symm_map α D]
  · rw [← subgroup_map_self_map α Q, hmin (Q.map (α.symm : K →* H))
      (subgroup_map_symm_map α D ▸ Subgroup.map_mono hQle)
      ((domCongr_mem_centralRelTrace_iff α).mp (by rwa [subgroup_map_self_map α Q]))]

private theorem conjOrbitSum_mapDomain_eq_mapDomain_sum {F : Type u} {G : Type v} [Field F]
    [Group G] [Fintype G] (N : Subgroup G) [N.Normal] (e : F[N]) [DecidableEq F[N]] :
    conjOrbitSum (mapDomain N.subtype e) = mapDomain N.subtype
      (∑ e' ∈ Finset.univ.image (fun g : G ↦ domCongr F F (MulAut.conjNormal g) e), e') := by
  classical
  rw [conjOrbitSum_def]; conv_rhs => rw [← mapDomainRingHom_apply, map_sum]
  symm; refine Finset.sum_bij (fun y _ ↦ mapDomain N.subtype y) (fun y hy ↦ ?_)
    (fun _ _ _ _ h ↦ mapDomain_injective N.subtype_injective h) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  · rcases Finset.mem_image.mp hy with ⟨g, -, rfl⟩
    exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _, conj_smul_mapDomain_subtype N g e⟩
  · rcases Finset.mem_image.mp hx with ⟨g, -, rfl⟩; exact ⟨_,
      Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩, (conj_smul_mapDomain_subtype N g e).symm⟩

variable {F : Type u} {G : Type v} [Field F] [Group G] [Finite G]

/-- For $e \in \mathrm{Bl}(N)$, `conjOrbitSum (mapDomain N.subtype e)` is a central idempotent. -/
theorem conjOrbitSum_mapDomain_mem_centralIdempotents (N : Subgroup G) [N.Normal] {e : F[N]}
    (he : Ring.IsBlockIdempotent e) :
    conjOrbitSum (mapDomain N.subtype e) ∈ TauCeti.centralIdempotents F[G] := by
  classical
  let _ := Fintype.ofFinite G
  refine TauCeti.mem_centralIdempotents.mpr ⟨?_,
    Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp (conjOrbitSum_mem_center _))⟩
  rw [IsIdempotentElem, conjOrbitSum_mapDomain_eq_mapDomain_sum N e, ← mapDomain_mul]; congr 1
  let S := Finset.univ.image (fun g : G ↦ domCongr F F (MulAut.conjNormal g) e)
  have hS_blk (x : F[N]) (hx : x ∈ S) : Ring.IsBlockIdempotent x := by
    rcases Finset.mem_image.mp hx with ⟨g, -, rfl⟩
    exact he.map (domCongr F F (MulAut.conjNormal g)).toRingEquiv
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single x (fun y hy hyx ↦
    block_mul_eq_zero_of_ne (hS_blk x hx) (hS_blk y hy) hyx.symm) (fun h ↦ (h hx).elim)]
  exact (hS_blk x hx).isIdempotentElem.eq

/-- Distinct $G$-orbit sums of block idempotents of $F[N]$ are orthogonal in $F[G]$. -/
theorem mul_conjOrbitSum_mapDomain_eq_zero_of_ne (N : Subgroup G) [N.Normal] {e₁ e₂ : F[N]}
    (he₁ : Ring.IsBlockIdempotent e₁) (he₂ : Ring.IsBlockIdempotent e₂)
    (hne : conjOrbitSum (mapDomain N.subtype e₁) ≠ conjOrbitSum (mapDomain N.subtype e₂)) :
    conjOrbitSum (mapDomain N.subtype e₁) * conjOrbitSum (mapDomain N.subtype e₂) = 0 := by
  classical
  let _ := Fintype.ofFinite G
  rw [conjOrbitSum_mapDomain_eq_mapDomain_sum N e₁, conjOrbitSum_mapDomain_eq_mapDomain_sum N e₂,
    ← mapDomain_mul, Finset.sum_mul]
  have hzero : ∑ x ∈ Finset.univ.image (fun g : G ↦ domCongr F F (MulAut.conjNormal g) e₁),
      x * ∑ y ∈ Finset.univ.image (fun g : G ↦ domCongr F F (MulAut.conjNormal g) e₂), y = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun y hy ↦ ?_
      rcases Finset.mem_image.mp hx with ⟨g₁, -, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨g₂, -, rfl⟩
      refine block_mul_eq_zero_of_ne (he₁.map (domCongr F F (MulAut.conjNormal g₁)).toRingEquiv)
        (he₂.map (domCongr F F (MulAut.conjNormal g₂)).toRingEquiv) fun hxy ↦ hne ?_
      rw [← conjOrbitSum_smul g₁ (mapDomain N.subtype e₁), conj_smul_mapDomain_subtype, hxy,
        ← conj_smul_mapDomain_subtype, conjOrbitSum_smul]
  rw [hzero, mapDomain_zero]

/-- Partitioning $\mathrm{Bl}(N)$ into $G$-orbits yields complete orthogonal central idempotents. -/
theorem exists_completeOrthogonalIdempotents_conjOrbitSum (N : Subgroup G) [N.Normal] :
    ∃ (m : ℕ) (e : Fin m → F[N]), (∀ i, Ring.IsBlockIdempotent (e i)) ∧
      CompleteOrthogonalIdempotents (fun i ↦ conjOrbitSum (mapDomain N.subtype (e i))) ∧
      ∀ i, conjOrbitSum (mapDomain N.subtype (e i)) ∈ TauCeti.centralIdempotents F[G] := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite N
  let _ : Module.Finite F F[N] := .of_basis (basis N F)
  have : IsNoetherianRing F[N] := .of_finite F F[N]
  obtain ⟨n, fam, hfam_orth, hfam_blk⟩ :=
    Ring.exists_completeOrthogonalIdempotents_isBlockIdempotent F[N]
  have hrange := hfam_orth.setOf_isBlockIdempotent_eq_range hfam_blk
  have hfam_inj := hfam_orth.injective_of_isBlockIdempotent hfam_blk
  let orb (i : Fin n) : F[G] := conjOrbitSum (mapDomain N.subtype (fam i))
  let S : Finset F[G] := Finset.univ.image orb; let σ : S ≃ Fin S.card := S.equivFin
  let rep (j : Fin S.card) : Fin n := (Finset.mem_image.mp (σ.symm j).2).choose
  have hrep (j : Fin S.card) : orb (rep j) = (σ.symm j).1 :=
    (Finset.mem_image.mp (σ.symm j).2).choose_spec.2
  have hcent (j : Fin S.card) := conjOrbitSum_mapDomain_mem_centralIdempotents N (hfam_blk (rep j))
  refine ⟨S.card, fun j ↦ fam (rep j), fun j ↦ hfam_blk (rep j),
    { idem := fun j ↦ TauCeti.isIdempotentElem_of_mem_centralIdempotents (hcent j)
      ortho := fun {j₁ j₂} hj ↦ mul_conjOrbitSum_mapDomain_eq_zero_of_ne N (hfam_blk _)
        (hfam_blk _) (by
          change orb (rep j₁) ≠ orb (rep j₂); rw [hrep j₁, hrep j₂]
          exact fun h ↦ hj (σ.symm.injective (Subtype.ext h)))
      complete := ?_ }, hcent⟩
  have hsum_S : ∑ j : Fin S.card, orb (rep j) = ∑ c ∈ S, c := by
    simp_rw [hrep]; rw [← σ.sum_comp]; simp only [Equiv.symm_apply_apply]
    exact Finset.sum_coe_sort S (fun c ↦ c)
  have hfiber (c : F[G]) (hc : c ∈ S) :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ orb i = c), mapDomain N.subtype (fam i) = c := by
    rcases Finset.mem_image.mp hc with ⟨i₀, -, rfl⟩
    change _ = conjOrbitSum (mapDomain N.subtype (fam i₀))
    rw [conjOrbitSum_mapDomain_eq_mapDomain_sum N (fam i₀)]
    simp_rw [← mapDomainRingHom_apply]; rw [← map_sum]; congr 1
    refine Finset.sum_bij (fun i _ ↦ fam i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ hfam_inj h)
      (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
    · have horb : orb i = orb i₀ := (Finset.mem_filter.mp hi).2; by_contra hnot
      let O₀ := Finset.univ.image (fun g : G ↦ domCongr F F (MulAut.conjNormal g) (fam i₀))
      let Oᵢ := Finset.univ.image (fun g : G ↦ domCongr F F (MulAut.conjNormal g) (fam i))
      have hmul0 : fam i * ∑ y ∈ O₀, y = 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun y hy ↦ ?_
        rcases Finset.mem_image.mp hy with ⟨g, -, rfl⟩
        exact block_mul_eq_zero_of_ne (hfam_blk i)
          ((hfam_blk i₀).map (domCongr F F (MulAut.conjNormal g)).toRingEquiv) (hnot <| · ▸ hy)
      have hi_mem : fam i ∈ Oᵢ := Finset.mem_image.mpr ⟨1, Finset.mem_univ 1,
        mapDomain_injective N.subtype_injective (by rw [← conj_smul_mapDomain_subtype, one_smul])⟩
      have hmul_self : fam i * ∑ y ∈ Oᵢ, y = fam i := by
        rw [Finset.mul_sum, Finset.sum_eq_single (fam i) (fun y hy hyi ↦ ?_)
          (fun h ↦ (h hi_mem).elim)]
        · exact (hfam_blk i).isIdempotentElem.eq
        · rcases Finset.mem_image.mp hy with ⟨g, -, rfl⟩
          exact block_mul_eq_zero_of_ne (hfam_blk i)
            ((hfam_blk i).map (domCongr F F (MulAut.conjNormal g)).toRingEquiv) hyi.symm
      have heq_sum : ∑ y ∈ Oᵢ, y = ∑ y ∈ O₀, y := mapDomain_injective N.subtype_injective <| by
        rwa [← conjOrbitSum_mapDomain_eq_mapDomain_sum N (fam i),
          ← conjOrbitSum_mapDomain_eq_mapDomain_sum N (fam i₀)]
      exact (hfam_blk i).ne_zero (hmul_self.symm.trans (heq_sum ▸ hmul0))
    · rcases Finset.mem_image.mp hx with ⟨g, -, rfl⟩
      rcases (hrange ▸ (hfam_blk i₀).map (domCongr F F (MulAut.conjNormal g)).toRingEquiv :
        domCongr F F (MulAut.conjNormal g) (fam i₀) ∈ Set.range fam) with ⟨i, hi_eq⟩
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, hi_eq⟩
      dsimp only [orb]; rw [hi_eq, ← conj_smul_mapDomain_subtype, conjOrbitSum_smul]
  rw [hsum_S, ← Finset.sum_congr rfl fun c hc ↦ hfiber c hc,
    Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_image_of_mem orb (Finset.mem_univ i))
      (fun i ↦ mapDomain N.subtype (fam i))]
  simp_rw [← mapDomainRingHom_apply]; rw [← map_sum, hfam_orth.complete, map_one]

/-- Every block idempotent $b \in F[G]$ covers a $G$-conjugation orbit of $\mathrm{Bl}(N)$. -/
theorem exists_isBlockIdempotent_mul_conjOrbitSum_eq (N : Subgroup G) [N.Normal] {b : F[G]}
    (hb : Ring.IsBlockIdempotent b) :
    ∃ e : F[N], Ring.IsBlockIdempotent e ∧ b * conjOrbitSum (mapDomain N.subtype e) = b := by
  obtain ⟨m, e, he_blk, horth, hcent⟩ :=
    exists_completeOrthogonalIdempotents_conjOrbitSum (F := F) N
  obtain ⟨i, -, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun i : Fin m ↦ conjOrbitSum (mapDomain N.subtype (e i)) * b)
    (by rw [← Finset.sum_mul, horth.complete, one_mul]; exact hb.ne_zero)
  refine ⟨e i, he_blk i, ?_⟩
  rw [TauCeti.mul_comm_of_mem_centralIdempotents hb.mem_centralIdempotents]
  exact (hb.mul_eq_zero_or_eq (hcent i)).resolve_left hi_ne

/-- Uniqueness of the covered $G$-orbit of $\mathrm{Bl}(N)$ for $b \in \mathrm{Bl}(G)$. -/
theorem conjOrbitSum_eq_of_mul_conjOrbitSum_eq (N : Subgroup G) [N.Normal] {b : F[G]}
    (hb : Ring.IsBlockIdempotent b) {e₁ e₂ : F[N]} (he₁ : Ring.IsBlockIdempotent e₁)
    (he₂ : Ring.IsBlockIdempotent e₂) (hb₁ : b * conjOrbitSum (mapDomain N.subtype e₁) = b)
    (hb₂ : b * conjOrbitSum (mapDomain N.subtype e₂) = b) :
    conjOrbitSum (mapDomain N.subtype e₁) = conjOrbitSum (mapDomain N.subtype e₂) := by
  by_contra hne; have horth := mul_conjOrbitSum_mapDomain_eq_zero_of_ne N he₁ he₂ hne
  exact hb.ne_zero <| by rw [← hb₂, ← hb₁, mul_assoc, horth, mul_zero]

end NormalBlockOrbits

private theorem coe_smul_ideal {F R : Type*} [CommRing F] [Ring R] [Algebra F R] (I : Ideal R)
    (r : F) (x : I) : (r • x).1 = r • x.1 := rfl

private theorem eq_sum_single {F H : Type*} [CommSemiring F] [Fintype H] (x : F[H]) :
    x = ∑ h : H, single h (x.coeff h) := by classical ext y; simp [coeff_sum, coeff_single]

private theorem coeff_single_mul_mul_single {F H : Type*} [CommSemiring F] [Group H] [Finite H]
    (u v g : H) (x : F[H]) :
    (single u (1 : F) * x * single v (1 : F)).coeff g = x.coeff (u⁻¹ * g * v⁻¹) := by
  classical
  let _ := Fintype.ofFinite H; let h₀ := u⁻¹ * g * v⁻¹
  conv_lhs => rw [eq_sum_single x, Finset.mul_sum, Finset.sum_mul]
  rw [coeff_sum, Finsupp.finsetSum_apply]; simp only [single_mul_single, one_mul, mul_one]
  rw [Finset.sum_eq_single h₀ (fun h _ hne ↦ ?_) (fun hh ↦ (hh (Finset.mem_univ h₀)).elim)]
  · rw [show u * h₀ * v = g by dsimp [h₀]; group, coeff_single, Finsupp.single_eq_same]
  · rw [coeff_single, Finsupp.single_apply, ite_eq_right_iff]
    exact fun heq ↦ (hne (by dsimp [h₀]; rw [← heq]; group)).elim

private theorem mapDomain_smul_of {F H K : Type*} [CommSemiring F] (f : H → K) (r : F) (x : F[H]) :
    mapDomain f (r • x) = r • mapDomain f x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [smul_add, mapDomain_add, ha, hb, mapDomain_add, smul_add]
  | single h c => rw [smul_single, mapDomain_single, mapDomain_single, smul_single]

private def diagHom (G : Type*) [Group G] : G →* G × G := .prod (.id G) (.id G)

@[simp]
private theorem diagHom_apply {G : Type*} [Group G] (g : G) : diagHom G g = (g, g) := rfl

private noncomputable def permRep (F : Type*) [CommRing F] {H X : Type*} [Group H] [MulAction H X] :
    Representation F H (X → F) where
  toFun g := { toFun := fun f x ↦ f (g⁻¹ • x), map_add' := fun _ _ ↦ rfl,
               map_smul' := fun _ _ ↦ rfl }
  map_one' := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [mul_inv_rev, mul_smul]

@[simp]
private theorem permRep_single {F H X : Type*} [CommRing F] [Group H] [MulAction H X]
    [DecidableEq X] (g : H) (x : X) (r : F) :
    permRep F g (Pi.single (M := fun _ : X ↦ F) x r) =
      Pi.single (M := fun _ : X ↦ F) (g • x) r := by
  ext y; change Pi.single (M := fun _ : X ↦ F) x r (g⁻¹ • y) = _
  by_cases hy : y = g • x
  · subst hy; simp
  · simp [hy, show g⁻¹ • y ≠ x from fun h ↦ hy (by rw [← h, smul_inv_smul])]

private noncomputable def spanBimodRep {F H K : Type*} [CommRing F] [Group H] [Group K]
    (l r : H →* K) {c : F[K]} (hc : c ∈ TauCeti.centralIdempotents F[K]) :
    Representation F H (Ideal.span ({c} : Set F[K])) where
  toFun h :=
    { toFun := fun w ↦ ⟨single (l h) (1 : F) * w.1 * single (r h)⁻¹ (1 : F), by
        have hc_idem := TauCeti.isIdempotentElem_of_mem_centralIdempotents hc
        have hw := (TauCeti.mem_span_singleton_iff_mul_eq_self hc_idem).mp w.2
        rw [TauCeti.mem_span_singleton_iff_mul_eq_self hc_idem, mul_assoc (_ * w.1),
          ← TauCeti.mul_comm_of_mem_centralIdempotents hc, ← mul_assoc (_ * w.1),
          mul_assoc (single _ 1), hw]⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by simp [mul_add, add_mul]
      map_smul' := fun _ _ ↦ Subtype.ext <| by
        simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
  map_one' := LinearMap.ext fun _ ↦ Subtype.ext <| by simp [← one_def]
  map_mul' h₁ h₂ := LinearMap.ext fun w ↦ Subtype.ext <| by
    change single (l (h₁ * h₂)) 1 * w.1 * single (r (h₁ * h₂))⁻¹ 1 =
      single (l h₁) 1 * (single (l h₂) 1 * w.1 * single (r h₂)⁻¹ 1) * single (r h₁)⁻¹ 1
    rw [map_mul, map_mul, mul_inv_rev, ← mul_assoc (single (l h₁) 1),
      ← mul_assoc (single (l h₁) 1), single_mul_single, mul_one]
    simp only [mul_assoc, single_mul_single, mul_one]

private noncomputable abbrev bimodSubrep {F G : Type*} [CommRing F] [Group G] {b : F[G]}
    (hb : b ∈ TauCeti.centralIdempotents F[G]) :
    Representation F (G × G) (Ideal.span ({b} : Set F[G])) := spanBimodRep (.fst G G) (.snd G G) hb

private noncomputable abbrev resBimodSubrep {F G : Type*} [CommRing F] [Group G] (N : Subgroup G)
    {b : F[G]} (hb : b ∈ TauCeti.centralIdempotents F[G]) :
    Representation F (N × N) (Ideal.span ({b} : Set F[G])) :=
  (bimodSubrep hb).comp (N.subtype.prodMap N.subtype)

private noncomputable abbrev twistedSpanRep {F G : Type*} [CommRing F] [Group G]
    (N : Subgroup G) [N.Normal] (t : G) {e' : F[N]} (he' : e' ∈ TauCeti.centralIdempotents F[N]) :
    Representation F (N × N) (Ideal.span ({e'} : Set F[N])) :=
  spanBimodRep ((MulAut.conjNormal t⁻¹).toMonoidHom.comp (.fst N N)) (.snd N N) he'

private theorem exists_bimod_retract {F G : Type*} [Field F] [Group G] [Finite G]
    {b : F[G]} (hb : b ∈ TauCeti.centralIdempotents F[G]) {D : Subgroup G}
    (hbD : b ∈ centralRelTrace F G D) :
    ∃ (σ : (bimodSubrep hb).IntertwiningMap
          (permRep F (H := G × G) (X := (G × G) ⧸ D.map (diagHom G))))
      (μ : (permRep F (H := G × G) (X := (G × G) ⧸ D.map (diagHom G))).IntertwiningMap
          (bimodSubrep hb)),
      μ.comp σ = Representation.IntertwiningMap.id (bimodSubrep hb) := by
  classical
  let _ := Fintype.ofFinite G; let _ : Fintype (G ⧸ D) := Fintype.ofFinite _
  let Δ := D.map (diagHom G); let X := (G × G) ⧸ Δ; let _ := Fintype.ofFinite X
  rcases mem_centralRelTrace_iff_sum_quotient.mp hbD with ⟨c, hcb⟩
  have hb_idem := TauCeti.isIdempotentElem_of_mem_centralIdempotents hb
  let ρP := permRep F (H := G × G) (X := X); let ρB := bimodSubrep hb
  let eqX : G × (G ⧸ D) ≃ X :=
    { toFun := fun p ↦ QuotientGroup.mk (p.1 * Quotient.out p.2, Quotient.out p.2)
      invFun := fun x ↦ Quotient.liftOn' x
        (fun p : G × G ↦ (p.1 * p.2⁻¹, (QuotientGroup.mk p.2 : G ⧸ D))) fun p₁ p₂ hp ↦ by
          rcases Subgroup.mem_map.mp (QuotientGroup.leftRel_apply.mp hp) with ⟨d, hd, hpd⟩
          have hd1 : (d : G) = p₁.1⁻¹ * p₂.1 := congrArg Prod.fst hpd
          have hd2 : (d : G) = p₁.2⁻¹ * p₂.2 := congrArg Prod.snd hpd
          refine Prod.ext ?_ (QuotientGroup.eq.mpr (hd2 ▸ hd))
          rw [show p₂.1 = p₁.1 * d by rw [hd1]; group,
            show p₂.2 = p₁.2 * d by rw [hd2]; group]; group
      left_inv := fun ⟨v, q⟩ ↦
        Prod.ext (mul_inv_cancel_right v (Quotient.out q)) (QuotientGroup.out_eq' q)
      right_inv := fun x ↦ by
        obtain ⟨⟨x₁, x₂⟩, rfl⟩ := QuotientGroup.mk_surjective x
        let q : G ⧸ D := QuotientGroup.mk x₂
        refine QuotientGroup.eq.mpr (Subgroup.mem_map.mpr
          ⟨(Quotient.out q)⁻¹ * x₂, QuotientGroup.eq.mp (QuotientGroup.out_eq' q), ?_⟩)
        exact Prod.ext (by
          change (Quotient.out q)⁻¹ * x₂ = (x₁ * x₂⁻¹ * Quotient.out q)⁻¹ * x₁; group) rfl }
  let μBase (x : X) : Ideal.span ({b} : Set F[G]) := ⟨b * single (eqX.symm x).1 1, by
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self hb_idem,
      ← TauCeti.mul_comm_of_mem_centralIdempotents hb, ← mul_assoc, hb_idem.eq]⟩
  let μLin : (X → F) →ₗ[F] Ideal.span ({b} : Set F[G]) :=
    { toFun := fun f ↦ ∑ x : X, f x • μBase x
      map_add' := fun _ _ ↦ Subtype.ext <| by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ Subtype.ext <| by simp [Finset.smul_sum, mul_smul] }
  have hμ_equiv (g : G × G) (f : X → F) : μLin (ρP g f) = ρB g (μLin f) := by
    change ∑ x : X, f (g⁻¹ • x) • μBase x = ρB g (∑ y : X, f y • μBase y)
    rw [← Equiv.sum_comp (MulAction.toPerm g) fun x : X ↦ f (g⁻¹ • x) • μBase x, map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change f (g⁻¹ • (g • y)) • μBase (g • y) = ρB g (f y • μBase y)
    rw [inv_smul_smul, map_smul]; congr 1; obtain ⟨⟨y₁, y₂⟩, rfl⟩ := QuotientGroup.mk_surjective y
    apply Subtype.ext; change b * single ((g.1 * y₁) * (g.2 * y₂)⁻¹) 1 =
      single g.1 1 * (b * single (y₁ * y₂⁻¹) 1) * single g.2⁻¹ 1
    rw [← mul_assoc (single g.1 1), ← TauCeti.mul_comm_of_mem_centralIdempotents hb (single g.1 1),
      mul_assoc b, single_mul_single, mul_one, mul_assoc b, single_mul_single, mul_one]
    congr 2; group
  let σLin : Ideal.span ({b} : Set F[G]) →ₗ[F] (X → F) :=
    { toFun := fun a x ↦ (a.1 * ((Quotient.out (eqX.symm x).2 : G) • c.1)).coeff (eqX.symm x).1
      map_add' := fun a₁ a₂ ↦ funext fun x ↦ by
        change ((a₁.1 + a₂.1) * _).coeff _ = _; rw [add_mul, coeff_add, Finsupp.add_apply]; rfl
      map_smul' := fun r a ↦ funext fun x ↦ by
        change ((r • a.1) * _).coeff _ = _
        rw [smul_mul_assoc, coeff_smul, Finsupp.smul_apply]; rfl }
  have hσ_equiv (g : G × G) (a : Ideal.span ({b} : Set F[G])) : σLin (ρB g a) = ρP g (σLin a) :=
    funext fun x ↦ by
      obtain ⟨⟨x₁, x₂⟩, rfl⟩ := QuotientGroup.mk_surjective x
      have hc_mk (z : G) : (Quotient.out (QuotientGroup.mk z : G ⧸ D) : G) • c.1 = z • c.1 :=
        (MulAction.smul_eq_quotientOut_smul_of_quotientGroup_mk_eq c rfl).symm
      change ((single g.1 1 * a.1 * single g.2⁻¹ 1) *
          ((Quotient.out (QuotientGroup.mk x₂ : G ⧸ D) : G) • c.1)).coeff (x₁ * x₂⁻¹) =
        (a.1 * ((Quotient.out (QuotientGroup.mk (g.2⁻¹ * x₂) : G ⧸ D) : G) • c.1)).coeff
          ((g.1⁻¹ * x₁) * (g.2⁻¹ * x₂)⁻¹)
      rw [hc_mk x₂, hc_mk (g.2⁻¹ * x₂), mul_assoc (single g.1 1 * a.1),
        show single g.2⁻¹ (1 : F) * (x₂ • c.1) = (g.2⁻¹ • (x₂ • c.1)) * single g.2⁻¹ 1 by
          rw [conj_smul_eq_mul_single_inv, conj_smul_eq_mul_single_inv, inv_inv]
          simp [mul_assoc, single_mul_single],
        ← mul_smul, ← mul_assoc _ _ (single g.2⁻¹ 1), mul_assoc (single g.1 1),
        coeff_single_mul_mul_single]
      congr 1; group
  refine ⟨{ toLinearMap := σLin, isIntertwining' := fun g ↦ LinearMap.ext (hσ_equiv g) },
    { toLinearMap := μLin, isIntertwining' := fun g ↦ LinearMap.ext (hμ_equiv g) },
    Representation.IntertwiningMap.ext <| LinearMap.ext fun a ↦ Subtype.ext ?_⟩
  change (∑ x : X, σLin a x • μBase x).1 = a.1
  rw [← eqX.sum_comp, Fintype.sum_prod_type, Submodule.coe_sum]
  have hv (v : G) : (∑ q : G ⧸ D, σLin a (eqX (v, q)) • μBase (eqX (v, q))).1 =
      b * single v (a.1.coeff v) := by
    rw [Submodule.coe_sum]
    have hterm (q : G ⧸ D) : (σLin a (eqX (v, q)) • μBase (eqX (v, q))).1 =
        (a.1 * ((Quotient.out q : G) • c.1)).coeff v • (b * single v 1) := by
      rw [coe_smul_ideal]
      change (a.1 * ((Quotient.out (eqX.symm (eqX (v, q))).2 : G) • c.1)).coeff
        (eqX.symm (eqX (v, q))).1 • (b * single (eqX.symm (eqX (v, q))).1 1) = _
      rw [eqX.symm_apply_apply]
    simp_rw [hterm, ← Finset.sum_smul, ← Finsupp.finsetSum_apply, ← coeff_sum, ← Finset.mul_sum,
      hcb, (TauCeti.mem_span_singleton_iff_mul_eq_self hb_idem).mp a.2]
    rw [← mul_smul_comm, smul_single', mul_one]
  simp_rw [hv]; rw [← Finset.mul_sum, ← eq_sum_single a.1,
    TauCeti.mul_comm_of_mem_centralIdempotents hb a.1,
    (TauCeti.mem_span_singleton_iff_mul_eq_self hb_idem).mp a.2]

private theorem isLocalRing_end_twistedSpanRep {F G : Type*} [Field F] [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (t : G) {e' : F[N]} (he' : Ring.IsBlockIdempotent e') :
    IsLocalRing (Module.End F[N × N] (twistedSpanRep N t he'.mem_centralIdempotents).asModule) := by
  let ρ := twistedSpanRep N t he'.mem_centralIdempotents
  let he'_cent := he'.mem_centralIdempotents; let he'_idem := he'.isIdempotentElem
  let e'Mem : Ideal.span ({e'} : Set F[N]) := ⟨e', Ideal.mem_span_singleton_self e'⟩
  have hmem_mul (w : Ideal.span ({e'} : Set F[N])) : w.1 * e' = w.1 :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self he'_idem).mp w.2
  have hmul_memR (y : F[N]) : e' * y ∈ Ideal.span ({e'} : Set F[N]) := by
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self he'_idem,
      ← TauCeti.mul_comm_of_mem_centralIdempotents he'_cent, ← mul_assoc, he'_idem.eq]
  have hφ_cent (φ : ρ.IntertwiningMap ρ) : (φ e'Mem).1 ∈ Subalgebra.center F F[N] := by
    rw [Subalgebra.mem_center_iff]; intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [add_mul, mul_add, ha, hb]
    | single n r =>
      let u : N := MulAut.conjNormal t n; have hu : MulAut.conjNormal t⁻¹ u = n := by ext; simp [u]
      have harg : ρ (u, 1) e'Mem = ρ (1, n⁻¹) e'Mem := Subtype.ext <| by
        change single (MulAut.conjNormal t⁻¹ u) 1 * e' * single (1 : N)⁻¹ 1 =
          single (MulAut.conjNormal t⁻¹ 1) 1 * e' * single n⁻¹⁻¹ 1
        simp only [hu, inv_one, map_one, ← one_def, mul_one, one_mul, inv_inv]
        exact (TauCeti.mul_comm_of_mem_centralIdempotents he'_cent (single n 1)).symm
      have heq := ((congrArg (fun w ↦ (φ w).1) harg).symm.trans (congrArg Subtype.val
        (Representation.IntertwiningMap.isIntertwining ρ ρ φ (u, 1) e'Mem))).symm.trans
        (congrArg Subtype.val (Representation.IntertwiningMap.isIntertwining ρ ρ φ (1, n⁻¹) e'Mem))
      change single (MulAut.conjNormal t⁻¹ u) 1 * (φ e'Mem).1 * single (1 : N)⁻¹ 1 =
        single (MulAut.conjNormal t⁻¹ 1) 1 * (φ e'Mem).1 * single n⁻¹⁻¹ 1 at heq
      have hn1 : single n (1 : F) * (φ e'Mem).1 = (φ e'Mem).1 * single n (1 : F) := by
        simpa only [hu, inv_one, map_one, ← one_def, mul_one, one_mul, inv_inv] using heq
      rw [← mul_one r, ← smul_single', smul_mul_assoc, hn1, mul_smul_comm]
  let mulE : F[N] →ₗ[F] Ideal.span ({e'} : Set F[N]) :=
    { toFun := fun y ↦ ⟨e' * y, hmul_memR y⟩, map_add' := fun a b ↦ Subtype.ext (mul_add e' a b)
      map_smul' := fun r y ↦ Subtype.ext (mul_smul_comm r e' y) }
  have hφ_eval (φ : ρ.IntertwiningMap ρ) (w : Ideal.span ({e'} : Set F[N])) :
      (φ w).1 = (φ e'Mem).1 * w.1 := by
    suffices ∀ y : F[N], (φ (mulE y)).1 = (φ e'Mem).1 * y by
      conv_lhs => rw [show w = mulE w.1 from Subtype.ext
        ((TauCeti.mul_comm_of_mem_centralIdempotents he'_cent w.1).trans (hmem_mul w)).symm]
      exact this w.1
    have h1n (x : F[N]) (n : N) (r : F) :
        r • (single (MulAut.conjNormal t⁻¹ 1) 1 * x * single n⁻¹⁻¹ 1) = x * single n r := by
      rw [map_one, ← one_def, one_mul, inv_inv, ← mul_one r, ← smul_single', mul_smul_comm, mul_one]
    intro y; induction y using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero, Submodule.coe_zero, mul_zero]
    | add a b ha hb => rw [map_add, map_add, Submodule.coe_add, ha, hb, mul_add]
    | single n r =>
      rw [show mulE (single n r) = r • ρ (1, n⁻¹) e'Mem from Subtype.ext (h1n e' n r).symm,
        map_smul, coe_smul_ideal,
        Representation.IntertwiningMap.isIntertwining ρ ρ φ (1, n⁻¹) e'Mem]
      exact h1n (φ e'Mem).1 n r
  let eqvInt : ρ.IntertwiningMap ρ ≃+* he'.isIdempotentElem_centerElem.Corner :=
    { toFun := fun φ ↦ ⟨⟨(φ e'Mem).1, hφ_cent φ⟩, by
        rw [Subsemigroup.mem_corner_iff he'.isIdempotentElem_centerElem]
        have h1 := hmem_mul (φ e'Mem)
        exact ⟨Subtype.ext ((TauCeti.mul_comm_of_mem_centralIdempotents he'_cent _).trans h1),
          Subtype.ext h1⟩⟩
      invFun := fun c ↦
        { toLinearMap :=
            { toFun := fun w ↦ ⟨c.1.1 * w.1, by
                rw [TauCeti.mem_span_singleton_iff_mul_eq_self he'_idem, mul_assoc, hmem_mul w]⟩
              map_add' := fun w₁ w₂ ↦ Subtype.ext (mul_add c.1.1 w₁.1 w₂.1)
              map_smul' := fun r w ↦ Subtype.ext (mul_smul_comm r c.1.1 w.1) }
          isIntertwining' := fun uv ↦ LinearMap.ext fun w ↦ Subtype.ext <| by
            change c.1.1 * (single (MulAut.conjNormal t⁻¹ uv.1) 1 * w.1 * single uv.2⁻¹ 1) =
              single (MulAut.conjNormal t⁻¹ uv.1) 1 * (c.1.1 * w.1) * single uv.2⁻¹ 1
            rw [← mul_assoc (single _ 1) c.1.1 w.1,
              Subalgebra.mem_center_iff.mp c.1.2 (single (MulAut.conjNormal t⁻¹ uv.1) 1)]
            simp only [mul_assoc] }
      left_inv := fun φ ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun w ↦
        Subtype.ext (hφ_eval φ w).symm
      right_inv := fun c ↦ Subtype.ext <| Subtype.ext <| congrArg Subtype.val
        ((Subsemigroup.mem_corner_iff he'.isIdempotentElem_centerElem).mp c.2).2
      map_mul' := fun φ₁ φ₂ ↦ Subtype.ext <| Subtype.ext <| hφ_eval φ₁ (φ₂ e'Mem)
      map_add' := fun _ _ ↦ Subtype.ext <| Subtype.ext rfl }
  have : IsLocalRing he'.isIdempotentElem_centerElem.Corner := he'.isLocalRing_centerCorner
  exact ((Representation.IntertwiningMap.equivAlgEnd (ρ := ρ)).symm.toRingEquiv.trans
    eqvInt).symm.isLocalRing

private theorem eq_one_of_isIdempotentElem_of_ne_zero {R : Type*} [Ring R] [IsLocalRing R]
    {e : R} (he : IsIdempotentElem e) (hne : e ≠ 0) : e = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := e) (b := 1 - e) (add_sub_cancel e 1) with
    ⟨u, hu⟩ | ⟨u, hu⟩
  · exact u.mul_right_inj.mp (by rw [hu, he.eq, mul_one])
  · exact (hne (u.mul_left_inj.mp (by rw [hu, he.mul_one_sub_self, zero_mul]))).elim

private noncomputable def cosetSlice {F G : Type*} [CommRing F] [Group G] (N : Subgroup G)
    [Fintype N] (t : G) : F[G] →ₗ[F] F[N] where
  toFun x := ∑ n : N, single n (x.coeff (t * (n : G)))
  map_add' _ _ := by simp only [coeff_add, Finsupp.add_apply, single_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [coeff_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
      smul_single']

@[simp]
private theorem coeff_cosetSlice {F G : Type*} [CommRing F] [Group G] (N : Subgroup G) [Fintype N]
    (t : G) (x : F[G]) (n : N) : (cosetSlice N t x).coeff n = x.coeff (t * (n : G)) := by
  classical
  change (∑ m : N, single m (x.coeff (t * (m : G)))).coeff n = _
  simp [coeff_sum, coeff_single, Finsupp.single_apply]

private theorem cosetSlice_bimod {F G : Type*} [CommRing F] [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [Fintype N] (t : G) (uv : N × N) (x : F[G]) :
    cosetSlice N t (single (uv.1 : G) 1 * x * single (uv.2 : G)⁻¹ 1) =
      single (MulAut.conjNormal t⁻¹ uv.1) 1 * cosetSlice N t x * single uv.2⁻¹ 1 := by
  ext n; rw [coeff_cosetSlice, coeff_single_mul_mul_single, coeff_single_mul_mul_single,
    coeff_cosetSlice, inv_inv]
  congr 1; simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]; group

private theorem exists_coset_orbit_resolution {F G : Type*} [Field F] [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)] [DecidableEq F[N]] {b : F[G]}
    (hb : Ring.IsBlockIdempotent b) {e : F[N]} (he : Ring.IsBlockIdempotent e)
    (hbe : b * conjOrbitSum (mapDomain N.subtype e) = b) :
    let S_O : Finset F[N] := Finset.univ.image (fun g : G ↦ domCongr F F (MulAut.conjNormal g) e)
    ∃ (hSO : ∀ e' : S_O, Ring.IsBlockIdempotent e'.1)
      (jInt : ∀ (q : G ⧸ N) (e' : S_O),
        (twistedSpanRep N (Quotient.out q) (hSO e').mem_centralIdempotents).IntertwiningMap
          (resBimodSubrep N hb.mem_centralIdempotents))
      (pInt : ∀ (q : G ⧸ N) (e' : S_O),
        (resBimodSubrep N hb.mem_centralIdempotents).IntertwiningMap
          (twistedSpanRep N (Quotient.out q) (hSO e').mem_centralIdempotents)),
      ∀ a : Ideal.span ({b} : Set F[G]),
        ∑ p : (G ⧸ N) × S_O, jInt p.1 p.2 (pInt p.1 p.2 a) = a := by
  intro S_O; classical
  let _ := Fintype.ofFinite N; let ρBN := resBimodSubrep N hb.mem_centralIdempotents
  have hSO (e' : S_O) : Ring.IsBlockIdempotent e'.1 := by
    rcases Finset.mem_image.mp e'.2 with ⟨g, -, hg⟩
    exact hg ▸ he.map (domCongr F F (MulAut.conjNormal g)).toRingEquiv
  let ρM (q : G ⧸ N) (e' : S_O) :=
    twistedSpanRep N (Quotient.out q) (hSO e').mem_centralIdempotents
  let jInt (q : G ⧸ N) (e' : S_O) : (ρM q e').IntertwiningMap ρBN :=
    { toLinearMap :=
        { toFun := fun w ↦ ⟨b * (single (Quotient.out q) 1 * mapDomain N.subtype w.1), by
            rw [TauCeti.mem_span_singleton_iff_mul_eq_self hb.isIdempotentElem,
              ← TauCeti.mul_comm_of_mem_centralIdempotents hb.mem_centralIdempotents,
              ← mul_assoc, hb.isIdempotentElem.eq]⟩
          map_add' := fun w₁ w₂ ↦ Subtype.ext <| by
            change b * (single _ 1 * mapDomain N.subtype (w₁.1 + w₂.1)) =
              b * (single _ 1 * mapDomain N.subtype w₁.1) +
                b * (single _ 1 * mapDomain N.subtype w₂.1)
            rw [mapDomain_add, mul_add, mul_add]
          map_smul' := fun r w ↦ Subtype.ext <| by
            change b * (single _ 1 * mapDomain N.subtype (r • w.1)) =
              r • (b * (single _ 1 * mapDomain N.subtype w.1))
            rw [mapDomain_smul_of, mul_smul_comm, mul_smul_comm] }
      isIntertwining' := fun uv ↦ LinearMap.ext fun w ↦ Subtype.ext <| by
        change b * (single (Quotient.out q) 1 * mapDomain N.subtype
          (single (MulAut.conjNormal (Quotient.out q)⁻¹ uv.1) 1 * w.1 * single uv.2⁻¹ 1)) =
          single (uv.1 : G) 1 * (b * (single (Quotient.out q) 1 * mapDomain N.subtype w.1)) *
            single (uv.2 : G)⁻¹ 1
        rw [mapDomain_mul, mapDomain_mul, mapDomain_single, mapDomain_single]
        simp only [Subgroup.coe_subtype]
        have hcomm_t : single (Quotient.out q) (1 : F) *
            single ((MulAut.conjNormal (Quotient.out q)⁻¹ uv.1 : N) : G) 1 =
            single (uv.1 : G) 1 * single (Quotient.out q) 1 := by
          simp only [single_mul_single, mul_one, MulAut.conjNormal_apply]; congr 1; group
        rw [← mul_assoc (single (Quotient.out q) 1), ← mul_assoc (single (Quotient.out q) 1),
          hcomm_t, ← mul_assoc (single (uv.1 : G) 1),
          ← TauCeti.mul_comm_of_mem_centralIdempotents hb.mem_centralIdempotents
              (single (uv.1 : G) 1)]
        simp only [mul_assoc, Subgroup.coe_inv] }
  let pInt (q : G ⧸ N) (e' : S_O) : ρBN.IntertwiningMap (ρM q e') :=
    { toLinearMap :=
        { toFun := fun a ↦ ⟨cosetSlice N (Quotient.out q) a.1 * e'.1,
            Submodule.smul_mem _ _ (Ideal.mem_span_singleton_self e'.1)⟩
          map_add' := fun a₁ a₂ ↦ Subtype.ext <| by
            change cosetSlice N _ (a₁.1 + a₂.1) * e'.1 =
              cosetSlice N _ a₁.1 * e'.1 + cosetSlice N _ a₂.1 * e'.1
            rw [map_add, add_mul]
          map_smul' := fun r a ↦ Subtype.ext <| by
            change cosetSlice N _ (r • a.1) * e'.1 = r • (cosetSlice N _ a.1 * e'.1)
            rw [map_smul, smul_mul_assoc] }
      isIntertwining' := fun uv ↦ LinearMap.ext fun a ↦ Subtype.ext <| by
        change cosetSlice N (Quotient.out q) (single (uv.1 : G) 1 * a.1 * single (uv.2 : G)⁻¹ 1) *
          e'.1 = single (MulAut.conjNormal (Quotient.out q)⁻¹ uv.1) 1 *
            (cosetSlice N (Quotient.out q) a.1 * e'.1) * single uv.2⁻¹ 1
        rw [cosetSlice_bimod, mul_assoc (single _ 1 * _),
          ← TauCeti.mul_comm_of_mem_centralIdempotents (hSO e').mem_centralIdempotents,
          ← mul_assoc (single _ 1 * _), mul_assoc (single _ 1)] }
  refine ⟨hSO, jInt, pInt, fun a ↦ Subtype.ext ?_⟩
  rw [Fintype.sum_prod_type, Submodule.coe_sum]; simp_rw [Submodule.coe_sum]
  have hinner (q : G ⧸ N) : ∑ e' : S_O, (jInt q e' (pInt q e' a)).1 =
      b * ((single (Quotient.out q) 1 * mapDomain N.subtype (cosetSlice N (Quotient.out q) a.1)) *
        conjOrbitSum (mapDomain N.subtype e)) := by
    change ∑ e' : S_O, b * (single (Quotient.out q) 1 *
      mapDomain N.subtype (cosetSlice N (Quotient.out q) a.1 * e'.1)) = _
    have hmul_e' (e' : S_O) : single (Quotient.out q) (1 : F) *
        mapDomain N.subtype (cosetSlice N (Quotient.out q) a.1 * e'.1) =
        (single (Quotient.out q) 1 * mapDomain N.subtype (cosetSlice N (Quotient.out q) a.1)) *
          mapDomainRingHom F N.subtype e'.1 := by
      rw [mapDomain_mul, mul_assoc, mapDomainRingHom_apply]
    simp_rw [hmul_e']
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← map_sum, mapDomainRingHom_apply,
      Finset.sum_coe_sort S_O (fun y ↦ y), ← conjOrbitSum_mapDomain_eq_mapDomain_sum N e]
  simp_rw [hinner]; rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hcoset : ∑ q : G ⧸ N, single (Quotient.out q) (1 : F) *
      mapDomain N.subtype (cosetSlice N (Quotient.out q) a.1) = a.1 := by
    have hq_exp (q : G ⧸ N) : single (Quotient.out q) (1 : F) *
        mapDomain N.subtype (cosetSlice N (Quotient.out q) a.1) =
        ∑ n : N, single (Quotient.out q * (n : G)) (a.1.coeff (Quotient.out q * (n : G))) := by
      change single (Quotient.out q) (1 : F) * mapDomainRingHom F N.subtype
        (∑ n : N, single n (a.1.coeff (Quotient.out q * (n : G)))) = _
      rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mapDomainRingHom_apply, mapDomain_single, single_mul_single, one_mul]; rfl
    simp_rw [hq_exp]; rw [← Fintype.sum_prod_type']
    let cosetEquiv : (G ⧸ N) × N ≃ G :=
      { toFun := fun p ↦ Quotient.out p.1 * (p.2 : G)
        invFun := fun g ↦ (QuotientGroup.mk g, ⟨(Quotient.out (QuotientGroup.mk g))⁻¹ * g,
          QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk g))⟩)
        left_inv := fun ⟨q, n⟩ ↦ by
          have hmk : (QuotientGroup.mk (Quotient.out q * (n : G)) : G ⧸ N) = q := by
            nth_rw 2 [← QuotientGroup.out_eq' q]; exact QuotientGroup.eq.mpr
              (by rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]; exact N.inv_mem n.2)
          exact Prod.ext hmk (Subtype.ext (by
            change (Quotient.out (QuotientGroup.mk (Quotient.out q * (n : G))))⁻¹ *
              (Quotient.out q * (n : G)) = (n : G)
            rw [hmk]; group))
        right_inv := fun g ↦ by dsimp only; group }
    exact (cosetEquiv.sum_comp (fun g : G ↦ single g (a.1.coeff g))).trans (eq_sum_single a.1).symm
  rw [hcoset, ← mul_assoc, TauCeti.mul_comm_of_mem_centralIdempotents hb.mem_centralIdempotents,
    mul_assoc, hbe, (TauCeti.mem_span_singleton_iff_mul_eq_self hb.isIdempotentElem).mp a.2]

private theorem exists_twistedSpanRep_retract {F G : Type*} [Field F] [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] {b : F[G]} (hb : Ring.IsBlockIdempotent b) {e : F[N]}
    (he : Ring.IsBlockIdempotent e) (hbe : b * conjOrbitSum (mapDomain N.subtype e) = b) :
    ∃ (t₀ g₀ : G)
      (j₀ : (twistedSpanRep N t₀
          (he.map (domCongr F F (MulAut.conjNormal g₀)).toRingEquiv).mem_centralIdempotents
        ).IntertwiningMap (resBimodSubrep N hb.mem_centralIdempotents))
      (q₀ : (resBimodSubrep N hb.mem_centralIdempotents).IntertwiningMap
        (twistedSpanRep N t₀
          (he.map (domCongr F F (MulAut.conjNormal g₀)).toRingEquiv).mem_centralIdempotents)),
      q₀.comp j₀ = Representation.IntertwiningMap.id _ := by
  classical
  let _ := Fintype.ofFinite G; let _ : Fintype (G ⧸ N) := Fintype.ofFinite _
  obtain ⟨hSO_blk, jInt, pInt, hsum_jp⟩ := exists_coset_orbit_resolution N hb he hbe
  let ρBN := resBimodSubrep N hb.mem_centralIdempotents
  let S_O : Finset F[N] := Finset.univ.image (fun g : G ↦ domCongr F F (MulAut.conjNormal g) e)
  let ρM (q : G ⧸ N) (e' : S_O) :=
    twistedSpanRep N (Quotient.out q) (hSO_blk e').mem_centralIdempotents
  let _ : Module.Finite F F[G] := .of_basis (basis G F)
  have : Module.Finite F ρBN.asModule := .equiv ρBN.asModuleEquiv.symm
  have : IsArtinian F[N × N] ρBN.asModule := isArtinian_of_tower F inferInstance
  have : IsNoetherian F[N × N] ρBN.asModule := isNoetherian_of_tower F inferInstance
  have : Nontrivial ρBN.asModule := ρBN.asModuleEquiv.symm.toEquiv.nontrivial_congr.mpr
    ⟨0, ⟨b, Ideal.mem_span_singleton_self b⟩, fun h ↦ hb.ne_zero (congrArg Subtype.val h).symm⟩
  obtain ⟨U, Q, hUQ, hU_ind⟩ :=
    TauCeti.exists_isCompl_isIndecomposableModule (A := F[N × N]) (M := ρBN.asModule)
  have : IsLocalRing (Module.End F[N × N] U) := TauCeti.isLocalRing_end_of_isIndecomposable
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩) hU_ind
  let ιU : U →ₗ[F[N × N]] ρBN.asModule := U.subtype
  let πU : ρBN.asModule →ₗ[F[N × N]] U := U.projectionOnto Q hUQ
  let jMod (p : (G ⧸ N) × S_O) : (ρM p.1 p.2).asModule →ₗ[F[N × N]] ρBN.asModule :=
    Representation.IntertwiningMap.equivLinearMapAsModule (ρM p.1 p.2) ρBN (jInt p.1 p.2)
  let pMod (p : (G ⧸ N) × S_O) : ρBN.asModule →ₗ[F[N × N]] (ρM p.1 p.2).asModule :=
    Representation.IntertwiningMap.equivLinearMapAsModule ρBN (ρM p.1 p.2) (pInt p.1 p.2)
  have hsum_endU : ∑ p : (G ⧸ N) × S_O,
      (πU ∘ₗ jMod p ∘ₗ pMod p ∘ₗ ιU : Module.End F[N × N] U) = 1 := LinearMap.ext fun u ↦ by
    change (∑ p : (G ⧸ N) × S_O, πU ∘ₗ jMod p ∘ₗ pMod p ∘ₗ ιU) u = u
    rw [LinearMap.sum_apply]; simp only [LinearMap.comp_apply]
    rw [← map_sum, show ∑ p : (G ⧸ N) × S_O, jMod p (pMod p (ιU u)) = ιU u from
      ρBN.asModuleEquiv.injective (by
        change ρBN.asModuleEquiv (∑ p : (G ⧸ N) × S_O, jMod p (pMod p (ιU u))) =
          ρBN.asModuleEquiv (ιU u)
        rw [map_sum]; exact hsum_jp (ρBN.asModuleEquiv (ιU u)))]
    exact Submodule.projectionOnto_apply_left hUQ u
  obtain ⟨p₀, -, uEnd, huEnd⟩ := IsLocalRing.exists_of_isUnit_sum (s := Finset.univ)
    (h := hsum_endU.symm ▸ isUnit_one)
  have : IsLocalRing (Module.End F[N × N] (ρM p₀.1 p₀.2).asModule) :=
    isLocalRing_end_twistedSpanRep N (Quotient.out p₀.1) (hSO_blk p₀.2)
  let f₀ : (ρM p₀.1 p₀.2).asModule →ₗ[F[N × N]] U := πU ∘ₗ jMod p₀
  let g₀ : U →ₗ[F[N × N]] (ρM p₀.1 p₀.2).asModule := pMod p₀ ∘ₗ ιU
  let uInv : Module.End F[N × N] U := (uEnd⁻¹ : (Module.End F[N × N] U)ˣ)
  have hfg₀ : (f₀ ∘ₗ g₀ : Module.End F[N × N] U) = uEnd := huEnd.symm
  let ψ : Module.End F[N × N] (ρM p₀.1 p₀.2).asModule := g₀ ∘ₗ uInv ∘ₗ f₀
  have hψ_idem : IsIdempotentElem ψ := by
    have hmid : uInv ∘ₗ (f₀ ∘ₗ g₀) ∘ₗ uInv = uInv := by
      change uInv * ((f₀ ∘ₗ g₀) * uInv) = uInv; rw [hfg₀, Units.mul_inv, mul_one]
    calc ψ * ψ = g₀ ∘ₗ (uInv ∘ₗ (f₀ ∘ₗ g₀) ∘ₗ uInv) ∘ₗ f₀ := by ext; simp [ψ, LinearMap.comp_apply]
      _ = ψ := by rw [hmid]
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
    have := hU_ind.nontrivial
    exact uEnd.ne_zero <| by
      calc (uEnd : Module.End F[N × N] U) = uEnd * uInv * uEnd := by
              dsimp [uInv]; rw [Units.mul_inv, one_mul]
        _ = f₀ ∘ₗ ψ ∘ₗ g₀ := by rw [← hfg₀]; ext; simp [ψ, LinearMap.comp_apply]
        _ = 0 := by rw [h0]; simp
  have hq_j : (g₀ ∘ₗ uInv ∘ₗ πU) ∘ₗ jMod p₀ = LinearMap.id :=
    eq_one_of_isIdempotentElem_of_ne_zero hψ_idem hψ_ne
  let qInt : ρBN.IntertwiningMap (ρM p₀.1 p₀.2) :=
    (Representation.IntertwiningMap.equivLinearMapAsModule ρBN (ρM p₀.1 p₀.2)).symm
      (g₀ ∘ₗ uInv ∘ₗ πU)
  rcases p₀ with ⟨q₀, ⟨e', he'_mem⟩⟩; rcases Finset.mem_image.mp he'_mem with ⟨g_orb, -, rfl⟩
  exact ⟨Quotient.out q₀, g_orb, jInt q₀ ⟨_, he'_mem⟩, qInt,
    Representation.IntertwiningMap.ext <| LinearMap.ext fun w ↦
      congrArg (ρM q₀ ⟨_, he'_mem⟩).asModuleEquiv
        (LinearMap.congr_fun hq_j ((ρM q₀ ⟨_, he'_mem⟩).asModuleEquiv.symm w))⟩

private theorem orbitSum_mem_centralRelTrace {F N X : Type*} [CommRing F] [Group N] [Finite N]
    [Fintype X] [DecidableEq X] [MulAction N X] [DecidableEq (Quotient (MulAction.orbitRel N X))]
    {M : Submodule F F[N]} (β : (X → F) →ₗ[F] M)
    (hβ : ∀ (n : N) (f : X → F), (β (permRep F n f)).1 = n • (β f).1) (fX : X → F)
    (o : Quotient (MulAction.orbitRel N X)) :
    (β (∑ x ∈ Finset.univ.filter (fun x : X ↦ Quotient.mk (MulAction.orbitRel N X) x = o),
      Pi.single (M := fun _ : X ↦ F) x (fX (Quotient.out o)))).1 ∈
        centralRelTrace F N (MulAction.stabilizer N (Quotient.out o)) := by
  let R := MulAction.stabilizer N (Quotient.out o); let _ : Fintype (N ⧸ R) := Fintype.ofFinite _
  let baseVec : X → F := Pi.single (M := fun _ : X ↦ F) (Quotient.out o) (fX (Quotient.out o))
  have hsum_orb : ∑ x ∈ Finset.univ.filter (fun x : X ↦ Quotient.mk _ x = o),
      Pi.single (M := fun _ : X ↦ F) x (fX (Quotient.out o)) =
        ∑ r : N ⧸ R, permRep F (Quotient.out r : N) baseVec := by
    symm
    refine Finset.sum_bij (fun r _ ↦ (Quotient.out r : N) • Quotient.out o)
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Quotient.sound (show MulAction.orbitRel N X _ _ from ⟨Quotient.out r, rfl⟩)).trans
          (Quotient.out_eq o)⟩)
      (fun r₁ _ r₂ _ h ↦ ?_) (fun x hx ↦ ?_) (fun r _ ↦ permRep_single (Quotient.out r : N) _ _)
    · rw [← QuotientGroup.out_eq' r₁, ← QuotientGroup.out_eq' r₂]
      exact QuotientGroup.eq.mpr
        (MulAction.mem_stabilizer_iff.mpr (by rw [mul_smul, inv_smul_eq_iff]; exact h.symm))
    · rcases Quotient.exact ((Finset.mem_filter.mp hx).2.trans (Quotient.out_eq o).symm) with
        ⟨n, rfl⟩
      let r : N ⧸ R := QuotientGroup.mk n
      refine ⟨r, Finset.mem_univ _, ?_⟩
      calc (Quotient.out r : N) • Quotient.out o
          = (Quotient.out r : N) • (((Quotient.out r)⁻¹ * n) • Quotient.out o) := by
              rw [MulAction.mem_stabilizer_iff.mp (QuotientGroup.eq.mp (QuotientGroup.out_eq' r))]
        _ = n • Quotient.out o := by rw [← mul_smul]; group
  rw [hsum_orb, map_sum, Submodule.coe_sum]
  have hw₀_fix : (β baseVec).1 ∈ MulAction.fixedPointsSubmodule F F[N] R :=
    MulAction.mem_fixedPointsSubmodule_iff.mpr fun u ↦ by
      have h1 := hβ u.1 baseVec
      rwa [show permRep F u.1 baseVec = baseVec by
        dsimp only [baseVec]; rw [permRep_single, MulAction.mem_stabilizer_iff.mp u.2],
        eq_comm] at h1
  exact mem_centralRelTrace_iff_sum_quotient.mpr
    ⟨⟨(β baseVec).1, hw₀_fix⟩, Finset.sum_congr rfl fun r _ ↦ (hβ (Quotient.out r) baseVec).symm⟩

section DefectGroupCover

variable {F : Type u} {G : Type v} [Field F] [Group G] [Finite G] (N : Subgroup G)

/-- **Normal-subgroup defect lower bound**: if $b \in \mathrm{Bl}(G)$ covers the $G$-orbit of
$e \in \mathrm{Bl}(N)$ ($b \cdot e_{\mathcal{O}} = b$), then $|D_e| \le |D_B|$. -/
theorem natCard_defectGroup_le_of_mul_conjOrbitSum_eq [N.Normal] {b : F[G]}
    (hb : Ring.IsBlockIdempotent b)
    {e : F[N]} (he : Ring.IsBlockIdempotent e)
    (hbe : b * conjOrbitSum (mapDomain N.subtype e) = b)
    {D_B : Subgroup G} (hDB : IsDefectGroup b D_B) {D_e : Subgroup N} (hDe : IsDefectGroup e D_e) :
    Nat.card D_e ≤ Nat.card D_B := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite N
  let X := (G × G) ⧸ D_B.map (diagHom G); let _ := Fintype.ofFinite X
  obtain ⟨σInt, μInt, hμσ⟩ := exists_bimod_retract hb.mem_centralIdempotents hDB.1
  obtain ⟨t₀, g₀_orb, j₀, q₀, hqj⟩ := exists_twistedSpanRep_retract N hb he hbe
  let ιNN : N × N →* G × G := N.subtype.prodMap N.subtype
  let ρBN := resBimodSubrep N hb.mem_centralIdempotents
  let ρPN : Representation F (N × N) (X → F) := (permRep F (H := G × G) (X := X)).comp ιNN
  let σN : ρBN.IntertwiningMap ρPN := ⟨σInt.toLinearMap, fun uv ↦ σInt.isIntertwining' (ιNN uv)⟩
  let μN : ρPN.IntertwiningMap ρBN := ⟨μInt.toLinearMap, fun uv ↦ μInt.isIntertwining' (ιNN uv)⟩
  let e' : F[N] := domCongr F F (MulAut.conjNormal g₀_orb) e
  have he' : Ring.IsBlockIdempotent e' :=
    he.map (domCongr F F (MulAut.conjNormal g₀_orb)).toRingEquiv
  let ρM₀ := twistedSpanRep N t₀ he'.mem_centralIdempotents
  let αInt : ρM₀.IntertwiningMap ρPN := σN.comp j₀; let βInt : ρPN.IntertwiningMap ρM₀ := q₀.comp μN
  have hβα_app (w : Ideal.span ({e'} : Set F[N])) : βInt (αInt w) = w :=
    (congrArg q₀ (congrArg (fun f : (bimodSubrep hb.mem_centralIdempotents).IntertwiningMap _ ↦
      f (j₀ w)) hμσ)).trans (congrArg (fun f : ρM₀.IntertwiningMap _ ↦ f w) hqj)
  have hDe' := (isDefectGroup_domCongr_iff (MulAut.conjNormal g₀_orb)).mpr hDe
  let δ : N →* N × N := MonoidHom.prod (MulAut.conjNormal t₀).toMonoidHom (MonoidHom.id N)
  have hρM_δ (n : N) (w : Ideal.span ({e'} : Set F[N])) : (ρM₀ (δ n) w).1 = n • w.1 := by
    change single (MulAut.conjNormal t₀⁻¹ (MulAut.conjNormal t₀ n)) 1 * w.1 * single n⁻¹ 1 = n • w.1
    rw [show MulAut.conjNormal t₀⁻¹ (MulAut.conjNormal t₀ n) = n by ext; simp,
      conj_smul_eq_mul_single_inv]
  let e'Mem : Ideal.span ({e'} : Set F[N]) := ⟨e', Ideal.mem_span_singleton_self e'⟩
  have he'_fix (n : N) : ρM₀ (δ n) e'Mem = e'Mem := Subtype.ext <| by
    rw [hρM_δ]
    have hfix : e' ∈ MulAction.fixedPointsSubmodule F F[N] (⊤ : Subgroup N) :=
      (fixedPointsSubmodule_top_eq_center (k := F) (G := N)).symm ▸
        (he'.mem_center_subalgebra : e' ∈ (Subalgebra.center F F[N]).toSubmodule)
    exact hfix ⟨n, Subgroup.mem_top n⟩
  let _ : MulAction N X := MulAction.compHom X (ιNN.comp δ)
  have hperm_eq (n : N) (g : X → F) : permRep F n g = ρPN (δ n) g := funext fun y ↦ by
    change g (((ιNN.comp δ) n⁻¹) • y) = g (((ιNN.comp δ) n)⁻¹ • y); rw [map_inv]
  let fX : X → F := αInt e'Mem
  have hfX_inv (n : N) (x : X) : fX (n • x) = fX x := by
    have h1 := Representation.IntertwiningMap.isIntertwining _ _ αInt (δ n) e'Mem
    rw [he'_fix n, ← hperm_eq] at h1
    have h2 : fX (n • x) = fX (n⁻¹ • (n • x)) := congrFun h1 (n • x)
    rwa [inv_smul_smul] at h2
  let orbN : X → Quotient (MulAction.orbitRel N X) := Quotient.mk _
  let _ : Fintype (Quotient (MulAction.orbitRel N X)) := Fintype.ofFinite _
  have hfX_decomp : fX = ∑ o : Quotient (MulAction.orbitRel N X),
      ∑ x ∈ Finset.univ.filter (fun x : X ↦ orbN x = o),
        Pi.single (M := fun _ : X ↦ F) x (fX (Quotient.out o)) := by
    conv_lhs => rw [(Finset.univ_sum_single fX).symm]
    rw [← Finset.sum_fiberwise_of_maps_to (g := orbN) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
    rcases Quotient.exact ((Finset.mem_filter.mp hx).2.trans (Quotient.out_eq o).symm) with
      ⟨n, rfl⟩
    rw [hfX_inv n (Quotient.out o)]
  let R_orb (o : Quotient (MulAction.orbitRel N X)) : Subgroup N :=
    MulAction.stabilizer N (Quotient.out o)
  have hβ_smul (n : N) (g : X → F) :
      (βInt.toLinearMap (permRep F n g)).1 = n • (βInt.toLinearMap g).1 := by
    rw [hperm_eq]; exact (congrArg Subtype.val
      (Representation.IntertwiningMap.isIntertwining _ _ βInt (δ n) g)).trans (hρM_δ n (βInt g))
  have horb_trace (o : Quotient (MulAction.orbitRel N X)) := orbitSum_mem_centralRelTrace
    (M := (Ideal.span ({e'} : Set F[N])).restrictScalars F) βInt.toLinearMap hβ_smul fX o
  have he'_sum : e' = ∑ o : Quotient (MulAction.orbitRel N X),
      (βInt (∑ x ∈ Finset.univ.filter (fun x : X ↦ orbN x = o),
        Pi.single (M := fun _ : X ↦ F) x (fX (Quotient.out o)))).1 := by
    refine (congrArg Subtype.val (hβα_app e'Mem)).symm.trans ?_
    conv_lhs => rw [show αInt e'Mem = fX from rfl, hfX_decomp]
    rw [map_sum, Submodule.coe_sum]
  let A' := he'.isIdempotentElem_centerElem.Corner
  have : IsLocalRing A' := he'.isLocalRing_centerCorner
  let zTerm (o : Quotient (MulAction.orbitRel N X)) : F[N] :=
    e' * (βInt (∑ x ∈ Finset.univ.filter (fun x : X ↦ orbN x = o),
      Pi.single (M := fun _ : X ↦ F) x (fX (Quotient.out o)))).1
  have hzTerm_trace (o : Quotient (MulAction.orbitRel N X)) :
      zTerm o ∈ centralRelTrace F N (R_orb o) :=
    mul_mem_centralRelTrace_of_mem_center_left he'.mem_center_subalgebra (horb_trace o)
  let cTerm (o : Quotient (MulAction.orbitRel N X)) : A' :=
    ⟨⟨zTerm o, centralRelTrace_le_center (hzTerm_trace o)⟩, by
      rw [Subsemigroup.mem_corner_iff he'.isIdempotentElem_centerElem]
      have hL : e' * zTerm o = zTerm o := by
        dsimp [zTerm]; rw [← mul_assoc, he'.isIdempotentElem.eq]
      exact ⟨Subtype.ext hL, Subtype.ext
        ((TauCeti.mul_comm_of_mem_centralIdempotents he'.mem_centralIdempotents _).symm.trans hL)⟩⟩
  have h1_A' : ∑ o : Quotient (MulAction.orbitRel N X), cTerm o = (1 : A') := by
    apply Subtype.ext; apply Subtype.ext
    have h2 : (∑ o, cTerm o : A').1 = ∑ o, (cTerm o).1 := by
      induction (Finset.univ : Finset (Quotient (MulAction.orbitRel N X))) using
        Finset.induction_on with
      | empty => exact IsIdempotentElem.Corner.val_zero
      | insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, IsIdempotentElem.Corner.val_add, ih]
    rw [(congrArg Subtype.val h2).trans (map_sum (Subalgebra.center F F[N]).val _ _)]
    change ∑ o, zTerm o = e'; dsimp only [zTerm]
    rw [← Finset.mul_sum, ← he'_sum, he'.isIdempotentElem.eq]
  obtain ⟨o₀, -, vUnit, hvUnit⟩ := IsLocalRing.exists_of_isUnit_sum (s := Finset.univ)
    (h := h1_A'.symm ▸ isUnit_one)
  have he'_in_Ro₀ : e' ∈ centralRelTrace F N (R_orb o₀) := by
    have hval1 : (↑vUnit⁻¹ : A').1.1 * zTerm o₀ = e' := congrArg (fun x : A' ↦ x.1.1)
      (by rw [← hvUnit, Units.inv_mul] : (↑vUnit⁻¹ : A') * cTerm o₀ = 1)
    exact hval1 ▸ mul_mem_centralRelTrace_of_mem_center_left (↑vUnit⁻¹ : A').1.2 (hzTerm_trace o₀)
  obtain ⟨n₀, hn₀_le⟩ := (he'.mem_centralRelTrace_iff_isSubconjugate hDe' (R_orb o₀)).mp he'_in_Ro₀
  have hcard_le_R : Nat.card D_e ≤ Nat.card (R_orb o₀) :=
    (Subgroup.card_map_of_injective (MulAut.conjNormal g₀_orb).injective).symm.trans_le
      ((Nat.card_congr ((MulAut.conj n₀).subgroupMap _).toEquiv).trans_le
        (Subgroup.card_le_of_le hn₀_le))
  rcases QuotientGroup.mk_surjective (Quotient.out o₀) with ⟨⟨g₁, g₂⟩, hg₁₂⟩
  have hmem_DB (u : R_orb o₀) : g₂⁻¹ * (u.1 : G) * g₂ ∈ D_B := by
    have hstab : u.1 • (QuotientGroup.mk (g₁, g₂) : X) = QuotientGroup.mk (g₁, g₂) := by
      rw [hg₁₂]; exact MulAction.mem_stabilizer_iff.mp u.2
    rcases Subgroup.mem_map.mp (QuotientGroup.eq.mp hstab.symm) with ⟨d, hdB, hd_eq⟩
    have hsnd := congrArg Prod.snd hd_eq; dsimp [diagHom, ιNN, δ] at hsnd
    rw [← mul_assoc] at hsnd; rwa [← hsnd]
  exact hcard_le_R.trans <|
    Nat.card_le_card_of_injective (fun u : R_orb o₀ ↦ (⟨g₂⁻¹ * (u.1 : G) * g₂, hmem_DB u⟩ : D_B))
      fun u₁ u₂ h ↦ Subtype.ext <| Subtype.ext <| by
        have h1 : g₂⁻¹ * (u₁.1 : G) * g₂ = g₂⁻¹ * (u₂.1 : G) * g₂ := congrArg Subtype.val h
        calc (u₁.1 : G) = g₂ * (g₂⁻¹ * (u₁.1 : G) * g₂) * g₂⁻¹ := by group
          _ = g₂ * (g₂⁻¹ * (u₂.1 : G) * g₂) * g₂⁻¹ := by rw [h1]
          _ = (u₂.1 : G) := by group

/-- **Coprime-index trace lift**: under `IsUnit (N.index : F)`, for $e \in Z(F[N]) \cap (F[N])_Q^N$,
its $G$-orbit sum lies in $(F[G])_{Q.\mathrm{map}\,N.\mathrm{subtype}}^G$. -/
theorem conjOrbitSum_mapDomain_mem_centralRelTrace_of_isUnit_index (hcop : IsUnit (N.index : F))
    {e : F[N]} (he : e ∈ Subalgebra.center F F[N]) {Q : Subgroup N}
    (heQ : e ∈ centralRelTrace F N Q) :
    conjOrbitSum (mapDomain N.subtype e) ∈ centralRelTrace F G (Q.map N.subtype) := by
  classical
  let _ := Fintype.ofFinite G; let _ : Fintype (N ⧸ Q) := Fintype.ofFinite _
  let eG : F[G] := mapDomain N.subtype e; let QG : Subgroup G := Q.map N.subtype
  let T₁ : Subgroup G := MulAction.stabilizer G eG; have hQGN : QG ≤ N := Subgroup.map_subtype_le Q
  have hmap_smul (n : N) (w : F[N]) :
      mapDomain N.subtype (n • w) = (n : G) • mapDomain N.subtype w := by
    induction w using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [smul_add, mapDomain_add, hx, hy, mapDomain_add, smul_add]
    | single m r => rw [conj_smul_single, mapDomain_single, mapDomain_single, conj_smul_single]; rfl
  have hNT₁ : N ≤ T₁ := fun g hg ↦ MulAction.mem_stabilizer_iff.mpr <| by
    have he_fix : e ∈ MulAction.fixedPointsSubmodule F F[N] (⊤ : Subgroup N) :=
      (fixedPointsSubmodule_top_eq_center (k := F) (G := N)).symm ▸
        (he : e ∈ (Subalgebra.center F F[N]).toSubmodule)
    change (⟨g, hg⟩ : N).1 • mapDomain N.subtype e = mapDomain N.subtype e
    rw [← hmap_smul ⟨g, hg⟩ e, he_fix ⟨⟨g, hg⟩, Subgroup.mem_top _⟩]
  obtain ⟨u, hu⟩ : IsUnit (N.relIndex T₁ : F) := isUnit_of_mul_isUnit_left
    ((show (N.relIndex T₁ : F) * (T₁.index : F) = (N.index : F) by
      rw [← Nat.cast_mul, Subgroup.relIndex_mul_index hNT₁]) ▸ hcop)
  rcases mem_centralRelTrace_iff_sum_quotient.mp heQ with ⟨a, ha_sum⟩
  let aG : MulAction.fixedPointsSubmodule F F[G] QG :=
    ⟨(↑u⁻¹ : F) • mapDomain N.subtype a.1, MulAction.mem_fixedPointsSubmodule_iff.mpr fun y ↦ by
      rcases Subgroup.mem_map.mp y.2 with ⟨q, hq, hqy⟩; have hqy' : (q : G) = y := hqy
      change (y : G) • ((↑u⁻¹ : F) • mapDomain N.subtype a.1) = (↑u⁻¹ : F) • mapDomain N.subtype a.1
      rw [smul_comm, ← hqy', ← hmap_smul q a.1,
        MulAction.mem_fixedPointsSubmodule_iff.mp a.2 ⟨q, hq⟩]⟩
  let _ : Fintype (N ⧸ QG.subgroupOf N) := .ofFinite _
  let _ : Fintype (T₁ ⧸ N.subgroupOf T₁) := .ofFinite _
  let _ : Fintype (T₁ ⧸ QG.subgroupOf T₁) := .ofFinite _
  let _ : Fintype ((⊤ : Subgroup G) ⧸ T₁.subgroupOf ⊤) := .ofFinite _
  let _ : Fintype ((⊤ : Subgroup G) ⧸ QG.subgroupOf ⊤) := .ofFinite _
  have htr_NQ : MulAction.subgroupRelativeTraceMap F F[G] N QG aG =
      ⟨(↑u⁻¹ : F) • eG, MulAction.mem_fixedPointsSubmodule_iff.mpr fun n ↦ by
        change (n : G) • ((↑u⁻¹ : F) • eG) = (↑u⁻¹ : F) • eG
        rw [smul_comm, MulAction.mem_stabilizer_iff.mp (hNT₁ n.2)]⟩ := by
    apply Subtype.ext; rw [MulAction.subgroupRelativeTraceMap_coe_apply]
    have hsub : QG.subgroupOf N = Q := by ext x; simp [QG, Subgroup.mem_subgroupOf]
    let eNQ : N ⧸ QG.subgroupOf N ≃ N ⧸ Q := Quotient.congr (Equiv.refl N) fun x y ↦ by
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, hsub]; rfl
    rw [← eNQ.symm.sum_comp]
    have h1 : ∑ q : N ⧸ Q, ((Quotient.out (eNQ.symm q) : N) : G) • aG.1 =
        (↑u⁻¹ : F) • mapDomain N.subtype (∑ q : N ⧸ Q, (Quotient.out q : N) • a.1) := by
      rw [← mapDomainRingHom_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hmk : (QuotientGroup.mk (Quotient.out (eNQ.symm q) : N) : N ⧸ Q) = q := by
        change eNQ (QuotientGroup.mk (Quotient.out (eNQ.symm q))) = q
        rw [QuotientGroup.out_eq', eNQ.apply_symm_apply]
      dsimp only [aG]; rw [mapDomainRingHom_apply, smul_comm, ← hmap_smul,
        MulAction.smul_eq_quotientOut_smul_of_quotientGroup_mk_eq a hmk]
    rw [h1, ha_sum]
  have hT₁_fix : (↑u⁻¹ : F) • eG ∈ MulAction.fixedPointsSubmodule F F[G] T₁ :=
    MulAction.mem_fixedPointsSubmodule_iff.mpr fun g ↦ by
      change (g : G) • ((↑u⁻¹ : F) • eG) = (↑u⁻¹ : F) • eG
      rw [smul_comm, MulAction.mem_stabilizer_iff.mp g.2]
  have htr_T₁Q : MulAction.subgroupRelativeTraceMap F F[G] T₁ QG aG =
      ⟨eG, MulAction.mem_fixedPointsSubmodule_iff.mpr fun g ↦
        MulAction.mem_stabilizer_iff.mp g.2⟩ := by
    rw [← MulAction.subgroupRelativeTraceMap_trans hQGN hNT₁ aG]; apply Subtype.ext; rw [htr_NQ]
    rw [MulAction.subgroupRelativeTraceMap_of_mem_fixedPoints hNT₁ ⟨(↑u⁻¹ : F) • eG, hT₁_fix⟩,
      smul_smul, ← hu, Units.mul_inv, one_smul]
  refine mem_centralRelTrace_iff.mpr ⟨aG, ?_⟩
  rw [← MulAction.subgroupRelativeTraceMap_trans (hQGN.trans hNT₁) le_top aG, htr_T₁Q,
    conjOrbitSum_eq_subgroupRelativeTraceMap]

/-- **Defect group of a covering block across a coprime-index normal subgroup (`IsUnit` form)**. -/
theorem isDefectGroup_map_subtype_of_isUnit_index [N.Normal] (hcop : IsUnit (N.index : F))
    {b : F[G]}
    (hb : Ring.IsBlockIdempotent b) {e : F[N]} (he : Ring.IsBlockIdempotent e)
    (hbe : b * conjOrbitSum (mapDomain N.subtype e) = b) {D_e : Subgroup N}
    (hDe : IsDefectGroup e D_e) : IsDefectGroup b (D_e.map N.subtype) := by
  obtain ⟨D_B, hDB⟩ := hb.exists_isDefectGroup
  have hb_mem : b ∈ centralRelTrace F G (D_e.map N.subtype) := hbe ▸
    mul_mem_centralRelTrace_of_mem_center_left hb.mem_center_subalgebra
      (conjOrbitSum_mapDomain_mem_centralRelTrace_of_isUnit_index N hcop he.mem_center_subalgebra
        hDe.1)
  obtain ⟨g, hg_le⟩ := (hb.mem_centralRelTrace_iff_isSubconjugate hDB (D_e.map N.subtype)).mp hb_mem
  have hcard_ge : Nat.card (D_e.map N.subtype) ≤
      Nat.card ↥(MulAut.conj g • D_B : Subgroup G) :=
    (Subgroup.card_map_of_injective N.subtype_injective).trans_le
      ((natCard_defectGroup_le_of_mul_conjOrbitSum_eq N hb he hbe hDB hDe).trans_eq
        (Nat.card_congr ((MulAut.conj g).subgroupMap D_B).toEquiv))
  exact Subgroup.eq_of_le_of_card_ge hg_le hcard_ge ▸ hDB.conj_smul g

/-- **Defect-group order equality across a coprime-index normal subgroup (`IsUnit` form)**. -/
theorem natCard_defectGroup_eq_of_isUnit_index [N.Normal] (hcop : IsUnit (N.index : F))
    {b : F[G]}
    (hb : Ring.IsBlockIdempotent b) {e : F[N]} (he : Ring.IsBlockIdempotent e)
    (hbe : b * conjOrbitSum (mapDomain N.subtype e) = b) {D_B : Subgroup G}
    (hDB : IsDefectGroup b D_B) {D_e : Subgroup N} (hDe : IsDefectGroup e D_e) :
    Nat.card D_B = Nat.card D_e :=
  (hDB.natCard_eq hb (isDefectGroup_map_subtype_of_isUnit_index N hcop hb he hbe hDe)).trans
    (Subgroup.card_map_of_injective N.subtype_injective)

end DefectGroupCover

/-- **Defect group of a covering block across a $p'$-index normal subgroup**. -/
theorem isDefectGroup_map_subtype_of_not_dvd_index (p : ℕ) {F : Type u} {G : Type v} [Field F]
    [CharP F p] [Group G] [Finite G] (N : Subgroup G) [N.Normal] (hndvd : ¬ p ∣ N.index)
    {b : F[G]} (hb : Ring.IsBlockIdempotent b) {e : F[N]} (he : Ring.IsBlockIdempotent e)
    (hbe : b * conjOrbitSum (mapDomain N.subtype e) = b) {D_e : Subgroup N}
    (hDe : IsDefectGroup e D_e) : IsDefectGroup b (D_e.map N.subtype) :=
  isDefectGroup_map_subtype_of_isUnit_index N
    (Ne.isUnit (mt (CharP.cast_eq_zero_iff F p N.index).mp hndvd)) hb he hbe hDe

/-- **Defect-group order equality across a $p'$-index normal subgroup**: $|D_B| = |D_e|$. -/
theorem natCard_defectGroup_eq_of_not_dvd_index (p : ℕ) {F : Type u} {G : Type v} [Field F]
    [CharP F p] [Group G] [Finite G] (N : Subgroup G) [N.Normal] (hndvd : ¬ p ∣ N.index)
    {b : F[G]} (hb : Ring.IsBlockIdempotent b) {e : F[N]} (he : Ring.IsBlockIdempotent e)
    (hbe : b * conjOrbitSum (mapDomain N.subtype e) = b) {D_B : Subgroup G}
    (hDB : IsDefectGroup b D_B) {D_e : Subgroup N} (hDe : IsDefectGroup e D_e) :
    Nat.card D_B = Nat.card D_e :=
  natCard_defectGroup_eq_of_isUnit_index N
    (Ne.isUnit (mt (CharP.cast_eq_zero_iff F p N.index).mp hndvd)) hb he hbe hDB hDe

/-- **`[Nontrivial]` separation witness**: (1) for $A_3 \trianglelefteq S_3$ over `ZMod 3`
($3 \nmid [S_3 : A_3] = 2$), every block of $\mathbb{F}_3[S_3]$ has defect group $A_3$;
(2) for $\bot \trianglelefteq C_2$ over `ZMod 2` ($2 \mid [C_2 : \bot] = 2$),
$1 \in \mathbb{F}_2[C_2]$ covers $1 \in \mathbb{F}_2[\bot]$ with $|D_B| = 2 > 1 = |D_e|$. -/
theorem defectGroup_alternating_perm_fin_three_and_cyclic_two :
    let G := Equiv.Perm (Fin 3); let N : Subgroup G := alternatingGroup (Fin 3)
    let C₂ := Multiplicative (ZMod 2)
    Nontrivial G ∧ Nontrivial N ∧ Nontrivial C₂ ∧
      (¬ 3 ∣ N.index ∧ Ring.IsBlockIdempotent (1 : (ZMod 3)[N]) ∧
        IsDefectGroup (1 : (ZMod 3)[N]) (⊤ : Subgroup N) ∧
        (∃ b : (ZMod 3)[G], Ring.IsBlockIdempotent b) ∧
        ∀ b : (ZMod 3)[G], Ring.IsBlockIdempotent b → IsDefectGroup b N ∧ Nat.card N = 3) ∧
      (2 ∣ (⊥ : Subgroup C₂).index ∧ Ring.IsBlockIdempotent (1 : (ZMod 2)[(⊥ : Subgroup C₂)]) ∧
        IsDefectGroup (1 : (ZMod 2)[(⊥ : Subgroup C₂)]) ⊥ ∧
        Ring.IsBlockIdempotent (1 : (ZMod 2)[C₂]) ∧
        (1 : (ZMod 2)[C₂]) *
            conjOrbitSum (mapDomain (⊥ : Subgroup C₂).subtype (1 : (ZMod 2)[(⊥ : Subgroup C₂)])) =
          1 ∧
        IsDefectGroup (1 : (ZMod 2)[C₂]) (⊤ : Subgroup C₂) ∧
        Nat.card (⊥ : Subgroup (⊥ : Subgroup C₂)) < Nat.card (⊤ : Subgroup C₂)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let G := Equiv.Perm (Fin 3); let N : Subgroup G := alternatingGroup (Fin 3)
  let C₂ := Multiplicative (ZMod 2)
  have hcardG : Nat.card G = 6 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have hidxN : N.index = 2 := alternatingGroup.index_eq_two
  have hcardN : Nat.card N = 3 := by
    have hm : Nat.card N * N.index = Nat.card G := N.card_mul_index; rw [hidxN, hcardG] at hm; omega
  have hntN : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hNP3 : IsPGroup 3 N := IsPGroup.iff_card.mpr ⟨1, by omega⟩
  have he₃ := (isBlockIdempotent_iff_eq_one_of_isPGroup (F := ZMod 3) 3 hNP3).mpr rfl
  have hDe₃ := (isDefectGroup_one_iff_eq_top_of_isPGroup (F := ZMod 3) 3 hNP3 ⊤).mpr rfl
  let _ : Module.Finite (ZMod 3) (ZMod 3)[G] := .of_basis (basis G (ZMod 3))
  have : IsNoetherianRing (ZMod 3)[G] := .of_finite (ZMod 3) (ZMod 3)[G]
  obtain ⟨m, fam, hfam_orth, hfam_blk⟩ :=
    Ring.exists_completeOrthogonalIdempotents_isBlockIdempotent (ZMod 3)[G]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; exact zero_ne_one (hfam_orth.complete : (0 : (ZMod 3)[G]) = 1)
  have hall_b (b : (ZMod 3)[G]) (hb : Ring.IsBlockIdempotent b) :
      IsDefectGroup b N ∧ Nat.card N = 3 := by
    have hDb := isDefectGroup_map_subtype_of_not_dvd_index 3 N (by rw [hidxN]; decide) hb he₃
      (by rw [mapDomain_one, conjOrbitSum_one, mul_one]) hDe₃
    exact ⟨(by rw [Subgroup.map_top, Subgroup.range_subtype] : (⊤ : Subgroup N).map N.subtype = N) ▸
      hDb, hcardN⟩
  have hcardC₂ : Nat.card C₂ = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have hC₂P2 : IsPGroup 2 C₂ := IsPGroup.iff_card.mpr ⟨1, by omega⟩
  have hbotP2 : IsPGroup 2 (⊥ : Subgroup C₂) := IsPGroup.iff_card.mpr ⟨0, by simp⟩
  have he₂ := (isBlockIdempotent_iff_eq_one_of_isPGroup (F := ZMod 2) 2 hbotP2).mpr rfl
  have hDe₂ : IsDefectGroup (1 : (ZMod 2)[(⊥ : Subgroup C₂)]) ⊥ :=
    (Subsingleton.elim (⊤ : Subgroup (⊥ : Subgroup C₂)) ⊥) ▸
      (isDefectGroup_one_iff_eq_top_of_isPGroup 2 hbotP2 _).mpr rfl
  have hb₂ := (isBlockIdempotent_iff_eq_one_of_isPGroup (F := ZMod 2) 2 hC₂P2).mpr rfl
  have hDb₂ := (isDefectGroup_one_iff_eq_top_of_isPGroup (F := ZMod 2) 2 hC₂P2 ⊤).mpr rfl
  have hlt : Nat.card (⊥ : Subgroup (⊥ : Subgroup C₂)) < Nat.card (⊤ : Subgroup C₂) := by
    rw [Subgroup.card_bot, Subgroup.card_top, hcardC₂]; decide
  exact ⟨inferInstance, hntN, inferInstance,
    ⟨by rw [hidxN]; decide, he₃, hDe₃, ⟨fam ⟨0, hm_pos⟩, hfam_blk _⟩, hall_b⟩,
    ⟨by rw [Subgroup.index_bot, hcardC₂], he₂, hDe₂, hb₂,
      by rw [mapDomain_one, conjOrbitSum_one, mul_one], hDb₂, hlt⟩⟩

end MonoidAlgebra

end
