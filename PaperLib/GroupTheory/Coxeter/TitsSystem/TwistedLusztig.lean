module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.RichardsonSpringer
public import PaperLib.GroupTheory.Coxeter.TitsSystem.Chamber
public import PaperLib.GroupTheory.Coxeter.TitsSystem.Saturation
public import TauCeti.GroupTheory.TitsSystem.Parabolic.TitsSystem

import TauCeti.GroupTheory.QuotientGroup.Map

/-!
# Twisted Lusztig Sets, Automorphism Transport, and Parabolic Levi Fibers

Let $T = (G, B, N, S)$ be a Tits system (`TauCeti.TitsSystem`) with Weyl group $W = N / (B \cap N)$
and chamber space $G / B$. Given $\delta : G \simeq_* G$ stabilizing $B$ (and optionally $N$,
inducing a diagram automorphism $\sigma$ on $S$) and $\gamma \in G$, this module develops:

1. Automorphism transport on chambers and Weyl distances (`PaperLib.TitsSystem.chamberAut`,
   `PaperLib.TitsSystem.weylAut`, `PaperLib.TitsSystem.weylDist_chamberAut`,
   `PaperLib.TitsSystem.isDiagramAutomorphism_of_weylAut`,
   `PaperLib.TitsSystem.map_standardParabolic`).
2. Twisted Lusztig, Springer, Deligne–Lusztig, and parabolic Springer sets
   (`PaperLib.TitsSystem.lusztigSet`, `PaperLib.TitsSystem.springerSet`,
   `PaperLib.TitsSystem.deligneLusztigSet`, `PaperLib.TitsSystem.parabolicSpringerSet`).
3. Twisted centralizers and twisted conjugacy transport (`PaperLib.TitsSystem.twistedCentralizer`,
   `PaperLib.TitsSystem.twistedCentralizerConjEquiv`, `PaperLib.TitsSystem.lusztigSetConjEquiv`).
4. Parabolic residue and Levi quotient fiber identifications
   (`PaperLib.TitsSystem.residueFiberLusztigEquiv`, `PaperLib.TitsSystem.quotientLusztigEquiv`,
   `PaperLib.TitsSystem.parabolicLeviFiberLusztigEquiv`).
5. Concrete `[Nontrivial]` linear witnesses on $\mathrm{GL}_2(\mathbb{Q})$
   (`PaperLib.twistedLusztig_witnesses_gl2_rat`).

Chamber-level Deligne–Lusztig reduction lives in
`PaperLib.GroupTheory.Coxeter.TitsSystem.DeligneLusztig`.

## Main definitions

- `PaperLib.TitsSystem.chamberAut`, `PaperLib.TitsSystem.weylAut`,
  `PaperLib.TitsSystem.quotientAut`, `PaperLib.TitsSystem.parabolicAut`: induced automorphisms
  on chamber spaces, Weyl groups, quotients, and stable standard parabolic subgroups.
- `PaperLib.TitsSystem.lusztigSet`, `PaperLib.TitsSystem.springerSet`,
  `PaperLib.TitsSystem.deligneLusztigSet`, `PaperLib.TitsSystem.parabolicSpringerSet`:
  $\delta$-twisted Lusztig, Springer, Deligne–Lusztig, and parabolic Springer sets.
- `PaperLib.TitsSystem.twistedCentralizer`, `PaperLib.TitsSystem.twistedCentralizerConjEquiv`,
  `PaperLib.TitsSystem.lusztigSetConjEquiv`: $\delta$-twisted centralizers and twisted conjugacy
  transport equivalences.
- `PaperLib.TitsSystem.residueFiberLusztigEquiv`, `PaperLib.TitsSystem.quotientLusztigEquiv`,
  `PaperLib.TitsSystem.parabolicLeviFiberLusztigEquiv`: parabolic residue fiber and Levi quotient
  identifications.

## Main results

- `PaperLib.TitsSystem.chamberAut_smul`, `PaperLib.TitsSystem.chamberAut_symm_smul`,
  `PaperLib.TitsSystem.weylDist_chamberAut`, `PaperLib.TitsSystem.isDiagramAutomorphism_of_weylAut`,
  `PaperLib.TitsSystem.weylAut_eq_diagramAut`, `PaperLib.TitsSystem.length_weylAut`,
  `PaperLib.TitsSystem.galleryDist_chamberAut`, `PaperLib.TitsSystem.isPanelAdj_chamberAut_iff`,
  `PaperLib.TitsSystem.map_standardParabolic`: automorphism transport on chambers, distances,
  Coxeter length, panel adjacency, and standard parabolic subgroups.
- `PaperLib.TitsSystem.mk_mem_lusztigSet_iff`, `PaperLib.TitsSystem.pairwise_disjoint_lusztigSet`,
  `PaperLib.TitsSystem.iUnion_lusztigSet_eq_univ`, `PaperLib.TitsSystem.mem_springerSet_iff_fixed`,
  `PaperLib.TitsSystem.residueProj_mem_parabolicSpringerSet`: Bruhat partition, fixed-point
  characterization, and parabolic residue projection into parabolic Springer sets.
- `PaperLib.TitsSystem.smul_mem_lusztigSet`, `PaperLib.TitsSystem.coe_lusztigSetConjEquiv_smul`,
  `PaperLib.TitsSystem.coe_parabolicLeviFiberLusztigEquiv_mk`: twisted centralizer invariance,
  conjugacy equivariance, and explicit parabolic Levi fiber evaluation.
- `PaperLib.twistedLusztig_witnesses_gl2_rat`: nontrivial positive and negative linear witnesses
  on $\mathrm{GL}_2(\mathbb{Q})$.

## References

- P. Deligne and G. Lusztig, "Representations of reductive groups over finite fields",
  *Ann. of Math.* (2) **103** (1976), 103–161 (DOI 10.2307/1971021).
- F. Digne and J. Michel, *Representations of Finite Groups of Lie Type*, London Mathematical
  Society Student Texts 21, Cambridge University Press, Cambridge, 1991
  (DOI 10.1017/CBO9781139172417).
- P. Abramenko and K. S. Brown, *Buildings: Theory and Applications*, Graduate Texts in
  Mathematics 248, Springer, New York, 2008 (DOI 10.1007/978-0-387-78835-7).
-/

public section

open scoped Pointwise

namespace PaperLib.TitsSystem

open TauCeti

section AutomorphismAction
variable {G : Type*} [Group G] (T : TitsSystem G)

private lemma map_subgroup_mem_iff {H : Subgroup G} (δ : G ≃* G)
    (hH : H.map δ.toMonoidHom = H) {x : G} : δ x ∈ H ↔ x ∈ H := by
  conv_lhs => rw [← hH]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ δ.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

private lemma symm_mem_of_map_eq {H : Subgroup G} (δ : G ≃* G)
    (hH : H.map δ.toMonoidHom = H) {x : G} (hx : x ∈ H) : δ.symm x ∈ H :=
  (map_subgroup_mem_iff δ hH).mp (by simpa only [MulEquiv.apply_symm_apply] using hx)

private noncomputable def subgroupAutOfMapEq {H : Subgroup G} (δ : G ≃* G)
    (hH : H.map δ.toMonoidHom = H) : H ≃* H :=
  (δ.subgroupMap H).trans (MulEquiv.subgroupCongr hH)

private theorem coe_subgroupAutOfMapEq_symm {H : Subgroup G} (δ : G ≃* G)
    (hH : H.map δ.toMonoidHom = H) (x : H) :
    (((subgroupAutOfMapEq δ hH).symm x : H) : G) = δ.symm x :=
  δ.injective <| (congrArg Subtype.val ((subgroupAutOfMapEq δ hH).apply_symm_apply x)).trans
    (δ.apply_symm_apply (x : G)).symm

private theorem map_intersection_eq (δ : G ≃* G)
    (hB : T.subgroupB.map δ.toMonoidHom = T.subgroupB)
    (hN : T.subgroupN.map δ.toMonoidHom = T.subgroupN) :
    T.intersection.map (subgroupAutOfMapEq δ hN).toMonoidHom = T.intersection := by
  ext n; rw [Subgroup.mem_map, T.mem_intersection]
  refine ⟨fun ⟨m, hm, hm'⟩ ↦ ?_, fun hn ↦ ⟨(subgroupAutOfMapEq δ hN).symm n, ?_,
    (subgroupAutOfMapEq δ hN).apply_symm_apply n⟩⟩
  · rw [T.mem_intersection] at hm
    exact hm' ▸ ((map_subgroup_mem_iff δ hB).mpr hm : (subgroupAutOfMapEq δ hN m : G) ∈ T.subgroupB)
  · rw [T.mem_intersection, coe_subgroupAutOfMapEq_symm]; exact symm_mem_of_map_eq δ hB hn

/-- The bijection $G / B \simeq G / B$ induced by $\delta : G \simeq_* G$ with $\delta(B) = B$. -/
noncomputable def chamberAut (δ : G ≃* G) (hB : T.subgroupB.map δ.toMonoidHom = T.subgroupB) :
    G ⧸ T.subgroupB ≃ G ⧸ T.subgroupB where
  toFun := Quotient.map' δ fun _ _ h ↦ by
    rw [QuotientGroup.leftRel_apply] at h ⊢; rw [← map_inv, ← map_mul]
    exact (map_subgroup_mem_iff δ hB).mpr h
  invFun := Quotient.map' δ.symm fun _ _ h ↦ by
    rw [QuotientGroup.leftRel_apply] at h ⊢; rw [← map_inv, ← map_mul]
    exact symm_mem_of_map_eq δ hB h
  left_inv c := by
    induction c using QuotientGroup.induction_on with | H g =>
    exact congrArg (fun x : G ↦ (x : G ⧸ T.subgroupB)) (δ.symm_apply_apply g)
  right_inv c := by
    induction c using QuotientGroup.induction_on with | H g =>
    exact congrArg (fun x : G ↦ (x : G ⧸ T.subgroupB)) (δ.apply_symm_apply g)

section WithAutB
variable (δ : G ≃* G) (hB : T.subgroupB.map δ.toMonoidHom = T.subgroupB)

/-- Definitional unfolding of `PaperLib.TitsSystem.chamberAut`. -/
theorem chamberAut_def (g : G) :
    chamberAut T δ hB (g : G ⧸ T.subgroupB) = (δ g : G ⧸ T.subgroupB) := (rfl)

/-- Evaluating `chamberAut T δ hB` on $g B$ gives $\delta(g) B$. -/
@[simp, grind =]
theorem chamberAut_mk (g : G) :
    chamberAut T δ hB (g : G ⧸ T.subgroupB) = (δ g : G ⧸ T.subgroupB) := (rfl)

/-- Twisted left $G$-equivariance of `chamberAut T δ hB`. -/
@[simp, grind =]
theorem chamberAut_smul (x : G) (c : G ⧸ T.subgroupB) :
    chamberAut T δ hB (x • c) = δ x • chamberAut T δ hB c := by
  induction c using QuotientGroup.induction_on with | H g =>
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, chamberAut_mk, map_mul, chamberAut_mk,
    MulAction.Quotient.smul_coe, smul_eq_mul]

/-- Twisted left $G$-equivariance of `(chamberAut T δ hB).symm`. -/
@[simp, grind =]
theorem chamberAut_symm_smul (x : G) (c : G ⧸ T.subgroupB) :
    (chamberAut T δ hB).symm (x • c) = δ.symm x • (chamberAut T δ hB).symm c := by
  induction c using QuotientGroup.induction_on with | H g =>
  change (δ.symm (x * g) : G ⧸ T.subgroupB) = δ.symm x • (δ.symm g : G ⧸ T.subgroupB)
  rw [map_mul, MulAction.Quotient.smul_coe, smul_eq_mul]

variable (hN : T.subgroupN.map δ.toMonoidHom = T.subgroupN)

/-- The Weyl group automorphism $W \simeq_* W$ induced by $\delta$ stabilizing $B$ and $N$. -/
noncomputable def weylAut : T.WeylGroup ≃* T.WeylGroup :=
  QuotientGroup.congr T.intersection T.intersection (subgroupAutOfMapEq δ hN)
    (map_intersection_eq T δ hB hN)

/-- Action of `weylAut T δ hB hN` on the Weyl class of $n \in N$. -/
@[simp, grind =]
theorem weylAut_mk (n : T.subgroupN) :
    weylAut T δ hB hN (QuotientGroup.mk n) = QuotientGroup.mk
      ⟨δ (n : G), Eq.mp (congrArg (δ (n : G) ∈ ·) hN) (Subgroup.mem_map_of_mem _ n.2)⟩ := (rfl)

/-- Transport of Bruhat cells under $\delta$: $\delta(C(w)) = C(\bar{\delta}(w))$. -/
theorem image_bruhatCell_eq (w : T.WeylGroup) :
    ⇑δ '' T.bruhatCell w = T.bruhatCell (weylAut T δ hB hN w) := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  rw [weylAut_mk, T.bruhatCell_mk, T.bruhatCell_mk]; ext y
  simp only [Set.mem_image, DoubleCoset.mem_doubleCoset, SetLike.mem_coe]
  refine ⟨fun ⟨x, ⟨b₁, hb₁, b₂, hb₂, hx⟩, hy⟩ ↦ ⟨δ b₁, (map_subgroup_mem_iff δ hB).mpr hb₁,
    δ b₂, (map_subgroup_mem_iff δ hB).mpr hb₂, ?_⟩, fun ⟨b₁, hb₁, b₂, hb₂, hy⟩ ↦
    ⟨δ.symm b₁ * n * δ.symm b₂, ⟨δ.symm b₁, symm_mem_of_map_eq δ hB hb₁, δ.symm b₂,
      symm_mem_of_map_eq δ hB hb₂, rfl⟩, ?_⟩⟩
  · subst hx hy; simp only [map_mul]
  · subst hy; simp only [map_mul, MulEquiv.apply_symm_apply]

/-- Bruhat-cell transport: $\delta(g) \in C(\bar{\delta}(w)) \iff g \in C(w)$. -/
theorem mem_bruhatCell_weylAut_iff {g : G} {w : T.WeylGroup} :
    δ g ∈ T.bruhatCell (weylAut T δ hB hN w) ↔ g ∈ T.bruhatCell w := by
  rw [← image_bruhatCell_eq T δ hB hN w]; exact δ.injective.mem_set_image

/-- Transport of Weyl distance under `chamberAut T`. -/
@[grind =]
theorem weylDist_chamberAut (c d : G ⧸ T.subgroupB) :
    weylDist T (chamberAut T δ hB c) (chamberAut T δ hB d) =
      weylAut T δ hB hN (weylDist T c d) := by
  induction c using QuotientGroup.induction_on with | H x =>
  induction d using QuotientGroup.induction_on with | H y =>
  rw [chamberAut_mk, chamberAut_mk, weylDist_eq_iff_mem_bruhatCell, ← map_inv, ← map_mul,
    mem_bruhatCell_weylAut_iff]
  exact mem_bruhatCell_weylDist T x y

section DiagramTransport
variable (σ : Equiv.Perm T.simple)
  (hσ : ∀ s : T.simple,
    weylAut T δ hB hN (T.coxeterSystem.simple s) = T.coxeterSystem.simple (σ s))

include hσ in
/-- Any permutation $\sigma$ of $S$ matching `weylAut T` on $S$ is a diagram automorphism. -/
theorem isDiagramAutomorphism_of_weylAut : T.coxeterMatrix.IsDiagramAutomorphism σ := fun s t ↦ by
  rw [T.coxeterMatrix_apply, T.coxeterMatrix_apply, ← T.coxeterSystem_simple (σ s),
    ← T.coxeterSystem_simple (σ t), ← hσ s, ← hσ t, ← map_mul, ← MulEquiv.coe_toMonoidHom,
    orderOf_injective (weylAut T δ hB hN).toMonoidHom (weylAut T δ hB hN).injective,
    T.coxeterSystem_simple, T.coxeterSystem_simple]

include hσ in
/-- `weylAut T δ hB hN` coincides with `T.coxeterSystem.diagramAut` when acting via $\sigma$. -/
theorem weylAut_eq_diagramAut :
    weylAut T δ hB hN =
      T.coxeterSystem.diagramAut (isDiagramAutomorphism_of_weylAut T δ hB hN σ hσ) :=
  T.coxeterSystem.eq_diagramAut_of_apply_simple _ hσ

include hσ in
/-- A Weyl group automorphism preserving $S$ via $\sigma$ preserves Coxeter length. -/
theorem length_weylAut (w : T.WeylGroup) :
    T.coxeterSystem.length (weylAut T δ hB hN w) = T.coxeterSystem.length w := by
  rw [weylAut_eq_diagramAut T δ hB hN σ hσ, CoxeterSystem.length_diagramAut]

include hσ in
/-- A chamber automorphism preserving $S$ is an isometry for gallery distance. -/
theorem galleryDist_chamberAut (c d : G ⧸ T.subgroupB) :
    galleryDist T (chamberAut T δ hB c) (chamberAut T δ hB d) = galleryDist T c d := by
  rw [galleryDist_def, galleryDist_def, weylDist_chamberAut T δ hB hN,
    length_weylAut T δ hB hN σ hσ]

include hσ in
/-- Transport of panel $s$-adjacency under `chamberAut T`. -/
theorem isPanelAdj_chamberAut_iff (s : T.simple) (c d : G ⧸ T.subgroupB) :
    IsPanelAdj T s c d ↔ IsPanelAdj T (σ s) (chamberAut T δ hB c) (chamberAut T δ hB d) := by
  rw [isPanelAdj_iff, isPanelAdj_iff, weylDist_chamberAut T δ hB hN,
    ← T.coxeterSystem_simple s, ← T.coxeterSystem_simple (σ s), ← hσ s]
  exact (weylAut T δ hB hN).injective.eq_iff.symm

include hσ in
/-- Standard parabolic subgroups transport along $\sigma$: $\delta(P_J) = P_{\sigma(J)}$. -/
theorem map_standardParabolic (J : Set T.simple) :
    (T.standardParabolic J).map δ.toMonoidHom = T.standardParabolic (⇑σ '' J) := by
  have himg : Subgroup.closure (Subtype.val '' (⇑σ '' J)) =
      (Subgroup.closure (Subtype.val '' J)).map (weylAut T δ hB hN).toMonoidHom := by
    rw [MonoidHom.map_closure]; congr 1; ext w
    simp only [Set.mem_image, exists_exists_and_eq_and, MulEquiv.coe_toMonoidHom]
    exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨s, hs, h ▸ (by simpa only [T.coxeterSystem_simple] using hσ s)⟩,
      fun ⟨s, hs, h⟩ ↦ ⟨s, hs, h ▸ (by simpa only [T.coxeterSystem_simple] using (hσ s).symm)⟩⟩
  ext y; obtain ⟨x, rfl⟩ := δ.surjective y
  have hmap : δ x ∈ (T.standardParabolic J).map δ.toMonoidHom ↔ x ∈ T.standardParabolic J :=
    ⟨fun ⟨z, hz, hzx⟩ ↦ δ.injective hzx ▸ hz, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rw [hmap, T.mem_standardParabolic_iff, T.mem_standardParabolic_iff, himg]
  exact ⟨fun ⟨w, hw, hx⟩ ↦ ⟨weylAut T δ hB hN w, ⟨w, hw, rfl⟩,
      (mem_bruhatCell_weylAut_iff T δ hB hN).mpr hx⟩,
    fun ⟨_, ⟨w, hw, rfl⟩, hx⟩ ↦ ⟨w, hw, (mem_bruhatCell_weylAut_iff T δ hB hN).mp hx⟩⟩

end DiagramTransport
end WithAutB
end AutomorphismAction

section LusztigSets
variable {G : Type*} [Group G] (T : TitsSystem G) (δ : G ≃* G)

/-- The **parabolic $\delta$-twisted Springer set** $\mathcal{B}_{\gamma, \delta}^J$. -/
def parabolicSpringerSet (J : Set T.simple) (γ : G) : Set (G ⧸ T.standardParabolic J) :=
  {R | ∃ g : G, (g : G ⧸ T.standardParabolic J) = R ∧ g⁻¹ * γ * δ g ∈ T.standardParabolic J}

/-- Definitional unfolding of `PaperLib.TitsSystem.parabolicSpringerSet`. -/
theorem parabolicSpringerSet_def (J : Set T.simple) (γ : G) :
    parabolicSpringerSet T δ J γ = {R | ∃ g : G,
      (g : G ⧸ T.standardParabolic J) = R ∧ g⁻¹ * γ * δ g ∈ T.standardParabolic J} := (rfl)

/-- Membership in `parabolicSpringerSet T δ J γ`. -/
@[grind =]
theorem mem_parabolicSpringerSet_iff (J : Set T.simple) (γ : G) (R : G ⧸ T.standardParabolic J) :
    R ∈ parabolicSpringerSet T δ J γ ↔
      ∃ g : G, (g : G ⧸ T.standardParabolic J) = R ∧ g⁻¹ * γ * δ g ∈ T.standardParabolic J :=
  Iff.rfl

/-- When $\delta(P_J) = P_J$, $g P_J \in \mathcal{B}_{\gamma, \delta}^J \iff
g^{-1} \gamma \delta(g) \in P_J$. -/
@[grind =]
theorem mk_mem_parabolicSpringerSet_iff (J : Set T.simple)
    (hPJ : (T.standardParabolic J).map δ.toMonoidHom = T.standardParabolic J) (γ g : G) :
    (g : G ⧸ T.standardParabolic J) ∈ parabolicSpringerSet T δ J γ ↔
      g⁻¹ * γ * δ g ∈ T.standardParabolic J := by
  refine ⟨?_, fun hg ↦ ⟨g, rfl, hg⟩⟩; rintro ⟨h, hEq, hh⟩
  have hhg : h⁻¹ * g ∈ T.standardParabolic J := QuotientGroup.eq.mp hEq
  have hgh : g⁻¹ * h ∈ T.standardParabolic J :=
    (by group : g⁻¹ * h = (h⁻¹ * g)⁻¹) ▸ (T.standardParabolic J).inv_mem hhg
  have hδ : (δ h)⁻¹ * δ g ∈ T.standardParabolic J := by
    rw [← map_inv, ← map_mul]; exact (map_subgroup_mem_iff δ hPJ).mpr hhg
  exact (by group : (g⁻¹ * h) * (h⁻¹ * γ * δ h) * ((δ h)⁻¹ * δ g) = g⁻¹ * γ * δ g) ▸
    (T.standardParabolic J).mul_mem ((T.standardParabolic J).mul_mem hgh hh) hδ

section WithB
variable (hB : T.subgroupB.map δ.toMonoidHom = T.subgroupB)

/-- The **$\delta$-twisted Lusztig set** $X_w^{\delta}(\gamma) \subseteq G / B$. -/
def lusztigSet (γ : G) (w : T.WeylGroup) : Set (G ⧸ T.subgroupB) :=
  {c | weylDist T c (γ • chamberAut T δ hB c) = w}

/-- Definitional unfolding of `PaperLib.TitsSystem.lusztigSet`. -/
theorem lusztigSet_def (γ : G) (w : T.WeylGroup) :
    lusztigSet T δ hB γ w = {c | weylDist T c (γ • chamberAut T δ hB c) = w} := (rfl)

/-- Membership in `lusztigSet T δ hB γ w`. -/
@[simp, grind =]
theorem mem_lusztigSet_iff (γ : G) (w : T.WeylGroup) (c : G ⧸ T.subgroupB) :
    c ∈ lusztigSet T δ hB γ w ↔ weylDist T c (γ • chamberAut T δ hB c) = w := Iff.rfl

/-- Coset criterion: $g B \in X_w^\delta(\gamma) \iff g^{-1} \gamma \delta(g) \in C(w)$. -/
@[grind =]
theorem mk_mem_lusztigSet_iff (γ g : G) (w : T.WeylGroup) :
    (g : G ⧸ T.subgroupB) ∈ lusztigSet T δ hB γ w ↔ g⁻¹ * γ * δ g ∈ T.bruhatCell w := by
  rw [mem_lusztigSet_iff, chamberAut_mk, MulAction.Quotient.smul_coe, smul_eq_mul,
    weylDist_eq_iff_mem_bruhatCell, mul_assoc]

/-- Twisted Lusztig sets for distinct Weyl elements are disjoint. -/
theorem disjoint_lusztigSet_of_ne (γ : G) {u v : T.WeylGroup} (hne : u ≠ v) :
    Disjoint (lusztigSet T δ hB γ u) (lusztigSet T δ hB γ v) :=
  Set.disjoint_left.mpr fun _ hcu hcv ↦ hne (hcu.symm.trans hcv)

/-- The twisted Lusztig sets $\{X_w^\delta(\gamma)\}_{w \in W}$ are pairwise disjoint. -/
theorem pairwise_disjoint_lusztigSet (γ : G) :
    Pairwise (Function.onFun Disjoint (lusztigSet T δ hB γ)) :=
  fun _ _ hne ↦ disjoint_lusztigSet_of_ne T δ hB γ hne

/-- The twisted Lusztig sets $\{X_w^\delta(\gamma)\}_{w \in W}$ cover $G / B$. -/
theorem iUnion_lusztigSet_eq_univ (γ : G) :
    (⋃ w : T.WeylGroup, lusztigSet T δ hB γ w) = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ Set.mem_iUnion.mpr ⟨_, rfl⟩

/-- The **$\delta$-twisted Springer set** $\mathcal{B}_{\gamma, \delta} = X_1^\delta(\gamma)$. -/
def springerSet (γ : G) : Set (G ⧸ T.subgroupB) := lusztigSet T δ hB γ 1

/-- Definitional unfolding of `PaperLib.TitsSystem.springerSet`. -/
theorem springerSet_def (γ : G) : springerSet T δ hB γ = lusztigSet T δ hB γ 1 := (rfl)

/-- Fixed-point criterion: $c \in \mathcal{B}_{\gamma, \delta} \iff \gamma \cdot \bar{\delta}(c) =
c$. -/
@[simp, grind =]
theorem mem_springerSet_iff_fixed (γ : G) (c : G ⧸ T.subgroupB) :
    c ∈ springerSet T δ hB γ ↔ γ • chamberAut T δ hB c = c := by
  rw [springerSet_def, mem_lusztigSet_iff, weylDist_eq_one_iff, eq_comm]

/-- Coset criterion: $g B \in \mathcal{B}_{\gamma, \delta} \iff g^{-1} \gamma \delta(g) \in B$. -/
@[grind =]
theorem mk_mem_springerSet_iff (γ g : G) :
    (g : G ⧸ T.subgroupB) ∈ springerSet T δ hB γ ↔ g⁻¹ * γ * δ g ∈ T.subgroupB := by
  rw [springerSet_def, mk_mem_lusztigSet_iff, T.bruhatCell_one, SetLike.mem_coe]

/-- The **$\delta$-twisted Deligne–Lusztig set** $X_w(\delta) = X_w^\delta(1)$. -/
def deligneLusztigSet (w : T.WeylGroup) : Set (G ⧸ T.subgroupB) := lusztigSet T δ hB 1 w

/-- Definitional unfolding of `PaperLib.TitsSystem.deligneLusztigSet`. -/
theorem deligneLusztigSet_def (w : T.WeylGroup) :
    deligneLusztigSet T δ hB w = lusztigSet T δ hB 1 w := (rfl)

/-- Membership in `deligneLusztigSet T δ hB w`. -/
@[simp, grind =]
theorem mem_deligneLusztigSet_iff (w : T.WeylGroup) (c : G ⧸ T.subgroupB) :
    c ∈ deligneLusztigSet T δ hB w ↔ weylDist T c (chamberAut T δ hB c) = w := by
  rw [deligneLusztigSet_def, mem_lusztigSet_iff, one_smul]

/-- Coset criterion: $g B \in X_w(\delta) \iff g^{-1} \delta(g) \in C(w)$. -/
@[grind =]
theorem mk_mem_deligneLusztigSet_iff (w : T.WeylGroup) (g : G) :
    (g : G ⧸ T.subgroupB) ∈ deligneLusztigSet T δ hB w ↔ g⁻¹ * δ g ∈ T.bruhatCell w := by
  rw [deligneLusztigSet_def, mk_mem_lusztigSet_iff, mul_one]

/-- If $x \in W_J$, then $\pi_J$ maps $X_x^\delta(\gamma)$ into $\mathcal{B}_{\gamma, \delta}^J$. -/
theorem residueProj_mem_parabolicSpringerSet (J : Set T.simple) (γ : G)
    {x : T.WeylGroup} (hx : x ∈ T.coxeterSystem.parabolic J) {c : G ⧸ T.subgroupB}
    (hc : c ∈ lusztigSet T δ hB γ x) :
    residueProj T J c ∈ parabolicSpringerSet T δ J γ := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c; rw [residueProj_mk]
  exact ⟨g, rfl, T.bruhatCell_subset_standardParabolic_of_mem_closure
    (coxeterSystem_parabolic T J ▸ hx) ((mk_mem_lusztigSet_iff T δ hB γ g x).mp hc)⟩

end WithB
end LusztigSets

section TwistedCentralizer
variable {G : Type*} [Group G]

/-- The **$\delta$-twisted centralizer** $Z_G^\delta(\gamma) = \{h \in G \mid
h^{-1} \gamma \delta(h) = \gamma\}$. -/
def twistedCentralizer (δ : G ≃* G) (γ : G) : Subgroup G where
  carrier := {h : G | h⁻¹ * γ * δ h = γ}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a * b)⁻¹ * γ * δ (a * b) = γ; rw [mul_inv_rev, map_mul]
    calc b⁻¹ * a⁻¹ * γ * (δ a * δ b) = b⁻¹ * (a⁻¹ * γ * δ a) * δ b := by group
      _ = γ := by rw [ha, hb]
  inv_mem' {a} ha := by
    change a⁻¹⁻¹ * γ * δ a⁻¹ = γ; rw [inv_inv, map_inv]
    calc a * γ * (δ a)⁻¹ = a * (a⁻¹ * γ * δ a) * (δ a)⁻¹ := by rw [ha]
      _ = γ := by group

/-- Definitional unfolding of `PaperLib.TitsSystem.twistedCentralizer`. -/
theorem twistedCentralizer_def (δ : G ≃* G) (γ : G) :
    (twistedCentralizer δ γ : Set G) = {h : G | h⁻¹ * γ * δ h = γ} := (rfl)

/-- Membership in `twistedCentralizer δ γ`: $h^{-1} \gamma \delta(h) = \gamma$. -/
@[simp, grind =]
theorem mem_twistedCentralizer_iff (δ : G ≃* G) (γ h : G) :
    h ∈ twistedCentralizer δ γ ↔ h⁻¹ * γ * δ h = γ := Iff.rfl

/-- Alternative characterization of `twistedCentralizer δ γ`: $\gamma \delta(h) = h \gamma$. -/
theorem mem_twistedCentralizer_iff_mul_eq (δ : G ≃* G) (γ h : G) :
    h ∈ twistedCentralizer δ γ ↔ γ * δ h = h * γ := by
  rw [mem_twistedCentralizer_iff]; refine ⟨fun H ↦ ?_, fun H ↦ ?_⟩
  · calc γ * δ h = h * (h⁻¹ * γ * δ h) := by group
      _ = h * γ := by rw [H]
  · calc h⁻¹ * γ * δ h = h⁻¹ * (γ * δ h) := by group
      _ = γ := by rw [H]; group

/-- Conjugation by $x \in G$ gives $Z_G^\delta(x^{-1} \gamma \delta(x)) \simeq_*
Z_G^\delta(\gamma)$. -/
def twistedCentralizerConjEquiv (δ : G ≃* G) (γ x : G) :
    twistedCentralizer δ (x⁻¹ * γ * δ x) ≃* twistedCentralizer δ γ where
  toFun h := ⟨x * h.1 * x⁻¹, by
    have hh := h.2; rw [mem_twistedCentralizer_iff] at hh ⊢
    rw [mul_inv_rev, mul_inv_rev, inv_inv, map_mul, map_mul, map_inv]
    calc x * (h.1⁻¹ * x⁻¹) * γ * (δ x * δ h.1 * (δ x)⁻¹)
        = x * (h.1⁻¹ * (x⁻¹ * γ * δ x) * δ h.1) * (δ x)⁻¹ := by group
      _ = γ := by rw [hh]; group⟩
  invFun h := ⟨x⁻¹ * h.1 * x, by
    have hh := h.2; rw [mem_twistedCentralizer_iff] at hh ⊢
    rw [mul_inv_rev, mul_inv_rev, inv_inv, map_mul, map_mul, map_inv]
    calc x⁻¹ * (h.1⁻¹ * x) * (x⁻¹ * γ * δ x) * ((δ x)⁻¹ * δ h.1 * δ x)
        = x⁻¹ * (h.1⁻¹ * γ * δ h.1) * δ x := by group
      _ = x⁻¹ * γ * δ x := by rw [hh]⟩
  left_inv _ := Subtype.ext (by group)
  right_inv _ := Subtype.ext (by group)
  map_mul' _ _ := Subtype.ext (by simp only [Subgroup.coe_mul, MulMemClass.mk_mul_mk]; group)

/-- Coercing `twistedCentralizerConjEquiv δ γ x h` to $G$ gives $x h x^{-1}$. -/
@[simp]
theorem coe_twistedCentralizerConjEquiv_apply (δ : G ≃* G) (γ x : G)
    (h : twistedCentralizer δ (x⁻¹ * γ * δ x)) :
    (twistedCentralizerConjEquiv δ γ x h : G) = x * (h : G) * x⁻¹ := (rfl)

section ActionOnSets
variable (T : TitsSystem G) (δ : G ≃* G) (hB : T.subgroupB.map δ.toMonoidHom = T.subgroupB)

/-- Left multiplication by elements of `twistedCentralizer δ γ` preserves `lusztigSet T`. -/
theorem smul_mem_lusztigSet {γ : G} (w : T.WeylGroup) {h : G}
    (hh : h ∈ twistedCentralizer δ γ) {c : G ⧸ T.subgroupB} (hc : c ∈ lusztigSet T δ hB γ w) :
    h • c ∈ lusztigSet T δ hB γ w := by
  rw [mem_lusztigSet_iff, chamberAut_smul, smul_smul,
    (mem_twistedCentralizer_iff_mul_eq δ γ h).mp hh, ← smul_smul, weylDist_smul]
  exact hc

/-- Left multiplication by $h \in Z_G^\delta(\gamma)$ stabilizes `lusztigSet T`. -/
theorem smul_mem_lusztigSet_iff {γ : G} (w : T.WeylGroup) {h : G}
    (hh : h ∈ twistedCentralizer δ γ) {c : G ⧸ T.subgroupB} :
    h • c ∈ lusztigSet T δ hB γ w ↔ c ∈ lusztigSet T δ hB γ w :=
  ⟨fun hhc ↦ by simpa only [inv_smul_smul] using
      smul_mem_lusztigSet T δ hB w ((twistedCentralizer δ γ).inv_mem hh) hhc,
    smul_mem_lusztigSet T δ hB w hh⟩

/-- Left multiplication by elements of `twistedCentralizer δ γ` preserves `springerSet T`. -/
theorem smul_mem_springerSet {γ h : G} (hh : h ∈ twistedCentralizer δ γ)
    {c : G ⧸ T.subgroupB} (hc : c ∈ springerSet T δ hB γ) :
    h • c ∈ springerSet T δ hB γ :=
  smul_mem_lusztigSet T δ hB 1 hh hc

/-- Left multiplication by $h \in Z_G^\delta(\gamma)$ stabilizes `springerSet T`. -/
theorem smul_mem_springerSet_iff {γ h : G} (hh : h ∈ twistedCentralizer δ γ)
    {c : G ⧸ T.subgroupB} :
    h • c ∈ springerSet T δ hB γ ↔ c ∈ springerSet T δ hB γ :=
  smul_mem_lusztigSet_iff T δ hB 1 hh

private lemma smul_mem_lusztigSet_of_twistedConj (γ x : G) (w : T.WeylGroup)
    (c : G ⧸ T.subgroupB) :
    x • c ∈ lusztigSet T δ hB γ w ↔ c ∈ lusztigSet T δ hB (x⁻¹ * γ * δ x) w := by
  rw [mem_lusztigSet_iff, mem_lusztigSet_iff, chamberAut_smul, smul_smul,
    (by group : γ * δ x = x * (x⁻¹ * γ * δ x)), ← smul_smul, weylDist_smul]

/-- **Twisted conjugacy transport**: $c \mapsto x \cdot c$ restricts to
$X_w^\delta(x^{-1} \gamma \delta(x)) \simeq X_w^\delta(\gamma)$. -/
noncomputable def lusztigSetConjEquiv (γ x : G) (w : T.WeylGroup) :
    lusztigSet T δ hB (x⁻¹ * γ * δ x) w ≃ lusztigSet T δ hB γ w where
  toFun c := ⟨x • c.1, (smul_mem_lusztigSet_of_twistedConj T δ hB γ x w c.1).mpr c.2⟩
  invFun c := ⟨x⁻¹ • c.1, (smul_mem_lusztigSet_of_twistedConj T δ hB γ x w (x⁻¹ • c.1)).mp
    (by simpa only [smul_inv_smul] using c.2)⟩
  left_inv c := Subtype.ext (inv_smul_smul x c.1)
  right_inv c := Subtype.ext (smul_inv_smul x c.1)

/-- Coercing `lusztigSetConjEquiv T δ hB γ x w c` to $G / B$ yields $x \cdot c$. -/
@[simp, grind =]
theorem coe_lusztigSetConjEquiv_apply (γ x : G) (w : T.WeylGroup)
    (c : lusztigSet T δ hB (x⁻¹ * γ * δ x) w) :
    (lusztigSetConjEquiv T δ hB γ x w c : G ⧸ T.subgroupB) = x • (c : G ⧸ T.subgroupB) := (rfl)

/-- `lusztigSetConjEquiv T` intertwines the twisted centralizer actions. -/
theorem coe_lusztigSetConjEquiv_smul (γ x : G) (w : T.WeylGroup)
    (h : twistedCentralizer δ (x⁻¹ * γ * δ x)) (c : lusztigSet T δ hB (x⁻¹ * γ * δ x) w) :
    (lusztigSetConjEquiv T δ hB γ x w
      ⟨(h : G) • (c : G ⧸ T.subgroupB), smul_mem_lusztigSet T δ hB w h.2 c.2⟩ : G ⧸ T.subgroupB) =
      (twistedCentralizerConjEquiv δ γ x h : G) •
        (lusztigSetConjEquiv T δ hB γ x w c : G ⧸ T.subgroupB) := by
  rw [coe_lusztigSetConjEquiv_apply, coe_lusztigSetConjEquiv_apply,
    coe_twistedCentralizerConjEquiv_apply, smul_smul, smul_smul]
  exact congrArg (· • (c : G ⧸ T.subgroupB)) (by group : x * (h : G) = (x * (h : G) * x⁻¹) * x)

end ActionOnSets
end TwistedCentralizer

section ParabolicLeviFiber
variable {G : Type*} [Group G] (δ : G ≃* G)

/-- Quotient automorphism $G / U \simeq_* G / U$ induced by $\delta$ preserving $U$. -/
noncomputable def quotientAut (U : Subgroup G) [U.Normal] (hU : U.map δ.toMonoidHom = U) :
    G ⧸ U ≃* G ⧸ U := QuotientGroup.congr U U δ hU

/-- Action of `quotientAut δ U hU` on $g U$. -/
@[simp, grind =]
theorem quotientAut_mk (U : Subgroup G) [U.Normal] (hU : U.map δ.toMonoidHom = U) (g : G) :
    quotientAut δ U hU (g : G ⧸ U) = (δ g : G ⧸ U) := (rfl)

section WithTits
variable (T : TitsSystem G)

/-- Restriction of $\delta : G \simeq_* G$ to a $\delta$-stable parabolic subgroup $P_J$. -/
noncomputable def parabolicAut (J : Set T.simple)
    (hPJ : (T.standardParabolic J).map δ.toMonoidHom = T.standardParabolic J) :
    T.standardParabolic J ≃* T.standardParabolic J := subgroupAutOfMapEq δ hPJ

/-- Coercing `parabolicAut δ T J hPJ p` to $G$ gives $\delta(p)$. -/
@[simp, grind =]
theorem coe_parabolicAut_apply (J : Set T.simple)
    (hPJ : (T.standardParabolic J).map δ.toMonoidHom = T.standardParabolic J)
    (p : T.standardParabolic J) : (parabolicAut δ T J hPJ p : G) = δ (p : G) := (rfl)

end WithTits

section WithTitsB
variable (T : TitsSystem G) (hB : T.subgroupB.map δ.toMonoidHom = T.subgroupB)

include hB in
/-- The Borel subgroup of `T.parabolicTitsSystem J` is preserved by `parabolicAut δ T J hPJ`. -/
theorem parabolicTitsSystem_subgroupB_map_parabolicAut (J : Set T.simple)
    (hPJ : (T.standardParabolic J).map δ.toMonoidHom = T.standardParabolic J) :
    (T.parabolicTitsSystem J).subgroupB.map (parabolicAut δ T J hPJ).toMonoidHom =
      (T.parabolicTitsSystem J).subgroupB := by
  ext p; rw [Subgroup.mem_map, T.parabolicTitsSystem_subgroupB, Subgroup.mem_subgroupOf]
  refine ⟨fun ⟨q, hq, hqp⟩ ↦ ?_, fun hp ↦
    ⟨(parabolicAut δ T J hPJ).symm p, ?_, (parabolicAut δ T J hPJ).apply_symm_apply p⟩⟩
  · rw [Subgroup.mem_subgroupOf] at hq
    have hq' := congrArg Subtype.val hqp
    rw [MulEquiv.coe_toMonoidHom, coe_parabolicAut_apply] at hq'
    exact hq' ▸ (map_subgroup_mem_iff δ hB).mpr hq
  · rw [Subgroup.mem_subgroupOf, parabolicAut, coe_subgroupAutOfMapEq_symm]
    exact symm_mem_of_map_eq δ hB hp

private lemma parabolic_mul_mem_lusztigSet_iff (J : Set T.simple)
    (hPJ : (T.standardParabolic J).map δ.toMonoidHom = T.standardParabolic J)
    {γ g : G} (hg : g⁻¹ * γ * δ g ∈ T.standardParabolic J)
    (x : (T.parabolicTitsSystem J).WeylGroup) (p : T.standardParabolic J) :
    ((g * (p : G)) : G ⧸ T.subgroupB) ∈
        lusztigSet T δ hB γ (T.parabolicWeylGroupMulEquiv J x : T.WeylGroup) ↔
      (p : T.standardParabolic J ⧸ (T.parabolicTitsSystem J).subgroupB) ∈
        lusztigSet (T.parabolicTitsSystem J) (parabolicAut δ T J hPJ)
          (parabolicTitsSystem_subgroupB_map_parabolicAut δ T hB J hPJ)
          ⟨g⁻¹ * γ * δ g, hg⟩ x := by
  rw [mk_mem_lusztigSet_iff, mk_mem_lusztigSet_iff, T.parabolicTitsSystem_bruhatCell,
    Set.mem_preimage, Subgroup.coe_subtype]
  have heq : (g * (p : G))⁻¹ * γ * δ (g * (p : G)) =
      ((p⁻¹ * ⟨g⁻¹ * γ * δ g, hg⟩ * parabolicAut δ T J hPJ p : T.standardParabolic J) : G) := by
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, coe_parabolicAut_apply]; rw [map_mul]; group
  rw [heq]

private lemma out_mul_mem_parabolicB (J : Set T.simple) (g : G) (p : T.standardParabolic J)
    (hp : g⁻¹ * Quotient.out ((g * (p : G) : G) : G ⧸ T.subgroupB) ∈ T.standardParabolic J) :
    (⟨g⁻¹ * Quotient.out ((g * (p : G) : G) : G ⧸ T.subgroupB), hp⟩ :
        T.standardParabolic J)⁻¹ * p ∈ (T.parabolicTitsSystem J).subgroupB := by
  rw [T.parabolicTitsSystem_subgroupB, Subgroup.mem_subgroupOf, Subgroup.coe_mul,
    InvMemClass.coe_inv]
  have hout : (Quotient.out ((g * (p : G) : G) : G ⧸ T.subgroupB))⁻¹ * (g * (p : G)) ∈
      T.subgroupB := QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
  exact (by group : (Quotient.out ((g * (p : G) : G) : G ⧸ T.subgroupB))⁻¹ * (g * (p : G)) =
    (g⁻¹ * Quotient.out ((g * (p : G) : G) : G ⧸ T.subgroupB))⁻¹ * (p : G)) ▸ hout

/-- **Parabolic residue fiber identification**: the $\pi_J$-fiber over $g P_J$ in
$X_x^\delta(\gamma)$ identifies with the twisted Lusztig set in `T.parabolicTitsSystem J`. -/
noncomputable def residueFiberLusztigEquiv (J : Set T.simple)
    (hPJ : (T.standardParabolic J).map δ.toMonoidHom = T.standardParabolic J)
    {γ g : G} (hg : g⁻¹ * γ * δ g ∈ T.standardParabolic J)
    (x : (T.parabolicTitsSystem J).WeylGroup) :
    {c : G ⧸ T.subgroupB //
        c ∈ lusztigSet T δ hB γ (T.parabolicWeylGroupMulEquiv J x : T.WeylGroup) ∧
        residueProj T J c = (g : G ⧸ T.standardParabolic J)} ≃
      lusztigSet (T.parabolicTitsSystem J) (parabolicAut δ T J hPJ)
        (parabolicTitsSystem_subgroupB_map_parabolicAut δ T hB J hPJ)
        ⟨g⁻¹ * γ * δ g, hg⟩ x := by
  let toFun : {c : G ⧸ T.subgroupB //
      c ∈ lusztigSet T δ hB γ (T.parabolicWeylGroupMulEquiv J x : T.WeylGroup) ∧
      residueProj T J c = (g : G ⧸ T.standardParabolic J)} →
      lusztigSet (T.parabolicTitsSystem J) (parabolicAut δ T J hPJ)
        (parabolicTitsSystem_subgroupB_map_parabolicAut δ T hB J hPJ)
        ⟨g⁻¹ * γ * δ g, hg⟩ x :=
    fun c ↦
      let h := Quotient.out c.1
      have hc_out : (h : G ⧸ T.subgroupB) = c.1 := QuotientGroup.out_eq' c.1
      have hproj : (h : G ⧸ T.standardParabolic J) = (g : G ⧸ T.standardParabolic J) := by
        simpa only [← residueProj_mk T J h, hc_out] using c.2.2
      let p : T.standardParabolic J := ⟨g⁻¹ * h, QuotientGroup.eq.mp hproj.symm⟩
      have hgp : ((g * (p : G)) : G ⧸ T.subgroupB) = c.1 := by
        simpa only [p, mul_inv_cancel_left] using hc_out
      ⟨(p : T.standardParabolic J ⧸ (T.parabolicTitsSystem J).subgroupB),
        (parabolic_mul_mem_lusztigSet_iff δ T hB J hPJ hg x p).mp (hgp.symm ▸ c.2.1)⟩
  refine Equiv.ofBijective toFun ⟨fun c₁ c₂ hEq ↦ ?_, fun q ↦ ?_⟩
  · have hEq' := QuotientGroup.eq.mp (congrArg Subtype.val hEq)
    rw [T.parabolicTitsSystem_subgroupB, Subgroup.mem_subgroupOf] at hEq'
    have h12 : (Quotient.out c₁.1)⁻¹ * Quotient.out c₂.1 ∈ T.subgroupB :=
      (by group : (g⁻¹ * Quotient.out c₁.1)⁻¹ * (g⁻¹ * Quotient.out c₂.1) =
        (Quotient.out c₁.1)⁻¹ * Quotient.out c₂.1) ▸ hEq'
    exact Subtype.ext <| (QuotientGroup.out_eq' c₁.1).symm.trans <|
      (QuotientGroup.eq.mpr h12).trans (QuotientGroup.out_eq' c₂.1)
  · obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective q.1
    have hq_mem : (p : T.standardParabolic J ⧸ (T.parabolicTitsSystem J).subgroupB) ∈
        lusztigSet (T.parabolicTitsSystem J) (parabolicAut δ T J hPJ)
          (parabolicTitsSystem_subgroupB_map_parabolicAut δ T hB J hPJ)
          ⟨g⁻¹ * γ * δ g, hg⟩ x := by
      rw [hp]; exact q.2
    have hproj : residueProj T J ((g * (p : G)) : G ⧸ T.subgroupB) =
        (g : G ⧸ T.standardParabolic J) := by
      rw [residueProj_mk, QuotientGroup.eq]
      exact (by group : (g * (p : G))⁻¹ * g = (p : G)⁻¹) ▸ (T.standardParabolic J).inv_mem p.2
    exact ⟨⟨((g * (p : G)) : G ⧸ T.subgroupB),
        ⟨(parabolic_mul_mem_lusztigSet_iff δ T hB J hPJ hg x p).mpr hq_mem, hproj⟩⟩,
      Subtype.ext ((QuotientGroup.eq.mpr (out_mul_mem_parabolicB T J g p _)).trans hp)⟩

/-- Evaluation of `residueFiberLusztigEquiv` on coset representative $g p B$ ($p \in P_J$). -/
@[simp]
theorem coe_residueFiberLusztigEquiv_mk (J : Set T.simple)
    (hPJ : (T.standardParabolic J).map δ.toMonoidHom = T.standardParabolic J)
    {γ g : G} (hg : g⁻¹ * γ * δ g ∈ T.standardParabolic J)
    (x : (T.parabolicTitsSystem J).WeylGroup) (p : T.standardParabolic J)
    (hp : ((g * (p : G)) : G ⧸ T.subgroupB) ∈
        lusztigSet T δ hB γ (T.parabolicWeylGroupMulEquiv J x : T.WeylGroup) ∧
      residueProj T J ((g * (p : G)) : G ⧸ T.subgroupB) = (g : G ⧸ T.standardParabolic J)) :
    (residueFiberLusztigEquiv δ T hB J hPJ hg x ⟨((g * (p : G)) : G ⧸ T.subgroupB), hp⟩ :
        T.standardParabolic J ⧸ (T.parabolicTitsSystem J).subgroupB) =
      (p : T.standardParabolic J ⧸ (T.parabolicTitsSystem J).subgroupB) :=
  QuotientGroup.eq.mpr (out_mul_mem_parabolicB T J g p _)

include hB in
/-- The Borel subgroup of `quotient T U hUB` is preserved by `quotientAut δ U hU`. -/
theorem quotient_subgroupB_map_quotientAut (U : Subgroup G) [U.Normal]
    (hUB : U ≤ T.subgroupB) (hU : U.map δ.toMonoidHom = U) :
    (quotient T U hUB).subgroupB.map (quotientAut δ U hU).toMonoidHom =
      (quotient T U hUB).subgroupB := by
  rw [quotient_subgroupB T U hUB, Subgroup.map_map]
  have hcomp : (quotientAut δ U hU).toMonoidHom.comp (QuotientGroup.mk' U) =
      (QuotientGroup.mk' U).comp δ.toMonoidHom := by ext g; rfl
  rw [hcomp, ← Subgroup.map_map, hB]

/-- **Quotient invariance of twisted Lusztig sets**: $X_w^\delta(\gamma) \simeq
\bar{X}_{\Psi_U(w)}^{\bar{\delta}}(\bar{\gamma})$ for $U \trianglelefteq G$, $U \le B$. -/
noncomputable def quotientLusztigEquiv (U : Subgroup G) [U.Normal]
    (hUB : U ≤ T.subgroupB) (hU : U.map δ.toMonoidHom = U) (γ : G) (w : T.WeylGroup) :
    lusztigSet T δ hB γ w ≃
      lusztigSet (quotient T U hUB) (quotientAut δ U hU)
        (quotient_subgroupB_map_quotientAut δ T hB U hUB hU) (γ : G ⧸ U)
        (quotientWeylEquiv T U hUB w) := by
  let TQ := quotient T U hUB
  let e0 : (G ⧸ T.subgroupB) ≃ ((G ⧸ U) ⧸ TQ.subgroupB) :=
    { toFun := Quotient.map' (QuotientGroup.mk' U) fun x y h ↦ by
        rw [QuotientGroup.leftRel_apply] at h ⊢
        rw [← map_inv, ← map_mul, quotient_subgroupB T U hUB]; exact Subgroup.mem_map_of_mem _ h
      invFun := fun q ↦ Quotient.liftOn' q
        (fun x : G ⧸ U ↦ Quotient.liftOn' x (fun g : G ↦ (g : G ⧸ T.subgroupB))
          fun _ _ h ↦ QuotientGroup.eq.mpr (hUB (QuotientGroup.leftRel_apply.mp h)))
        fun x₁ x₂ h ↦ by
          induction x₁ using QuotientGroup.induction_on with | H g₁ =>
          induction x₂ using QuotientGroup.induction_on with | H g₂ =>
          rw [QuotientGroup.leftRel_apply] at h
          change (g₁ : G ⧸ T.subgroupB) = (g₂ : G ⧸ T.subgroupB)
          rw [QuotientGroup.eq, ← comap_map_mk_subgroupB T U hUB, Subgroup.mem_comap, map_mul,
            map_inv, ← quotient_subgroupB T U hUB]; exact h
      left_inv c := by induction c using QuotientGroup.induction_on; rfl
      right_inv q := by
        induction q using QuotientGroup.induction_on with | H x =>
        induction x using QuotientGroup.induction_on with | H g => rfl }
  refine e0.subtypeEquiv fun c ↦ ?_
  induction c using QuotientGroup.induction_on with | H g =>
  change (g : G ⧸ T.subgroupB) ∈ _ ↔ ((g : G ⧸ U) : (G ⧸ U) ⧸ TQ.subgroupB) ∈ _
  rw [mk_mem_lusztigSet_iff, mk_mem_lusztigSet_iff]
  exact (congrArg (g⁻¹ * γ * δ g ∈ ·) (preimage_quotient_bruhatCell T U hUB w)).symm.to_iff

/-- Coercing `quotientLusztigEquiv` on $g B$ gives $(g U) \bar{B}$. -/
@[simp]
theorem coe_quotientLusztigEquiv_mk (U : Subgroup G) [U.Normal] (hUB : U ≤ T.subgroupB)
    (hU : U.map δ.toMonoidHom = U) (γ : G) (w : T.WeylGroup) (g : G)
    (hg : (g : G ⧸ T.subgroupB) ∈ lusztigSet T δ hB γ w) :
    (quotientLusztigEquiv δ T hB U hUB hU γ w ⟨(g : G ⧸ T.subgroupB), hg⟩ :
        (G ⧸ U) ⧸ (quotient T U hUB).subgroupB) =
      ((g : G ⧸ U) : (G ⧸ U) ⧸ (quotient T U hUB).subgroupB) := (rfl)

/-- **Parabolic Levi fiber identification**: the $\pi_J$-fiber over $g P_J$ in $X_x^\delta(\gamma)$
identifies with the twisted Lusztig set in the Levi quotient $P_J / U$. -/
noncomputable def parabolicLeviFiberLusztigEquiv (J : Set T.simple)
    (hPJ : (T.standardParabolic J).map δ.toMonoidHom = T.standardParabolic J)
    (U : Subgroup (T.standardParabolic J)) [U.Normal]
    (hUB : U ≤ (T.parabolicTitsSystem J).subgroupB)
    (hU : U.map (parabolicAut δ T J hPJ).toMonoidHom = U)
    {γ g : G} (hg : g⁻¹ * γ * δ g ∈ T.standardParabolic J)
    (x : (T.parabolicTitsSystem J).WeylGroup) :
    {c : G ⧸ T.subgroupB //
        c ∈ lusztigSet T δ hB γ (T.parabolicWeylGroupMulEquiv J x : T.WeylGroup) ∧
        residueProj T J c = (g : G ⧸ T.standardParabolic J)} ≃
      lusztigSet (quotient (T.parabolicTitsSystem J) U hUB)
        (quotientAut (parabolicAut δ T J hPJ) U hU)
        (quotient_subgroupB_map_quotientAut (parabolicAut δ T J hPJ) (T.parabolicTitsSystem J)
          (parabolicTitsSystem_subgroupB_map_parabolicAut δ T hB J hPJ) U hUB hU)
        ((⟨g⁻¹ * γ * δ g, hg⟩ : T.standardParabolic J) : T.standardParabolic J ⧸ U)
        (quotientWeylEquiv (T.parabolicTitsSystem J) U hUB x) :=
  (residueFiberLusztigEquiv δ T hB J hPJ hg x).trans
    (quotientLusztigEquiv (parabolicAut δ T J hPJ) (T.parabolicTitsSystem J)
      (parabolicTitsSystem_subgroupB_map_parabolicAut δ T hB J hPJ) U hUB hU
      ⟨g⁻¹ * γ * δ g, hg⟩ x)

/-- Evaluation of `parabolicLeviFiberLusztigEquiv` on coset $g p B$ ($p \in P_J$). -/
@[simp]
theorem coe_parabolicLeviFiberLusztigEquiv_mk (J : Set T.simple)
    (hPJ : (T.standardParabolic J).map δ.toMonoidHom = T.standardParabolic J)
    (U : Subgroup (T.standardParabolic J)) [U.Normal]
    (hUB : U ≤ (T.parabolicTitsSystem J).subgroupB)
    (hU : U.map (parabolicAut δ T J hPJ).toMonoidHom = U)
    {γ g : G} (hg : g⁻¹ * γ * δ g ∈ T.standardParabolic J)
    (x : (T.parabolicTitsSystem J).WeylGroup) (p : T.standardParabolic J)
    (hp : ((g * (p : G)) : G ⧸ T.subgroupB) ∈
        lusztigSet T δ hB γ (T.parabolicWeylGroupMulEquiv J x : T.WeylGroup) ∧
      residueProj T J ((g * (p : G)) : G ⧸ T.subgroupB) = (g : G ⧸ T.standardParabolic J)) :
    (parabolicLeviFiberLusztigEquiv δ T hB J hPJ U hUB hU hg x
        ⟨((g * (p : G)) : G ⧸ T.subgroupB), hp⟩ :
        (T.standardParabolic J ⧸ U) ⧸ (quotient (T.parabolicTitsSystem J) U hUB).subgroupB) =
      ((p : T.standardParabolic J ⧸ U) :
        (T.standardParabolic J ⧸ U) ⧸ (quotient (T.parabolicTitsSystem J) U hUB).subgroupB) := by
  dsimp only [parabolicLeviFiberLusztigEquiv, Equiv.trans_apply]
  have h1 := coe_residueFiberLusztigEquiv_mk δ T hB J hPJ hg x p hp
  let r := residueFiberLusztigEquiv δ T hB J hPJ hg x ⟨((g * (p : G)) : G ⧸ T.subgroupB), hp⟩
  have hp_mem : (p : T.standardParabolic J ⧸ (T.parabolicTitsSystem J).subgroupB) ∈
      lusztigSet (T.parabolicTitsSystem J) (parabolicAut δ T J hPJ)
        (parabolicTitsSystem_subgroupB_map_parabolicAut δ T hB J hPJ)
        ⟨g⁻¹ * γ * δ g, hg⟩ x := by
    rw [← h1]; exact r.2
  rw [show residueFiberLusztigEquiv δ T hB J hPJ hg x
      ⟨((g * (p : G)) : G ⧸ T.subgroupB), hp⟩ =
    ⟨(p : T.standardParabolic J ⧸ (T.parabolicTitsSystem J).subgroupB), hp_mem⟩ from Subtype.ext h1]
  exact coe_quotientLusztigEquiv_mk (parabolicAut δ T J hPJ) (T.parabolicTitsSystem J)
    (parabolicTitsSystem_subgroupB_map_parabolicAut δ T hB J hPJ) U hUB hU
    ⟨g⁻¹ * γ * δ g, hg⟩ x p hp_mem

end WithTitsB
end ParabolicLeviFiber

end PaperLib.TitsSystem

namespace PaperLib

open TauCeti

section TwistedLusztigWitnesses

private instance instNontrivialRatUnits' : Nontrivial ℚˣ where
  exists_pair_ne := ⟨1, -1, by decide⟩

private lemma map_refl_eq {G : Type*} [Group G] (H : Subgroup G) :
    H.map (MulEquiv.refl G).toMonoidHom = H := Subgroup.map_id H

/-- Concrete `[Nontrivial]` witnesses for twisted Springer and Lusztig sets on
$\mathrm{GL}_2(\mathbb{Q})$. -/
theorem twistedLusztig_witnesses_gl2_rat :
    ∃ (T : TitsSystem (Matrix.GeneralLinearGroup (Fin 2) ℚ))
      (δ : Matrix.GeneralLinearGroup (Fin 2) ℚ ≃* Matrix.GeneralLinearGroup (Fin 2) ℚ)
      (hB : T.subgroupB.map δ.toMonoidHom = T.subgroupB)
      (u₁ s₀ γ_rot : Matrix.GeneralLinearGroup (Fin 2) ℚ) (w : T.WeylGroup),
      Nontrivial (Matrix.GeneralLinearGroup (Fin 2) ℚ ⧸ T.subgroupB) ∧
        ((1 : Matrix.GeneralLinearGroup (Fin 2) ℚ) : _ ⧸ T.subgroupB) ∈
          TitsSystem.springerSet T δ hB u₁ ∧
        (s₀ : _ ⧸ T.subgroupB) ∉ TitsSystem.springerSet T δ hB u₁ ∧
        ((1 : Matrix.GeneralLinearGroup (Fin 2) ℚ) : _ ⧸ T.subgroupB) ∈
          TitsSystem.lusztigSet T δ hB s₀ w ∧
        w ≠ 1 ∧ TitsSystem.springerSet T δ hB γ_rot = ∅ := by
  let T := glTitsSystem ℚ 1; let δ := MulEquiv.refl (Matrix.GeneralLinearGroup (Fin 2) ℚ)
  let hB := map_refl_eq T.subgroupB
  let u₁ := transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ℚ)
  let s₀ : Matrix.GeneralLinearGroup (Fin 2) ℚ := glTitsSystemSimpleRep ℚ 1 0
  let γ_rot := s₀ * diagGL (fun i ↦ if i = 0 then (1 : ℚˣ) else (-1 : ℚˣ))
  refine ⟨T, δ, hB, u₁, s₀, γ_rot, (glTitsSystemSimple ℚ 1 0 : T.WeylGroup),
    nontrivial_quotient_glTitsSystem ℚ 1, ?_, ?_, ?_, T.simple_ne_one (glTitsSystemSimple ℚ 1 0).2,
    ?_⟩
  · rw [TitsSystem.mk_mem_springerSet_iff, inv_one, one_mul, MulEquiv.refl_apply, mul_one,
      glTitsSystem_subgroupB]
    exact transvectionUnit_mem_upperTriangularGroup (by decide : (0 : Fin 2) < 1) (1 : ℚ)
  · rw [TitsSystem.mk_mem_springerSet_iff, MulEquiv.refl_apply, glTitsSystem_subgroupB]
    intro hmem
    have hentry := UpperTriangularGroup.mem_iff.mp hmem (i := 1) (j := 0) (by decide)
    have hs0_inv : s₀⁻¹ = s₀ := inv_eq_of_mul_eq_one_right <| Units.ext <| by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [s₀, coe_glTitsSystemSimpleRep, permutationGL_coe, Equiv.Perm.permMatrix]
    rw [hs0_inv] at hentry; change (s₀.val * u₁.val * s₀.val) 1 0 = 0 at hentry
    simp only [u₁, s₀, coe_glTitsSystemSimpleRep, coe_transvectionUnit, Matrix.transvection,
      permutationGL_coe, Equiv.Perm.permMatrix, Matrix.mul_apply, Fin.sum_univ_two] at hentry
    norm_num at hentry
  · rw [TitsSystem.mk_mem_lusztigSet_iff, inv_one, one_mul, MulEquiv.refl_apply, mul_one,
      coe_glTitsSystemSimple, T.bruhatCell_mk]
    exact DoubleCoset.mem_doubleCoset_self _ _ _
  · rw [Set.eq_empty_iff_forall_notMem]; intro c hc
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    rw [TitsSystem.mk_mem_springerSet_iff, MulEquiv.refl_apply, glTitsSystem_subgroupB] at hc
    have hconj := UpperTriangularGroup.mem_iff.mp hc (i := 1) (j := 0) (by decide)
    let r : ℚ := (g⁻¹ * γ_rot * g).val 0 0
    have hcol : ∀ i : Fin 2, (γ_rot.val * g.val) i 0 = r * g.val i 0 := fun i ↦ by
      have hmul : (g.val * (g⁻¹ * γ_rot * g).val) i 0 = (γ_rot.val * g.val) i 0 :=
        congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) ℚ ↦ M.val i 0)
          (by group : g * (g⁻¹ * γ_rot * g) = γ_rot * g)
      rw [← hmul, Matrix.mul_apply, Fin.sum_univ_two, hconj, mul_zero, add_zero, mul_comm]
    have h0 := hcol 0; have h1 := hcol 1
    have hγ : γ_rot.val = Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else 0) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [γ_rot, s₀, coe_glTitsSystemSimpleRep, permutationGL_coe, diagGL_coe,
          Matrix.mul_apply, Equiv.Perm.permMatrix]
    rw [hγ, Matrix.mul_apply, Fin.sum_univ_two] at h0 h1
    simp only [Matrix.of_apply, zero_mul, zero_add, one_mul, neg_mul, Fin.isValue, ↓reduceIte,
      one_ne_zero, add_zero] at h0 h1
    have hsq : (r ^ 2 + 1) * g.val 0 0 = 0 :=
      (by ring : (r ^ 2 + 1) * g.val 0 0 = r * (r * g.val 0 0) + g.val 0 0).trans <|
        by rw [← h0, h1]; ring
    have hv0 : g.val 0 0 = 0 := hsq |> mul_eq_zero.mp |>.resolve_left (by positivity)
    have hv1 : g.val 1 0 = 0 := neg_eq_zero.mp (by rw [hv0, mul_zero] at h0; exact h0)
    exact (Matrix.GeneralLinearGroup.det g).ne_zero
      ((Matrix.GeneralLinearGroup.val_det_apply g).trans
        (by rw [Matrix.det_fin_two, hv0, hv1]; ring))

end TwistedLusztigWitnesses
end PaperLib
