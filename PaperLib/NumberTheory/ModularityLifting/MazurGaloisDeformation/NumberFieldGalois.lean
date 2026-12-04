module

public import PaperLib.NumberTheory.GaloisDeformation.CentralizerRigidity
public import PaperLib.NumberTheory.ModularityLifting.DeformationBridges
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# $S$-Ramified Galois Quotients $G_{F, S}$ and Classical Matrix-Spanning Witnesses

Under standard Lean axioms, this module formalizes the topological quotient construction of
$S$-ramified Galois groups $G_{F, S}$ together with the Burnside matrix-spanning criterion for
scalar centralizers, characteristic-free $\mathrm{GL}_2$ and $\mathrm{GL}_1$ commutant witnesses,
and concrete $\mathbb{Z}_p$ discrete valuation ring and finite $\mathrm{GL}_2(\mathbb{F}_p)$
witnesses for Mazur's condition $\Phi_p$:

1. **$S$-ramified topological quotients and $\Phi_p$ transfer**: for any topological group $G$
   and inertia family $\{I_v\}$ indexed by `Places`, `MazurDeformation.outsideInertiaNormalClosure`
   constructs the closed normal subgroup $N_S = \overline{\langle \bigcup_{v \notin S} I_v \rangle}$
   and `MazurDeformation.SRamifiedGaloisGroup` forms the quotient topological group
   $G_{F, S} = G / N_S$ with canonical open quotient homomorphism
   `MazurDeformation.toSRamifiedQuotient`. Open-kernel (and discrete-target continuous)
   representations factor uniquely through $G_{F, S}$ iff they vanish on all $I_v$ for $v \notin S$,
   specializing directly to field extensions $\mathrm{Gal}(K/F)$ equipped with the Krull topology,
   and Mazur's $\Phi_p$ finiteness condition descends along arbitrary normal quotients $G / N$ and
   hence to $G_{F, S}$.
2. **Burnside matrix-spanning criterion and characteristic-free $\mathrm{GL}_2$ centralizers**:
   over any commutative ring $R$, if the $R$-linear span of the image of
   $\rho_0 : G \to \mathrm{GL}_n(R)$ equals $M_n(R)$, then $\rho_0$ satisfies
   `GaloisDeformation.HasScalarCentralizer`. Using elementary transvections and the coordinate swap
   matrix without dividing by $2$, $\mathrm{GL}_2(R)$ spans $M_2(R)$ over every commutative ring
   $R$ (including characteristic $2$), yielding scalar centralizer for $\mathrm{id}_{\mathrm{GL}_2}$
   and unconditionally for every $\mathrm{GL}_1(R)$-valued representation.
3. **$p$-adic DVR residue witness, $\mathrm{GL}_2(\mathbb{F}_p)$, and inertia sharpness**:
   $\mathbb{Z}_p$ (`PadicInt p`) is a Noetherian local discrete valuation ring complete for its
   maximal ideal with surjective reduction `PadicInt.toZMod` onto $\mathbb{Z}/p\mathbb{Z}$ of
   kernel $\mathfrak{m}_{\mathbb{Z}_p}$; $\mathrm{GL}_2(\mathbb{F}_p)$ simultaneously satisfies
   Mazur's $\Phi_p$ condition and scalar centralizer; and an explicit Klein four-group witness on
   `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` shows sharpness of the ramification set
   when $S_1 \subseteq S_2$.

## References

* B. Mazur, *Deforming Galois representations*, in *Galois Groups over $\mathbb{Q}$*, Math. Sci.
  Res. Inst. Publ., vol. 16, Springer, 1989, pp. 385–437 (Section 1.9).
* G. Böckle, *Deformations of Galois representations*, in *Elliptic Curves, Hilbert Modular Forms
  and Galois Deformations*, Birkhäuser, 2013, pp. 107–146 (Section 3.2).

## Main declarations

* `MazurDeformation.outsideInertiaNormalClosure`,
  `MazurDeformation.instNormalOutsideInertiaNormalClosure`,
  `MazurDeformation.isClosed_outsideInertiaNormalClosure`,
  `MazurDeformation.inertia_le_outsideInertiaNormalClosure`,
  `MazurDeformation.outsideInertiaNormalClosure_anti`
* `MazurDeformation.SRamifiedGaloisGroup`, `MazurDeformation.toSRamifiedQuotient`,
  `MazurDeformation.continuous_toSRamifiedQuotient`,
  `MazurDeformation.isOpenQuotientMap_toSRamifiedQuotient`,
  `MazurDeformation.isQuotientMap_toSRamifiedQuotient`,
  `MazurDeformation.mapSRamifiedOfSubset`
* `MazurDeformation.continuous_hom_iff_isOpen_ker`,
  `MazurDeformation.forall_inertia_eq_one_iff_outsideInertiaNormalClosure_le_ker`,
  `MazurDeformation.sRamifiedOpenKerHomEquiv`,
  `MazurDeformation.sRamifiedContinuousHomEquiv`,
  `MazurDeformation.existsUnique_continuous_sRamified_lift`,
  `MazurDeformation.existsUnique_continuous_sRamified_gl_lift`
* `MazurDeformation.satisfiesMazurPhiP_quotient`,
  `MazurDeformation.satisfiesMazurPhiP_sRamifiedGaloisGroup`,
  `MazurDeformation.FieldSRamifiedGaloisGroup`,
  `MazurDeformation.toFieldSRamifiedQuotient`,
  `MazurDeformation.existsUnique_continuous_fieldSRamified_lift`,
  `MazurDeformation.satisfiesMazurPhiP_fieldSRamifiedGaloisGroup`
* `MazurDeformation.exists_eq_scalar_of_commute_single`,
  `MazurDeformation.hasScalarCentralizer_of_span_eq_top`,
  `MazurDeformation.span_range_gl2_eq_top`,
  `MazurDeformation.hasScalarCentralizer_id_gl2`,
  `MazurDeformation.hasScalarCentralizer_of_surjective_gl2`,
  `MazurDeformation.hasScalarCentralizer_fin_one`,
  `MazurDeformation.hasScalarCentralizer_id_gl1`
* `MazurDeformation.padicInt_toZMod_surjective`,
  `MazurDeformation.padicInt_dvr_residue_witness`,
  `MazurDeformation.satisfiesMazurPhiP_sRamified_padicInt`,
  `MazurDeformation.satisfiesMazurPhiP_gl2_zmod`,
  `MazurDeformation.gl2_zmod_mazur_witness`,
  `MazurDeformation.sRamified_subset_sharpness`,
  `MazurDeformation.exists_kleinFour_sRamified_sharpness`
-/

@[expose] public section

open scoped MatrixGroups

namespace MazurDeformation

/-! ### 1. $S$-ramified topological Galois quotients $G_{F, S}$ and $\Phi_p$ transfer -/

section SRamifiedQuotient

variable {G Places : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Closed normal subgroup $N_S \trianglelefteq G$ topologically generated by all conjugates of
inertia subgroups `inertia v` at places $v \notin S$. -/
def outsideInertiaNormalClosure (S : Set Places) (inertia : Places → Subgroup G) : Subgroup G :=
  (Subgroup.normalClosure (⋃ v ∈ Sᶜ, (inertia v : Set G))).topologicalClosure

/-- Definitional unfolding of `MazurDeformation.outsideInertiaNormalClosure`. -/
theorem outsideInertiaNormalClosure_def (S : Set Places) (inertia : Places → Subgroup G) :
    outsideInertiaNormalClosure S inertia =
      (Subgroup.normalClosure (⋃ v ∈ Sᶜ, (inertia v : Set G))).topologicalClosure :=
  rfl

/-- `outsideInertiaNormalClosure S inertia` is a normal subgroup of `G`. -/
scoped instance instNormalOutsideInertiaNormalClosure
    (S : Set Places) (inertia : Places → Subgroup G) :
    (outsideInertiaNormalClosure S inertia).Normal :=
  Subgroup.is_normal_topologicalClosure
    (Subgroup.normalClosure (⋃ v ∈ Sᶜ, (inertia v : Set G)))

/-- `outsideInertiaNormalClosure S inertia` is a closed subset of `G`. -/
theorem isClosed_outsideInertiaNormalClosure (S : Set Places) (inertia : Places → Subgroup G) :
    IsClosed (outsideInertiaNormalClosure S inertia : Set G) :=
  Subgroup.isClosed_topologicalClosure _

/-- Every inertia subgroup `inertia v` at a place $v \notin S$ lies in
`outsideInertiaNormalClosure S inertia`. -/
theorem inertia_le_outsideInertiaNormalClosure {S : Set Places} {inertia : Places → Subgroup G}
    {v : Places} (hv : v ∉ S) :
    inertia v ≤ outsideInertiaNormalClosure S inertia := by
  intro γ hγ
  apply Subgroup.le_topologicalClosure
  apply Subgroup.subset_normalClosure
  exact Set.mem_biUnion hv hγ

/-- Enlarging the allowed ramification set $S_1 \subseteq S_2$ shrinks the outside-inertia normal
closure: $N_{S_2} \le N_{S_1}$. -/
theorem outsideInertiaNormalClosure_anti {S₁ S₂ : Set Places} (hS : S₁ ⊆ S₂)
    (inertia : Places → Subgroup G) :
    outsideInertiaNormalClosure S₂ inertia ≤ outsideInertiaNormalClosure S₁ inertia := by
  apply Subgroup.topologicalClosure_mono
  apply Subgroup.normalClosure_mono
  intro γ hγ
  rcases Set.mem_iUnion₂.mp hγ with ⟨v, hv, hγv⟩
  exact Set.mem_biUnion (fun hv₁ ↦ hv (hS hv₁)) hγv

/-- The $S$-ramified topological Galois group $G_{F, S} := G / N_S$, equipped with the quotient
group structure and quotient topology (`IsTopologicalGroup`). -/
abbrev SRamifiedGaloisGroup (S : Set Places) (inertia : Places → Subgroup G) : Type _ :=
  G ⧸ outsideInertiaNormalClosure S inertia

/-- Canonical quotient homomorphism $G \to G_{F, S}$ onto the $S$-ramified Galois group. -/
def toSRamifiedQuotient (S : Set Places) (inertia : Places → Subgroup G) :
    G →* SRamifiedGaloisGroup S inertia :=
  QuotientGroup.mk' (outsideInertiaNormalClosure S inertia)

/-- Evaluation of `toSRamifiedQuotient` agrees with `QuotientGroup.mk`. -/
@[simp, grind =]
theorem toSRamifiedQuotient_apply (S : Set Places) (inertia : Places → Subgroup G) (g : G) :
    toSRamifiedQuotient S inertia g = QuotientGroup.mk g :=
  rfl

/-- The kernel of `toSRamifiedQuotient S inertia` is `outsideInertiaNormalClosure S inertia`. -/
@[scoped simp, grind =]
theorem ker_toSRamifiedQuotient (S : Set Places) (inertia : Places → Subgroup G) :
    (toSRamifiedQuotient S inertia).ker = outsideInertiaNormalClosure S inertia :=
  QuotientGroup.ker_mk' (outsideInertiaNormalClosure S inertia)

/-- `toSRamifiedQuotient S inertia` is surjective. -/
theorem toSRamifiedQuotient_surjective (S : Set Places) (inertia : Places → Subgroup G) :
    Function.Surjective (toSRamifiedQuotient S inertia) :=
  QuotientGroup.mk'_surjective (outsideInertiaNormalClosure S inertia)

/-- `toSRamifiedQuotient S inertia` is continuous for the quotient topology on $G_{F, S}$. -/
@[continuity, fun_prop]
theorem continuous_toSRamifiedQuotient (S : Set Places) (inertia : Places → Subgroup G) :
    Continuous (toSRamifiedQuotient S inertia) :=
  QuotientGroup.continuous_mk

/-- `toSRamifiedQuotient S inertia` is an open quotient map. -/
theorem isOpenQuotientMap_toSRamifiedQuotient (S : Set Places) (inertia : Places → Subgroup G) :
    IsOpenQuotientMap (toSRamifiedQuotient S inertia) :=
  QuotientGroup.isOpenQuotientMap_mk

/-- `toSRamifiedQuotient S inertia` is a topological quotient map. -/
theorem isQuotientMap_toSRamifiedQuotient (S : Set Places) (inertia : Places → Subgroup G) :
    Topology.IsQuotientMap (toSRamifiedQuotient S inertia) :=
  (isOpenQuotientMap_toSRamifiedQuotient S inertia).isQuotientMap

/-- `toSRamifiedQuotient S inertia` annihilates every inertia element at $v \notin S$. -/
theorem toSRamifiedQuotient_eq_one_of_mem_inertia {S : Set Places} {inertia : Places → Subgroup G}
    {v : Places} (hv : v ∉ S) {γ : G} (hγ : γ ∈ inertia v) :
    toSRamifiedQuotient S inertia γ = 1 :=
  (QuotientGroup.eq_one_iff γ).mpr (inertia_le_outsideInertiaNormalClosure hv hγ)

/-- Natural surjective transition homomorphism $G_{F, S_2} \to G_{F, S_1}$ when $S_1 \subseteq S_2$.
-/
def mapSRamifiedOfSubset {S₁ S₂ : Set Places} (hS : S₁ ⊆ S₂) (inertia : Places → Subgroup G) :
    SRamifiedGaloisGroup S₂ inertia →* SRamifiedGaloisGroup S₁ inertia :=
  QuotientGroup.map (outsideInertiaNormalClosure S₂ inertia)
    (outsideInertiaNormalClosure S₁ inertia) (MonoidHom.id G)
    (Subgroup.comap_id (outsideInertiaNormalClosure S₁ inertia) ▸
      outsideInertiaNormalClosure_anti hS inertia)

/-- `mapSRamifiedOfSubset` sends `QuotientGroup.mk g` in $G_{F, S_2}$ to `QuotientGroup.mk g` in
$G_{F, S_1}$. -/
@[simp, grind =]
theorem mapSRamifiedOfSubset_mk {S₁ S₂ : Set Places} (hS : S₁ ⊆ S₂)
    (inertia : Places → Subgroup G) (g : G) :
    mapSRamifiedOfSubset hS inertia (QuotientGroup.mk g) = QuotientGroup.mk g :=
  rfl

/-- `mapSRamifiedOfSubset` sends `toSRamifiedQuotient S₂ inertia g` to
`toSRamifiedQuotient S₁ inertia g`. -/
theorem mapSRamifiedOfSubset_toSRamifiedQuotient {S₁ S₂ : Set Places} (hS : S₁ ⊆ S₂)
    (inertia : Places → Subgroup G) (g : G) :
    mapSRamifiedOfSubset hS inertia (toSRamifiedQuotient S₂ inertia g) =
      toSRamifiedQuotient S₁ inertia g :=
  rfl

/-- `mapSRamifiedOfSubset hS inertia` composed with `toSRamifiedQuotient S₂ inertia` equals
`toSRamifiedQuotient S₁ inertia`. -/
@[scoped simp]
theorem mapSRamifiedOfSubset_comp_toSRamifiedQuotient {S₁ S₂ : Set Places} (hS : S₁ ⊆ S₂)
    (inertia : Places → Subgroup G) :
    (mapSRamifiedOfSubset hS inertia).comp (toSRamifiedQuotient S₂ inertia) =
      toSRamifiedQuotient S₁ inertia := by
  ext g
  rfl

/-- `mapSRamifiedOfSubset hS inertia` is continuous. -/
@[continuity, fun_prop]
theorem continuous_mapSRamifiedOfSubset {S₁ S₂ : Set Places} (hS : S₁ ⊆ S₂)
    (inertia : Places → Subgroup G) :
    Continuous (mapSRamifiedOfSubset hS inertia) := by
  rw [← (isOpenQuotientMap_toSRamifiedQuotient S₂ inertia).continuous_comp_iff]
  exact continuous_toSRamifiedQuotient S₁ inertia

/-- A group homomorphism from a topological group `G` into a discrete group `H` is continuous if
and only if its kernel is open in `G`. -/
theorem continuous_hom_iff_isOpen_ker {H : Type*} [Group H] [TopologicalSpace H]
    [DiscreteTopology H] (ρ : G →* H) :
    Continuous ρ ↔ IsOpen (ρ.ker : Set G) := by
  refine ⟨fun hρ ↦ ?_, fun hker ↦ ?_⟩
  · exact (isOpen_discrete ({1} : Set H)).preimage hρ
  · have hdisc : DiscreteTopology (G ⧸ ρ.ker) := QuotientGroup.discreteTopology hker
    have hfac : (ρ : G → H) = (QuotientGroup.kerLift ρ) ∘ (QuotientGroup.mk : G → G ⧸ ρ.ker) := by
      funext g
      exact (QuotientGroup.kerLift_mk ρ g).symm
    rw [hfac]
    exact continuous_of_discreteTopology.comp QuotientGroup.continuous_mk

/-- **Universal $S$-unramified kernel equivalence**: for any group `H` and homomorphism
`ρ : G →* H` with open kernel `ρ.ker`, `ρ` vanishes on `inertia v` for all $v \notin S$ if and only
if the closed normal subgroup `outsideInertiaNormalClosure S inertia` lies in `ρ.ker`. -/
theorem forall_inertia_eq_one_iff_outsideInertiaNormalClosure_le_ker {H : Type*} [Group H]
    (S : Set Places) (inertia : Places → Subgroup G) {ρ : G →* H}
    (hker : IsOpen (ρ.ker : Set G)) :
    (∀ v ∉ S, ∀ γ ∈ inertia v, ρ γ = 1) ↔
      outsideInertiaNormalClosure S inertia ≤ ρ.ker := by
  refine ⟨fun hunram ↦ ?_, fun hle v hv γ hγ ↦ ?_⟩
  · have hclosed : IsClosed (ρ.ker : Set G) := (⟨ρ.ker, hker⟩ : OpenSubgroup G).isClosed
    apply Subgroup.topologicalClosure_minimal _ _ hclosed
    apply Subgroup.normalClosure_le_normal
    intro γ hγ
    rcases Set.mem_iUnion₂.mp hγ with ⟨v, hv, hγv⟩
    exact MonoidHom.mem_ker.mpr (hunram v hv γ hγv)
  · exact MonoidHom.mem_ker.mp (hle (inertia_le_outsideInertiaNormalClosure hv hγ))

/-- A homomorphism `ρbar : SRamifiedGaloisGroup S inertia →* H` has open kernel in $G_{F, S}$ if
and only if its pullback along `toSRamifiedQuotient S inertia` has open kernel in `G`. -/
theorem isOpen_ker_comp_toSRamifiedQuotient_iff {H : Type*} [Group H] (S : Set Places)
    (inertia : Places → Subgroup G) (ρbar : SRamifiedGaloisGroup S inertia →* H) :
    IsOpen ((ρbar.comp (toSRamifiedQuotient S inertia)).ker : Set G) ↔
      IsOpen (ρbar.ker : Set (SRamifiedGaloisGroup S inertia)) := by
  have hpre : ((ρbar.comp (toSRamifiedQuotient S inertia)).ker : Set G) =
      (toSRamifiedQuotient S inertia) ⁻¹' (ρbar.ker : Set (SRamifiedGaloisGroup S inertia)) :=
    rfl
  rw [hpre]
  exact (isQuotientMap_toSRamifiedQuotient S inertia).isOpen_preimage

/-- Canonical bijection between open-kernel homomorphisms `SRamifiedGaloisGroup S inertia →* H` and
$S$-unramified open-kernel homomorphisms `G →* H`. -/
def sRamifiedOpenKerHomEquiv (S : Set Places) (inertia : Places → Subgroup G)
    (H : Type*) [Group H] :
    {ρbar : SRamifiedGaloisGroup S inertia →* H //
      IsOpen (ρbar.ker : Set (SRamifiedGaloisGroup S inertia))} ≃
      {ρ : G →* H // IsOpen (ρ.ker : Set G) ∧ ∀ v ∉ S, ∀ γ ∈ inertia v, ρ γ = 1} where
  toFun ρbar :=
    ⟨ρbar.1.comp (toSRamifiedQuotient S inertia),
      (isOpen_ker_comp_toSRamifiedQuotient_iff S inertia ρbar.1).mpr ρbar.2,
      fun v hv γ hγ ↦ by
        rw [MonoidHom.comp_apply, toSRamifiedQuotient_eq_one_of_mem_inertia hv hγ, map_one]⟩
  invFun ρ :=
    let hle :=
      (forall_inertia_eq_one_iff_outsideInertiaNormalClosure_le_ker S inertia ρ.2.1).mp ρ.2.2
    ⟨QuotientGroup.lift (outsideInertiaNormalClosure S inertia) ρ.1 hle, by
      rw [← isOpen_ker_comp_toSRamifiedQuotient_iff S inertia]
      have hcomp :
          (QuotientGroup.lift (outsideInertiaNormalClosure S inertia) ρ.1 hle).comp
              (toSRamifiedQuotient S inertia) = ρ.1 :=
        MonoidHom.ext (QuotientGroup.lift_mk' (outsideInertiaNormalClosure S inertia) hle)
      rw [hcomp]
      exact ρ.2.1⟩
  left_inv ρbar := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    exact QuotientGroup.induction_on x fun _ ↦ rfl
  right_inv ρ := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro g
    exact QuotientGroup.lift_mk' (outsideInertiaNormalClosure S inertia)
      ((forall_inertia_eq_one_iff_outsideInertiaNormalClosure_le_ker S inertia ρ.2.1).mp ρ.2.2) g

/-- Forward evaluation of `sRamifiedOpenKerHomEquiv` precomposes with `toSRamifiedQuotient`. -/
@[scoped simp, grind =]
theorem sRamifiedOpenKerHomEquiv_apply_coe (S : Set Places) (inertia : Places → Subgroup G)
    {H : Type*} [Group H]
    (ρbar : {ρbar : SRamifiedGaloisGroup S inertia →* H //
      IsOpen (ρbar.ker : Set (SRamifiedGaloisGroup S inertia))}) :
    (sRamifiedOpenKerHomEquiv S inertia H ρbar).1 =
      ρbar.1.comp (toSRamifiedQuotient S inertia) :=
  rfl

/-- Inverse evaluation of `sRamifiedOpenKerHomEquiv` factors `ρ` through `toSRamifiedQuotient`. -/
@[scoped simp, grind =]
theorem sRamifiedOpenKerHomEquiv_symm_comp (S : Set Places) (inertia : Places → Subgroup G)
    {H : Type*} [Group H]
    (ρ : {ρ : G →* H // IsOpen (ρ.ker : Set G) ∧ ∀ v ∉ S, ∀ γ ∈ inertia v, ρ γ = 1}) :
    ((sRamifiedOpenKerHomEquiv S inertia H).symm ρ).1.comp (toSRamifiedQuotient S inertia) = ρ.1 :=
  congrArg Subtype.val ((sRamifiedOpenKerHomEquiv S inertia H).apply_symm_apply ρ)

/-- Canonical bijection between continuous homomorphisms `SRamifiedGaloisGroup S inertia →* H` into
a discrete group `H` and $S$-unramified continuous homomorphisms `G →* H`. -/
def sRamifiedContinuousHomEquiv (S : Set Places) (inertia : Places → Subgroup G)
    (H : Type*) [Group H] [TopologicalSpace H] [DiscreteTopology H] :
    {ρbar : SRamifiedGaloisGroup S inertia →* H // Continuous ρbar} ≃
      {ρ : G →* H // Continuous ρ ∧ ∀ v ∉ S, ∀ γ ∈ inertia v, ρ γ = 1} :=
  (Equiv.subtypeEquivRight fun ρbar ↦ continuous_hom_iff_isOpen_ker ρbar).trans <|
    (sRamifiedOpenKerHomEquiv S inertia H).trans <|
      Equiv.subtypeEquivRight fun ρ ↦
        and_congr_left' (continuous_hom_iff_isOpen_ker ρ).symm

/-- Forward evaluation of `sRamifiedContinuousHomEquiv` precomposes with `toSRamifiedQuotient`. -/
@[scoped simp, grind =]
theorem sRamifiedContinuousHomEquiv_apply_coe (S : Set Places) (inertia : Places → Subgroup G)
    {H : Type*} [Group H] [TopologicalSpace H] [DiscreteTopology H]
    (ρbar : {ρbar : SRamifiedGaloisGroup S inertia →* H // Continuous ρbar}) :
    (sRamifiedContinuousHomEquiv S inertia H ρbar).1 =
      ρbar.1.comp (toSRamifiedQuotient S inertia) :=
  rfl

/-- **Universal continuous $S$-ramified factorization**: a continuous homomorphism `ρ : G →* H`
into a discrete group `H` vanishes on `inertia v` for all $v \notin S$ if and only if `ρ` factors
uniquely through a continuous homomorphism `ρbar : SRamifiedGaloisGroup S inertia →* H`. -/
theorem existsUnique_continuous_sRamified_lift {H : Type*} [Group H] [TopologicalSpace H]
    [DiscreteTopology H] (S : Set Places) (inertia : Places → Subgroup G) {ρ : G →* H}
    (hρ : Continuous ρ) :
    (∀ v ∉ S, ∀ γ ∈ inertia v, ρ γ = 1) ↔
      ∃! ρbar : SRamifiedGaloisGroup S inertia →* H,
        Continuous ρbar ∧ ρbar.comp (toSRamifiedQuotient S inertia) = ρ := by
  refine ⟨fun hunram ↦ ?_, fun ⟨ρbar, ⟨_, hcomp⟩, _⟩ v hv γ hγ ↦ ?_⟩
  · let ρbar := (sRamifiedContinuousHomEquiv S inertia H).symm ⟨ρ, hρ, hunram⟩
    have hcomp : ρbar.1.comp (toSRamifiedQuotient S inertia) = ρ :=
      congrArg Subtype.val ((sRamifiedContinuousHomEquiv S inertia H).apply_symm_apply
        ⟨ρ, hρ, hunram⟩)
    refine ⟨ρbar.1, ⟨ρbar.2, hcomp⟩, fun ρbar' ⟨_, hcomp'⟩ ↦ ?_⟩
    apply MonoidHom.ext
    intro x
    obtain ⟨g, rfl⟩ := toSRamifiedQuotient_surjective S inertia x
    exact (DFunLike.congr_fun hcomp' g).trans (DFunLike.congr_fun hcomp g).symm
  · rw [← hcomp, MonoidHom.comp_apply, toSRamifiedQuotient_eq_one_of_mem_inertia hv hγ, map_one]

/-- Specialization of `existsUnique_continuous_sRamified_lift` to continuous matrix representations
$\rho : G \to \mathrm{GL}_n(A)$ into $\mathrm{GL}_n(A)$ over a discrete commutative ring $A$. -/
theorem existsUnique_continuous_sRamified_gl_lift {n A : Type*} [DecidableEq n] [Fintype n]
    [CommRing A] [TopologicalSpace A] [DiscreteTopology A] (S : Set Places)
    (inertia : Places → Subgroup G) {ρ : G →* GL n A} (hρ : Continuous ρ) :
    (∀ v ∉ S, ∀ γ ∈ inertia v, ρ γ = 1) ↔
      ∃! ρbar : SRamifiedGaloisGroup S inertia →* GL n A,
        Continuous ρbar ∧ ρbar.comp (toSRamifiedQuotient S inertia) = ρ :=
  existsUnique_continuous_sRamified_lift S inertia hρ

end SRamifiedQuotient

section MazurPhiPQuotient

/-- **Transfer of Mazur's $\Phi_p$ condition to normal quotients**: if a topological group `G`
satisfies `GaloisDeformation.SatisfiesMazurPhiP p G`, then every quotient topological group `G ⧸ N`
by a normal subgroup `N` also satisfies `GaloisDeformation.SatisfiesMazurPhiP p (G ⧸ N)`. -/
theorem satisfiesMazurPhiP_quotient {p : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    (hG : GaloisDeformation.SatisfiesMazurPhiP p G) (N : Subgroup G) [N.Normal] :
    GaloisDeformation.SatisfiesMazurPhiP p (G ⧸ N) := by
  rw [GaloisDeformation.satisfiesMazurPhiP_iff] at hG ⊢
  intro Ubar hUbar
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  let U : Subgroup G := Ubar.comap q
  have hU : IsOpen (U : Set G) := hUbar.preimage QuotientGroup.continuous_mk
  have hfin : Finite {f : U →* Multiplicative (ZMod p) | Continuous f} := hG U hU
  let πU : U →* Ubar :=
    { toFun := fun u ↦ ⟨q u.1, u.2⟩
      map_one' := Subtype.ext (map_one q)
      map_mul' := fun u₁ u₂ ↦ Subtype.ext (map_mul q u₁.1 u₂.1) }
  have hπU_cont : Continuous πU :=
    Continuous.subtype_mk (QuotientGroup.continuous_mk.comp continuous_subtype_val) fun u ↦ u.2
  have hinj :
      Function.Injective
        (fun f : {f : Ubar →* Multiplicative (ZMod p) | Continuous f} ↦
          (⟨f.1.comp πU, f.2.comp hπU_cont⟩ :
            {g : U →* Multiplicative (ZMod p) | Continuous g})) := by
    intro f₁ f₂ hf
    apply Subtype.ext
    apply MonoidHom.ext
    intro y
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective y.1
    have hmem : g ∈ U := by
      change q g ∈ Ubar
      rw [QuotientGroup.mk'_apply, hg]
      exact y.2
    have hπ : πU ⟨g, hmem⟩ = y := Subtype.ext hg
    have heval := DFunLike.congr_fun (congrArg Subtype.val hf) ⟨g, hmem⟩
    simpa only [MonoidHom.comp_apply, hπ] using heval
  exact Finite.of_injective _ hinj

/-- **Transfer of Mazur's $\Phi_p$ condition to $S$-ramified Galois groups**: if `G` satisfies
`GaloisDeformation.SatisfiesMazurPhiP p G`, then `SRamifiedGaloisGroup S inertia` satisfies
`GaloisDeformation.SatisfiesMazurPhiP p`. -/
theorem satisfiesMazurPhiP_sRamifiedGaloisGroup {p : ℕ} {G Places : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (hG : GaloisDeformation.SatisfiesMazurPhiP p G)
    (S : Set Places) (inertia : Places → Subgroup G) :
    GaloisDeformation.SatisfiesMazurPhiP p (SRamifiedGaloisGroup S inertia) :=
  satisfiesMazurPhiP_quotient hG (outsideInertiaNormalClosure S inertia)

end MazurPhiPQuotient

section KrullFieldGalois

/-- $S$-ramified Galois group $G_{K/F, S}$ of a field extension $K / F$, formed as the topological
quotient of $\mathrm{Gal}(K/F) = (K \simeq_F K)$ (equipped with `krullTopology F K`) by the closed
normal subgroup generated by inertia outside $S$. -/
abbrev FieldSRamifiedGaloisGroup (F K : Type*) [Field F] [Field K] [Algebra F K] {Places : Type*}
    (S : Set Places) (inertia : Places → Subgroup (K ≃ₐ[F] K)) : Type _ :=
  SRamifiedGaloisGroup S inertia

/-- Canonical Krull-continuous quotient homomorphism $\mathrm{Gal}(K/F) \to G_{K/F, S}$. -/
def toFieldSRamifiedQuotient (F K : Type*) [Field F] [Field K] [Algebra F K] {Places : Type*}
    (S : Set Places) (inertia : Places → Subgroup (K ≃ₐ[F] K)) :
    (K ≃ₐ[F] K) →* FieldSRamifiedGaloisGroup F K S inertia :=
  toSRamifiedQuotient S inertia

/-- Evaluation of `toFieldSRamifiedQuotient` agrees with `toSRamifiedQuotient`. -/
@[simp, grind =]
theorem toFieldSRamifiedQuotient_apply (F K : Type*) [Field F] [Field K] [Algebra F K]
    {Places : Type*} (S : Set Places) (inertia : Places → Subgroup (K ≃ₐ[F] K))
    (σ : K ≃ₐ[F] K) :
    toFieldSRamifiedQuotient F K S inertia σ = toSRamifiedQuotient S inertia σ :=
  rfl

/-- `toFieldSRamifiedQuotient F K S inertia` is continuous with respect to `krullTopology F K`. -/
@[continuity, fun_prop]
theorem continuous_toFieldSRamifiedQuotient (F K : Type*) [Field F] [Field K] [Algebra F K]
    {Places : Type*} (S : Set Places) (inertia : Places → Subgroup (K ≃ₐ[F] K)) :
    Continuous (toFieldSRamifiedQuotient F K S inertia) :=
  continuous_toSRamifiedQuotient S inertia

/-- `toFieldSRamifiedQuotient F K S inertia` is an open quotient map for `krullTopology F K`. -/
theorem isOpenQuotientMap_toFieldSRamifiedQuotient (F K : Type*) [Field F] [Field K] [Algebra F K]
    {Places : Type*} (S : Set Places) (inertia : Places → Subgroup (K ≃ₐ[F] K)) :
    IsOpenQuotientMap (toFieldSRamifiedQuotient F K S inertia) :=
  isOpenQuotientMap_toSRamifiedQuotient S inertia

/-- Universal continuous factorization through `FieldSRamifiedGaloisGroup F K S inertia` for Krull
continuous representations of $\mathrm{Gal}(K/F)$ into any discrete group `H`. -/
theorem existsUnique_continuous_fieldSRamified_lift (F K : Type*) [Field F] [Field K] [Algebra F K]
    {Places H : Type*} [Group H] [TopologicalSpace H] [DiscreteTopology H] (S : Set Places)
    (inertia : Places → Subgroup (K ≃ₐ[F] K)) {ρ : (K ≃ₐ[F] K) →* H} (hρ : Continuous ρ) :
    (∀ v ∉ S, ∀ γ ∈ inertia v, ρ γ = 1) ↔
      ∃! ρbar : FieldSRamifiedGaloisGroup F K S inertia →* H,
        Continuous ρbar ∧ ρbar.comp (toFieldSRamifiedQuotient F K S inertia) = ρ :=
  existsUnique_continuous_sRamified_lift S inertia hρ

/-- Transfer of Mazur's $\Phi_p$ condition from $\mathrm{Gal}(K/F)$ (equipped with the Krull
topology) to `FieldSRamifiedGaloisGroup F K S inertia`. -/
theorem satisfiesMazurPhiP_fieldSRamifiedGaloisGroup {p : ℕ} (F K : Type*) [Field F] [Field K]
    [Algebra F K] {Places : Type*} (hG : GaloisDeformation.SatisfiesMazurPhiP p (K ≃ₐ[F] K))
    (S : Set Places) (inertia : Places → Subgroup (K ≃ₐ[F] K)) :
    GaloisDeformation.SatisfiesMazurPhiP p (FieldSRamifiedGaloisGroup F K S inertia) :=
  satisfiesMazurPhiP_sRamifiedGaloisGroup hG S inertia

end KrullFieldGalois

/-! ### 2. Burnside matrix-spanning criterion and $\mathrm{GL}_2$ scalar centralizers -/

section MatrixSpanningAndCentralizer

/-- Every matrix `X : Matrix n n R` commuting with all elementary basis matrices
`Matrix.single i j 1` is scalar. -/
theorem exists_eq_scalar_of_commute_single {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {X : Matrix n n R}
    (hcomm : ∀ i j : n, Matrix.single i j (1 : R) * X = X * Matrix.single i j (1 : R)) :
    ∃ c : R, X = Matrix.scalar n c := by
  by_cases hn : Nonempty n
  · obtain ⟨i₀⟩ := hn
    have hoff : ∀ i j : n, i ≠ j → X i j = 0 := by
      intro i j hij
      have hjj := congrFun (congrFun (hcomm j j) i) j
      rw [Matrix.single_mul_apply_of_ne (1 : R) j j i j hij,
        Matrix.mul_single_apply_same (1 : R) j j i X, mul_one] at hjj
      exact hjj.symm
    have hdiag : ∀ i : n, X i i = X i₀ i₀ := by
      intro i
      have hii₀ := congrFun (congrFun (hcomm i i₀) i) i₀
      rw [Matrix.single_mul_apply_same (1 : R) i i₀ i₀ X, one_mul,
        Matrix.mul_single_apply_same (1 : R) i i₀ i X, mul_one] at hii₀
      exact hii₀.symm
    refine ⟨X i₀ i₀, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [hdiag i, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    · rw [hoff i j hij, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij]
  · have hemp : IsEmpty n := not_nonempty_iff.mp hn
    exact ⟨0, Matrix.ext fun i _ ↦ hemp.elim i⟩

/-- **Burnside Matrix-Spanning Criterion**: over any commutative ring `R`, if the $R$-linear span
of the matrix image of `ρ₀ : G →* GL n R` is all of `Matrix n n R`, then `ρ₀` has scalar
centralizer (`GaloisDeformation.HasScalarCentralizer ρ₀`). -/
theorem hasScalarCentralizer_of_span_eq_top {G R n : Type*} [Monoid G] [CommRing R] [Fintype n]
    [DecidableEq n] {ρ₀ : G →* GL n R}
    (hspan : Submodule.span R (Set.range fun g : G ↦ (ρ₀ g : Matrix n n R)) = ⊤) :
    GaloisDeformation.HasScalarCentralizer ρ₀ := by
  rw [GaloisDeformation.hasScalarCentralizer_iff]
  intro X hX
  apply exists_eq_scalar_of_commute_single
  intro i j
  have hmem : Matrix.single i j (1 : R) ∈
      Submodule.span R (Set.range fun g : G ↦ (ρ₀ g : Matrix n n R)) := by
    rw [hspan]
    exact Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro M ⟨g, rfl⟩
    exact hX g
  · rw [Matrix.zero_mul, Matrix.mul_zero]
  · intro A B _ _ hA hB
    rw [Matrix.add_mul, hA, hB, Matrix.mul_add]
  · intro c A _ hA
    rw [Matrix.smul_mul, hA, Matrix.mul_smul]

/-- **Characteristic-free $\mathrm{GL}_2(R)$ matrix spanning**: over every commutative ring `R`
(including fields and rings of characteristic $2$), the $R$-linear span of $\mathrm{GL}_2(R)$ inside
$M_2(R)$ equals $\top = M_2(R)$. -/
theorem span_range_gl2_eq_top (R : Type*) [CommRing R] :
    Submodule.span R (Set.range fun g : GL (Fin 2) R ↦ (g : Matrix (Fin 2) (Fin 2) R)) = ⊤ := by
  let S : Submodule R (Matrix (Fin 2) (Fin 2) R) :=
    Submodule.span R (Set.range fun g : GL (Fin 2) R ↦ (g : Matrix (Fin 2) (Fin 2) R))
  change S = ⊤
  let T₀₁ : GL (Fin 2) R := Matrix.GeneralLinearGroup.transvection 0 1 (by decide) (1 : R)
  let T₁₀ : GL (Fin 2) R := Matrix.GeneralLinearGroup.transvection 1 0 (by decide) (1 : R)
  let W : GL (Fin 2) R := Matrix.GeneralLinearGroup.swap R 0 1
  have hI : (1 : Matrix (Fin 2) (Fin 2) R) ∈ S :=
    Submodule.subset_span ⟨1, rfl⟩
  have hT₀₁ : (T₀₁ : Matrix (Fin 2) (Fin 2) R) ∈ S :=
    Submodule.subset_span ⟨T₀₁, rfl⟩
  have hT₁₀ : (T₁₀ : Matrix (Fin 2) (Fin 2) R) ∈ S :=
    Submodule.subset_span ⟨T₁₀, rfl⟩
  have hW : (W : Matrix (Fin 2) (Fin 2) R) ∈ S :=
    Submodule.subset_span ⟨W, rfl⟩
  have hTW : ((T₀₁ * W : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) ∈ S :=
    Submodule.subset_span ⟨T₀₁ * W, rfl⟩
  have hE₀₁_eq :
      (T₀₁ : Matrix (Fin 2) (Fin 2) R) - 1 = Matrix.single 0 1 (1 : R) :=
    add_sub_cancel_left (1 : Matrix (Fin 2) (Fin 2) R) (Matrix.single 0 1 (1 : R))
  have hE₀₁ : Matrix.single (0 : Fin 2) 1 (1 : R) ∈ S := by
    rw [← hE₀₁_eq]
    exact S.sub_mem hT₀₁ hI
  have hE₁₀_eq :
      (T₁₀ : Matrix (Fin 2) (Fin 2) R) - 1 = Matrix.single 1 0 (1 : R) :=
    add_sub_cancel_left (1 : Matrix (Fin 2) (Fin 2) R) (Matrix.single 1 0 (1 : R))
  have hE₁₀ : Matrix.single (1 : Fin 2) 0 (1 : R) ∈ S := by
    rw [← hE₁₀_eq]
    exact S.sub_mem hT₁₀ hI
  have hE₀₀_eq :
      ((T₀₁ * W : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) - (W : Matrix (Fin 2) (Fin 2) R) =
        Matrix.single 0 0 (1 : R) := by
    have hmul :
        ((T₀₁ * W : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) - (W : Matrix (Fin 2) (Fin 2) R) =
          Matrix.single (0 : Fin 2) 1 (1 : R) * Matrix.swap R 0 1 := by
      change (1 + Matrix.single (0 : Fin 2) 1 (1 : R)) * Matrix.swap R 0 1 -
          Matrix.swap R 0 1 = Matrix.single 0 1 (1 : R) * Matrix.swap R 0 1
      rw [Matrix.add_mul, Matrix.one_mul, add_sub_cancel_left]
    rw [hmul]
    ext a b
    fin_cases b
    · rw [Fin.zero_eta, Matrix.mul_swap_apply_left 0 1 a (Matrix.single 0 1 (1 : R))]
      fin_cases a
      · simp
      · simp
    · rw [Fin.mk_one, Matrix.mul_swap_apply_right 0 1 a (Matrix.single 0 1 (1 : R))]
      fin_cases a
      · simp
      · simp
  have hE₀₀ : Matrix.single (0 : Fin 2) 0 (1 : R) ∈ S := by
    rw [← hE₀₀_eq]
    exact S.sub_mem hTW hW
  have hE₁₁_eq :
      (1 : Matrix (Fin 2) (Fin 2) R) - Matrix.single 0 0 (1 : R) = Matrix.single 1 1 (1 : R) := by
    have hsum :
        Matrix.single (0 : Fin 2) 0 (1 : R) + Matrix.single 1 1 (1 : R) =
          (1 : Matrix (Fin 2) (Fin 2) R) := by
      rw [← Fin.sum_univ_two fun i : Fin 2 ↦ Matrix.single i i (1 : R)]
      exact Matrix.sum_single_one
    exact sub_eq_of_eq_add' hsum.symm
  have hE₁₁ : Matrix.single (1 : Fin 2) 1 (1 : R) ∈ S := by
    rw [← hE₁₁_eq]
    exact S.sub_mem hI hE₀₀
  have hbasis : ∀ i j : Fin 2, Matrix.single i j (1 : R) ∈ S := by
    intro i j
    fin_cases i
    · fin_cases j
      · exact hE₀₀
      · exact hE₀₁
    · fin_cases j
      · exact hE₁₀
      · exact hE₁₁
  rw [Submodule.eq_top_iff']
  intro M
  rw [Matrix.matrix_eq_sum_single M]
  refine S.sum_mem fun i _ ↦ S.sum_mem fun j _ ↦ ?_
  have hsmul : M i j • Matrix.single i j (1 : R) = Matrix.single i j (M i j) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [← hsmul]
  exact S.smul_mem (M i j) (hbasis i j)

/-- **Characteristic-free $\mathrm{GL}_2(R)$ scalar centralizer**: over every commutative ring `R`,
the tautological representation $\mathrm{id} : \mathrm{GL}_2(R) \to \mathrm{GL}_2(R)$ satisfies
`GaloisDeformation.HasScalarCentralizer`. -/
theorem hasScalarCentralizer_id_gl2 (R : Type*) [CommRing R] :
    GaloisDeformation.HasScalarCentralizer (MonoidHom.id (GL (Fin 2) R)) :=
  hasScalarCentralizer_of_span_eq_top (span_range_gl2_eq_top R)

/-- Every surjective monoid homomorphism $\rho_0 : G \to \mathrm{GL}_2(R)$ over any commutative ring
`R` satisfies `GaloisDeformation.HasScalarCentralizer`. -/
theorem hasScalarCentralizer_of_surjective_gl2 {G R : Type*} [Monoid G] [CommRing R]
    {ρ₀ : G →* GL (Fin 2) R} (hsurj : Function.Surjective ρ₀) :
    GaloisDeformation.HasScalarCentralizer ρ₀ :=
  (hasScalarCentralizer_id_gl2 R).of_surjective hsurj

/-- Every one-dimensional representation $\rho_0 : G \to \mathrm{GL}_1(R)$ over any commutative ring
`R` unconditionally satisfies `GaloisDeformation.HasScalarCentralizer`, since every $1 \times 1$
matrix is scalar. -/
theorem hasScalarCentralizer_fin_one {G R : Type*} [Monoid G] [CommRing R]
    (ρ₀ : G →* GL (Fin 1) R) :
    GaloisDeformation.HasScalarCentralizer ρ₀ := by
  rw [GaloisDeformation.hasScalarCentralizer_iff]
  intro X _
  refine ⟨X 0 0, ?_⟩
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.scalar_apply, Matrix.diagonal_apply_eq]

/-- Over every commutative ring `R`, the tautological representation
$\mathrm{id} : \mathrm{GL}_1(R) \to \mathrm{GL}_1(R)$ satisfies
`GaloisDeformation.HasScalarCentralizer`. -/
theorem hasScalarCentralizer_id_gl1 (R : Type*) [CommRing R] :
    GaloisDeformation.HasScalarCentralizer (MonoidHom.id (GL (Fin 1) R)) :=
  hasScalarCentralizer_fin_one (MonoidHom.id (GL (Fin 1) R))

end MatrixSpanningAndCentralizer

/-! ### 3. $\mathbb{Z}_p$ DVR residue ring, $\mathrm{GL}_2(\mathbb{F}_p)$, and inertia sharpness -/

section PadicAndFiniteGL2Witnesses

/-- The canonical reduction homomorphism `PadicInt.toZMod : ℤ_[p] →+* ZMod p` is surjective for
every prime $p$. -/
theorem padicInt_toZMod_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (PadicInt.toZMod : ℤ_[p] →+* ZMod p) :=
  ZMod.ringHom_surjective PadicInt.toZMod

/-- **$p$-adic DVR coefficient ring witness**: for every prime $p$, the ring of $p$-adic integers
$\mathbb{Z}_p$ (`PadicInt p`) is a Noetherian local discrete valuation ring that is adically
complete for its maximal ideal, with surjective residue map `PadicInt.toZMod : ℤ_[p] →+* ZMod p`
whose kernel equals `IsLocalRing.maximalIdeal ℤ_[p]`. -/
theorem padicInt_dvr_residue_witness (p : ℕ) [Fact p.Prime] :
    IsNoetherianRing ℤ_[p] ∧
      IsLocalRing ℤ_[p] ∧
      IsDiscreteValuationRing ℤ_[p] ∧
      IsAdicComplete (IsLocalRing.maximalIdeal ℤ_[p]) ℤ_[p] ∧
      Function.Surjective (PadicInt.toZMod : ℤ_[p] →+* ZMod p) ∧
      RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) = IsLocalRing.maximalIdeal ℤ_[p] :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    padicInt_toZMod_surjective p, PadicInt.ker_toZMod⟩

/-- Every $S$-ramified topological quotient of the additive profinite group $\mathbb{Z}_p$
(`Multiplicative ℤ_[p]`) satisfies Mazur's $\Phi_p$ condition at $p$. -/
theorem satisfiesMazurPhiP_sRamified_padicInt (p : ℕ) [Fact p.Prime] {Places : Type*}
    (S : Set Places) (inertia : Places → Subgroup (Multiplicative ℤ_[p])) :
    GaloisDeformation.SatisfiesMazurPhiP p (SRamifiedGaloisGroup S inertia) :=
  satisfiesMazurPhiP_sRamifiedGaloisGroup (GaloisDeformation.satisfiesMazurPhiP_padicInt p)
    S inertia

/-- For every prime $p$, the finite linear group $\mathrm{GL}_2(\mathbb{F}_p)$ satisfies Mazur's
$\Phi_p$ finiteness condition at $p$. -/
theorem satisfiesMazurPhiP_gl2_zmod (p : ℕ) [Fact p.Prime] :
    GaloisDeformation.SatisfiesMazurPhiP p (GL (Fin 2) (ZMod p)) :=
  GaloisDeformation.satisfiesMazurPhiP_of_finite p (GL (Fin 2) (ZMod p))

/-- **Joint $\Phi_p$ and scalar-centralizer witness for $\mathrm{GL}_2(\mathbb{F}_p)$**: for every
prime $p$, $\mathrm{GL}_2(\mathbb{F}_p)$ satisfies `GaloisDeformation.SatisfiesMazurPhiP p` and its
tautological representation satisfies `GaloisDeformation.HasScalarCentralizer`. -/
theorem gl2_zmod_mazur_witness (p : ℕ) [Fact p.Prime] :
    GaloisDeformation.SatisfiesMazurPhiP p (GL (Fin 2) (ZMod p)) ∧
      GaloisDeformation.HasScalarCentralizer (MonoidHom.id (GL (Fin 2) (ZMod p))) :=
  ⟨satisfiesMazurPhiP_gl2_zmod p, hasScalarCentralizer_id_gl2 (ZMod p)⟩

end PadicAndFiniteGL2Witnesses

section InertiaSharpness

/-- **Ramification-set sharpness ($S_1 \subseteq S_2$)**: if an open-kernel homomorphism
`ρ : G →* H` is unramified outside $S_2$ (`S₁ ⊆ S₂`) yet nontrivial on `inertia v₀` at some place
$v_0 \in S_2 \setminus S_1$, then `ρ` factors through $G_{F, S_2}$ with open kernel while neither
descending along `mapSRamifiedOfSubset hS inertia` nor factoring through $G_{F, S_1}$. -/
theorem sRamified_subset_sharpness {G Places H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] {S₁ S₂ : Set Places} (hS : S₁ ⊆ S₂)
    (inertia : Places → Subgroup G) {ρ : G →* H} (hopen : IsOpen (ρ.ker : Set G))
    (hunram₂ : ∀ v ∉ S₂, ∀ γ ∈ inertia v, ρ γ = 1)
    {v₀ : Places} (hv₀ : v₀ ∈ S₂ \ S₁) {γ₀ : G} (hγ₀ : γ₀ ∈ inertia v₀) (hne : ρ γ₀ ≠ 1) :
    (∃ ρbar₂ : SRamifiedGaloisGroup S₂ inertia →* H,
        IsOpen (ρbar₂.ker : Set (SRamifiedGaloisGroup S₂ inertia)) ∧
          ρbar₂.comp (toSRamifiedQuotient S₂ inertia) = ρ ∧
          ¬ ∃ ρbar₁ : SRamifiedGaloisGroup S₁ inertia →* H,
              ρbar₁.comp (mapSRamifiedOfSubset hS inertia) = ρbar₂) ∧
      ¬ ∃ ρbar₁ : SRamifiedGaloisGroup S₁ inertia →* H,
          ρbar₁.comp (toSRamifiedQuotient S₁ inertia) = ρ := by
  have hnot₁ :
      ¬ ∃ ρbar₁ : SRamifiedGaloisGroup S₁ inertia →* H,
          ρbar₁.comp (toSRamifiedQuotient S₁ inertia) = ρ := by
    rintro ⟨ρbar₁, hcomp₁⟩
    have htriv : toSRamifiedQuotient S₁ inertia γ₀ = 1 :=
      toSRamifiedQuotient_eq_one_of_mem_inertia hv₀.2 hγ₀
    apply hne
    rw [← hcomp₁, MonoidHom.comp_apply, htriv, map_one]
  let ρbar₂ := (sRamifiedOpenKerHomEquiv S₂ inertia H).symm ⟨ρ, hopen, hunram₂⟩
  have hcomp₂ : ρbar₂.1.comp (toSRamifiedQuotient S₂ inertia) = ρ :=
    sRamifiedOpenKerHomEquiv_symm_comp S₂ inertia ⟨ρ, hopen, hunram₂⟩
  refine ⟨⟨ρbar₂.1, ρbar₂.2, hcomp₂, fun ⟨ρbar₁, hdesc⟩ ↦ hnot₁ ⟨ρbar₁, ?_⟩⟩, hnot₁⟩
  rw [← mapSRamifiedOfSubset_comp_toSRamifiedQuotient hS inertia, ← MonoidHom.comp_assoc, hdesc,
    hcomp₂]

/-- **Concrete Klein four-group sharpness witness**: on
`Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`, there exist inertia subgroups indexed by
`Bool`, ramification sets `S₁ = ∅ ⊆ S₂ = {true}`, and a continuous representation `ρ` that factors
continuously through `SRamifiedGaloisGroup S₂ inertia` while failing to factor through
`SRamifiedGaloisGroup S₁ inertia`. -/
theorem exists_kleinFour_sRamified_sharpness :
    ∃ (S₁ S₂ : Set Bool)
      (inertia : Bool → Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))
      (ρ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* Multiplicative (ZMod 2)),
      S₁ ⊆ S₂ ∧
      Continuous ρ ∧
      (∃ ρbar₂ : SRamifiedGaloisGroup S₂ inertia →* Multiplicative (ZMod 2),
        Continuous ρbar₂ ∧ ρbar₂.comp (toSRamifiedQuotient S₂ inertia) = ρ) ∧
      ¬ ∃ ρbar₁ : SRamifiedGaloisGroup S₁ inertia →* Multiplicative (ZMod 2),
        ρbar₁.comp (toSRamifiedQuotient S₁ inertia) = ρ := by
  let inertia : Bool → Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
    fun b ↦ if b then (⊤ : Subgroup (Multiplicative (ZMod 2))).prod ⊥
      else (⊥ : Subgroup (Multiplicative (ZMod 2))).prod ⊤
  let ρ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* Multiplicative (ZMod 2) :=
    MonoidHom.fst (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
  have hopen : IsOpen (ρ.ker : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) :=
    isOpen_discrete _
  have hunram₂ : ∀ v ∉ ({true} : Set Bool), ∀ γ ∈ inertia v, ρ γ = 1 := by
    intro v hv γ hγ
    cases v
    · exact hγ.1
    · exact False.elim (hv (Set.mem_singleton true))
  have hγ₀ : (Multiplicative.ofAdd (1 : ZMod 2), (1 : Multiplicative (ZMod 2))) ∈ inertia true :=
    ⟨Subgroup.mem_top _, Subgroup.mem_bot.mpr rfl⟩
  have hne : ρ (Multiplicative.ofAdd (1 : ZMod 2), (1 : Multiplicative (ZMod 2))) ≠ 1 := by
    intro h
    have hadd := congrArg Multiplicative.toAdd h
    exact one_ne_zero hadd
  have hsharp := sRamified_subset_sharpness (S₁ := (∅ : Set Bool)) (S₂ := ({true} : Set Bool))
    (Set.empty_subset _) inertia hopen hunram₂ ⟨Set.mem_singleton true, Set.notMem_empty true⟩
    hγ₀ hne
  rcases hsharp with ⟨⟨ρbar₂, hopen₂, hcomp₂, _⟩, hnot₁⟩
  refine ⟨∅, {true}, inertia, ρ, Set.empty_subset _, continuous_fst,
    ⟨ρbar₂, (continuous_hom_iff_isOpen_ker ρbar₂).mpr hopen₂, hcomp₂⟩, hnot₁⟩

end InertiaSharpness

end MazurDeformation
