module

public import PaperLib.LowDimTopology.Heegaard.ConnectedSum.Basic
public import TauCeti.LowDimTopology.Heegaard.CurveHomology
public import TauCeti.LowDimTopology.Heegaard.Nice

/-!
# Structural Decompositions for Disjoint Sums of Heegaard Region Systems

This module establishes componentwise decompositions of connecting domains, periodic domains,
weak admissibility, curve homology (`curveHomologyDisjointSumEquiv`), Ozsváth–Szabó `epsilon`
classes, corner counts, niceness, Euler measures, and combinatorial Maslov indices on disjoint sums
`H₁.disjointSum H₂` of finite pointed Heegaard region incidence systems.

## Main declarations

- `TauCeti.HeegaardRegionSystem.isDomainBetween_disjointSum_iff`,
  `TauCeti.HeegaardRegionSystem.mem_periodicDomains_disjointSum_iff`,
  `TauCeti.HeegaardRegionSystem.periodicDomainsDisjointSumEquiv`,
  `TauCeti.HeegaardRegionSystem.weaklyAdmissible_disjointSum_iff`: componentwise splitting of
  connecting domains, periodic domains, and weak admissibility on `H₁.disjointSum H₂`.
- `TauCeti.HeegaardRegionSystem.splitArcChain`, `TauCeti.HeegaardRegionSystem.joinArcChain`,
  `TauCeti.HeegaardRegionSystem.splitArcCyclesHom`,
  `TauCeti.HeegaardRegionSystem.joinArcCyclesHom`,
  `TauCeti.HeegaardRegionSystem.curveHomologyDisjointSumEquiv`,
  `TauCeti.HeegaardRegionSystem.curveHomologyDisjointSumEquiv_epsilon_symm`: additive isomorphism
  decomposing `CurveHomology` and intertwining `epsilon` on disjoint sums.
- `TauCeti.HeegaardRegionSystem.pointMeasure_disjointSum_inl`,
  `TauCeti.HeegaardRegionSystem.pointMeasure_disjointSum_inr`,
  `TauCeti.HeegaardRegionSystem.generatorPointMeasure_disjointSum`,
  `TauCeti.HeegaardRegionSystem.cornerCount_disjointSum_inl`,
  `TauCeti.HeegaardRegionSystem.cornerCount_disjointSum_inr`,
  `TauCeti.HeegaardRegionSystem.isNice_disjointSum_iff`,
  `TauCeti.HeegaardRegionSystem.eulerMeasure_disjointSum`,
  `TauCeti.HeegaardRegionSystem.maslovIndex_disjointSum`: componentwise niceness and additivity of
  point measure, Euler measure, and combinatorial Maslov index on `H₁.disjointSum H₂`.
-/

@[expose] public section

namespace TauCeti.HeegaardRegionSystem

/-! ### Structural decompositions of domains, curve homology, Maslov index, and niceness -/

section DisjointSumStructure

variable {n₁ n₂ : ℕ} {Point₁ Point₂ Region₁ Region₂ Basepoint₁ Basepoint₂ : Type*}
  (H₁ : HeegaardRegionSystem n₁ Point₁ Region₁ Basepoint₁)
  (H₂ : HeegaardRegionSystem n₂ Point₂ Region₂ Basepoint₂)
  [Nonempty Point₁] [Nonempty Point₂]

/-- On left points, `alphaBoundary` of `H₁.disjointSum H₂` restricts to `H₁.alphaBoundary`. -/
@[grind =] theorem alphaBoundary_disjointSum_inl (D : Region₁ ⊕ Region₂ → ℤ)
    (p₁ : Point₁) :
    (H₁.disjointSum H₂).alphaBoundary D (Sum.inl p₁) = H₁.alphaBoundary (D ∘ Sum.inl) p₁ := by simp

/-- On right points, `alphaBoundary` of `H₁.disjointSum H₂` restricts to `H₂.alphaBoundary`. -/
@[grind =] theorem alphaBoundary_disjointSum_inr (D : Region₁ ⊕ Region₂ → ℤ)
    (p₂ : Point₂) :
    (H₁.disjointSum H₂).alphaBoundary D (Sum.inr p₂) = H₂.alphaBoundary (D ∘ Sum.inr) p₂ := by simp

/-- On left points, `betaBoundary` of `H₁.disjointSum H₂` restricts to `H₁.betaBoundary`. -/
@[grind =] theorem betaBoundary_disjointSum_inl (D : Region₁ ⊕ Region₂ → ℤ)
    (p₁ : Point₁) :
    (H₁.disjointSum H₂).betaBoundary D (Sum.inl p₁) = H₁.betaBoundary (D ∘ Sum.inl) p₁ := by simp

/-- On right points, `betaBoundary` of `H₁.disjointSum H₂` restricts to `H₂.betaBoundary`. -/
@[grind =] theorem betaBoundary_disjointSum_inr (D : Region₁ ⊕ Region₂ → ℤ)
    (p₂ : Point₂) :
    (H₁.disjointSum H₂).betaBoundary D (Sum.inr p₂) = H₂.betaBoundary (D ∘ Sum.inr) p₂ := by simp

/-- On left points, `alphaArcBoundary` of `H₁.disjointSum H₂` restricts to
`H₁.alphaArcBoundary`. -/
@[grind =] theorem alphaArcBoundary_disjointSum_inl (c : Point₁ ⊕ Point₂ → ℤ)
    (p₁ : Point₁) :
    (H₁.disjointSum H₂).alphaArcBoundary c (Sum.inl p₁) =
      H₁.alphaArcBoundary (c ∘ Sum.inl) p₁ := by simp

/-- On right points, `alphaArcBoundary` of `H₁.disjointSum H₂` restricts to
`H₂.alphaArcBoundary`. -/
@[grind =] theorem alphaArcBoundary_disjointSum_inr (c : Point₁ ⊕ Point₂ → ℤ)
    (p₂ : Point₂) :
    (H₁.disjointSum H₂).alphaArcBoundary c (Sum.inr p₂) =
      H₂.alphaArcBoundary (c ∘ Sum.inr) p₂ := by simp

/-- On left points, `betaArcBoundary` of `H₁.disjointSum H₂` restricts to
`H₁.betaArcBoundary`. -/
@[grind =] theorem betaArcBoundary_disjointSum_inl (c : Point₁ ⊕ Point₂ → ℤ)
    (p₁ : Point₁) :
    (H₁.disjointSum H₂).betaArcBoundary c (Sum.inl p₁) =
      H₁.betaArcBoundary (c ∘ Sum.inl) p₁ := by simp

/-- On right points, `betaArcBoundary` of `H₁.disjointSum H₂` restricts to
`H₂.betaArcBoundary`. -/
@[grind =] theorem betaArcBoundary_disjointSum_inr (c : Point₁ ⊕ Point₂ → ℤ)
    (p₂ : Point₂) :
    (H₁.disjointSum H₂).betaArcBoundary c (Sum.inr p₂) =
      H₂.betaArcBoundary (c ∘ Sum.inr) p₂ := by simp

/-- Generator `0`-chain formula on `H₁.disjointSum H₂`. -/
theorem generatorChain_disjointSum_symm (x₁ : H₁.Generator) (x₂ : H₂.Generator) :
    (H₁.disjointSum H₂).generatorChain ((H₁.disjointSumGeneratorEquiv H₂).symm (x₁, x₂)) =
      Sum.elim (H₁.generatorChain x₁) (H₂.generatorChain x₂) :=
  H₁.toHeegaardIntersectionSystem.generatorChain_disjointSumGeneratorEquiv_symm
    H₂.toHeegaardIntersectionSystem x₁ x₂

/-- Domain-connectivity splitting on `H₁.disjointSum H₂`. -/
@[grind =]
theorem isDomainBetween_disjointSum_iff (x₁ y₁ : H₁.Generator) (x₂ y₂ : H₂.Generator)
    (D : Region₁ ⊕ Region₂ → ℤ) :
    (H₁.disjointSum H₂).IsDomainBetween
      ((H₁.disjointSumGeneratorEquiv H₂).symm (x₁, x₂))
      ((H₁.disjointSumGeneratorEquiv H₂).symm (y₁, y₂)) D ↔
      H₁.IsDomainBetween x₁ y₁ (D ∘ Sum.inl) ∧ H₂.IsDomainBetween x₂ y₂ (D ∘ Sum.inr) := by
  rw [isDomainBetween_iff, isDomainBetween_iff, isDomainBetween_iff,
    generatorChain_disjointSum_symm, generatorChain_disjointSum_symm]
  simp only [funext_iff, Sum.forall, Pi.sub_apply, Sum.elim_inl, Sum.elim_inr,
    alphaArcBoundary_disjointSum_inl, alphaArcBoundary_disjointSum_inr,
    betaArcBoundary_disjointSum_inl, betaArcBoundary_disjointSum_inr]
  have hα₁ : (H₁.disjointSum H₂).alphaBoundary D ∘ Sum.inl = H₁.alphaBoundary (D ∘ Sum.inl) :=
    funext (H₁.alphaBoundary_disjointSum_inl H₂ D)
  have hα₂ : (H₁.disjointSum H₂).alphaBoundary D ∘ Sum.inr = H₂.alphaBoundary (D ∘ Sum.inr) :=
    funext (H₁.alphaBoundary_disjointSum_inr H₂ D)
  have hβ₁ : (H₁.disjointSum H₂).betaBoundary D ∘ Sum.inl = H₁.betaBoundary (D ∘ Sum.inl) :=
    funext (H₁.betaBoundary_disjointSum_inl H₂ D)
  have hβ₂ : (H₁.disjointSum H₂).betaBoundary D ∘ Sum.inr = H₂.betaBoundary (D ∘ Sum.inr) :=
    funext (H₁.betaBoundary_disjointSum_inr H₂ D)
  rw [hα₁, hα₂, hβ₁, hβ₂]; tauto

/-- Membership characterization of `periodicDomains` on `H₁.disjointSum H₂`. -/
@[grind =] theorem mem_periodicDomains_disjointSum_iff (P : Region₁ ⊕ Region₂ → ℤ) :
    P ∈ (H₁.disjointSum H₂).periodicDomains ↔
      P ∘ Sum.inl ∈ H₁.periodicDomains ∧ P ∘ Sum.inr ∈ H₂.periodicDomains := by
  rw [mem_periodicDomains_iff, mem_periodicDomains_iff, mem_periodicDomains_iff]
  simp only [funext_iff, Sum.forall, Pi.zero_apply, disjointSum_basepoint_inl,
    disjointSum_basepoint_inr, alphaArcBoundary_disjointSum_inl, alphaArcBoundary_disjointSum_inr,
    betaArcBoundary_disjointSum_inl, betaArcBoundary_disjointSum_inr]
  have hα₁ : (H₁.disjointSum H₂).alphaBoundary P ∘ Sum.inl = H₁.alphaBoundary (P ∘ Sum.inl) :=
    funext (H₁.alphaBoundary_disjointSum_inl H₂ P)
  have hα₂ : (H₁.disjointSum H₂).alphaBoundary P ∘ Sum.inr = H₂.alphaBoundary (P ∘ Sum.inr) :=
    funext (H₁.alphaBoundary_disjointSum_inr H₂ P)
  have hβ₁ : (H₁.disjointSum H₂).betaBoundary P ∘ Sum.inl = H₁.betaBoundary (P ∘ Sum.inl) :=
    funext (H₁.betaBoundary_disjointSum_inl H₂ P)
  have hβ₂ : (H₁.disjointSum H₂).betaBoundary P ∘ Sum.inr = H₂.betaBoundary (P ∘ Sum.inr) :=
    funext (H₁.betaBoundary_disjointSum_inr H₂ P)
  rw [hα₁, hα₂, hβ₁, hβ₂]; simp only [Function.comp_apply]; tauto

/-- Additive isomorphism decomposing periodic domains of `H₁.disjointSum H₂` as
`H₁.periodicDomains × H₂.periodicDomains`. -/
def periodicDomainsDisjointSumEquiv :
    (H₁.disjointSum H₂).periodicDomains ≃+ H₁.periodicDomains × H₂.periodicDomains where
  toFun P := (⟨P.1 ∘ Sum.inl, ((H₁.mem_periodicDomains_disjointSum_iff H₂ P.1).mp P.2).1⟩,
    ⟨P.1 ∘ Sum.inr, ((H₁.mem_periodicDomains_disjointSum_iff H₂ P.1).mp P.2).2⟩)
  map_add' _ _ := rfl
  invFun Q := ⟨Sum.elim Q.1.1 Q.2.1,
    (H₁.mem_periodicDomains_disjointSum_iff H₂ _).mpr ⟨Q.1.2, Q.2.2⟩⟩
  left_inv P := Subtype.ext (by ext (_ | _) <;> rfl)
  right_inv _ := rfl

/-- `H₁.disjointSum H₂` is weakly admissible if and only if both `H₁` and `H₂` are weakly
admissible. -/
@[simp, grind =] theorem weaklyAdmissible_disjointSum_iff :
    (H₁.disjointSum H₂).WeaklyAdmissible ↔ H₁.WeaklyAdmissible ∧ H₂.WeaklyAdmissible := by
  rw [weaklyAdmissible_iff, weaklyAdmissible_iff, weaklyAdmissible_iff]
  refine ⟨fun h ↦ ⟨fun P₁ hP₁ h0 ↦ funext fun r₁ ↦ congrFun
      (h (Sum.elim P₁ 0) ((H₁.mem_periodicDomains_disjointSum_iff H₂ _).mpr ⟨hP₁, zero_mem _⟩)
        (Sum.forall.mpr ⟨h0, fun _ ↦ le_rfl⟩)) (Sum.inl r₁),
    fun P₂ hP₂ h0 ↦ funext fun r₂ ↦ congrFun
      (h (Sum.elim 0 P₂) ((H₁.mem_periodicDomains_disjointSum_iff H₂ _).mpr ⟨zero_mem _, hP₂⟩)
        (Sum.forall.mpr ⟨fun _ ↦ le_rfl, h0⟩)) (Sum.inr r₂)⟩,
    fun ⟨h₁, h₂⟩ P hP h0 ↦ ?_⟩
  obtain ⟨hP₁, hP₂⟩ := (H₁.mem_periodicDomains_disjointSum_iff H₂ P).mp hP
  ext (r₁ | r₂)
  · exact congrFun (h₁ _ hP₁ fun r₁ ↦ h0 (Sum.inl r₁)) r₁
  · exact congrFun (h₂ _ hP₂ fun r₂ ↦ h0 (Sum.inr r₂)) r₂

/-- Split a `1`-chain on `H₁.disjointSum H₂` into `1`-chains on `H₁` and `H₂`. -/
def splitArcChain :
    ((Point₁ ⊕ Point₂ → ℤ) × (Point₁ ⊕ Point₂ → ℤ)) →+
      ((Point₁ → ℤ) × (Point₁ → ℤ)) × ((Point₂ → ℤ) × (Point₂ → ℤ)) where
  toFun c := ((c.1 ∘ Sum.inl, c.2 ∘ Sum.inl), (c.1 ∘ Sum.inr, c.2 ∘ Sum.inr))
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Combine `1`-chains on `H₁` and `H₂` into a `1`-chain on `H₁.disjointSum H₂`. -/
def joinArcChain :
    (((Point₁ → ℤ) × (Point₁ → ℤ)) × ((Point₂ → ℤ) × (Point₂ → ℤ))) →+
      (Point₁ ⊕ Point₂ → ℤ) × (Point₁ ⊕ Point₂ → ℤ) where
  toFun d := (Sum.elim d.1.1 d.2.1, Sum.elim d.1.2 d.2.2)
  map_zero' := by ext (_ | _) <;> rfl
  map_add' _ _ := by ext (_ | _) <;> simp

/-- A `1`-chain on `H₁.disjointSum H₂` is an arc cycle iff both of its factor restrictions are arc
cycles. -/
theorem mem_arcCycles_disjointSum_iff {c : (Point₁ ⊕ Point₂ → ℤ) × (Point₁ ⊕ Point₂ → ℤ)} :
    c ∈ (H₁.disjointSum H₂).arcCycles ↔
      (splitArcChain c).1 ∈ H₁.arcCycles ∧ (splitArcChain c).2 ∈ H₂.arcCycles := by
  simp only [mem_arcCycles_iff, funext_iff, Sum.forall, Pi.add_apply, Pi.zero_apply,
    alphaArcBoundary_disjointSum_inl, alphaArcBoundary_disjointSum_inr,
    betaArcBoundary_disjointSum_inl, betaArcBoundary_disjointSum_inr, splitArcChain,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk]

/-- A `1`-chain on `H₁.disjointSum H₂` is an arc relation iff both of its factor restrictions are
arc relations. -/
theorem mem_arcRelations_disjointSum_iff {c : (Point₁ ⊕ Point₂ → ℤ) × (Point₁ ⊕ Point₂ → ℤ)} :
    c ∈ (H₁.disjointSum H₂).arcRelations ↔
      (splitArcChain c).1 ∈ H₁.arcRelations ∧ (splitArcChain c).2 ∈ H₂.arcRelations := by
  simp only [mem_arcRelations_iff, mem_curveCycles_iff, funext_iff, Sum.forall]
  exact ⟨fun ⟨D, hα, hβ⟩ ↦ ⟨⟨D ∘ Sum.inl, fun p₁ ↦ by simpa [splitArcChain] using hα.1 p₁,
      fun p₁ ↦ by simpa [splitArcChain] using hβ.1 p₁⟩,
    ⟨D ∘ Sum.inr, fun p₂ ↦ by simpa [splitArcChain] using hα.2 p₂,
      fun p₂ ↦ by simpa [splitArcChain] using hβ.2 p₂⟩⟩,
    fun ⟨⟨D₁, hα₁, hβ₁⟩, ⟨D₂, hα₂, hβ₂⟩⟩ ↦ ⟨Sum.elim D₁ D₂,
      ⟨fun p₁ ↦ by simpa [splitArcChain] using hα₁ p₁,
        fun p₂ ↦ by simpa [splitArcChain] using hα₂ p₂⟩,
      ⟨fun p₁ ↦ by simpa [splitArcChain] using hβ₁ p₁,
        fun p₂ ↦ by simpa [splitArcChain] using hβ₂ p₂⟩⟩⟩

/-- Split `1`-cycles on `H₁.disjointSum H₂` into pairs of `1`-cycles on `H₁` and `H₂`. -/
def splitArcCyclesHom : (H₁.disjointSum H₂).arcCycles →+ H₁.arcCycles × H₂.arcCycles where
  toFun c := (⟨(splitArcChain c.1).1, ((H₁.mem_arcCycles_disjointSum_iff H₂).mp c.2).1⟩,
    ⟨(splitArcChain c.1).2, ((H₁.mem_arcCycles_disjointSum_iff H₂).mp c.2).2⟩)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Combine `1`-cycles on `H₁` and `H₂` into a `1`-cycle on `H₁.disjointSum H₂`. -/
def joinArcCyclesHom : H₁.arcCycles × H₂.arcCycles →+ (H₁.disjointSum H₂).arcCycles where
  toFun d := ⟨joinArcChain (d.1.1, d.2.1),
    (H₁.mem_arcCycles_disjointSum_iff H₂).mpr ⟨d.1.2, d.2.2⟩⟩
  map_zero' := by ext (_ | _) <;> rfl
  map_add' _ _ := by ext (_ | _) <;> simp [joinArcChain]

/-- Additive isomorphism decomposing `CurveHomology` of `H₁.disjointSum H₂` as
`H₁.CurveHomology × H₂.CurveHomology`. -/
def curveHomologyDisjointSumEquiv :
    (H₁.disjointSum H₂).CurveHomology ≃+ H₁.CurveHomology × H₂.CurveHomology :=
  AddMonoidHom.toAddEquiv
    (CurveHomology.lift (H₁.disjointSum H₂)
      (((CurveHomology.mk H₁).comp ((AddMonoidHom.fst _ _).comp (H₁.splitArcCyclesHom H₂))).prod
        ((CurveHomology.mk H₂).comp ((AddMonoidHom.snd _ _).comp (H₁.splitArcCyclesHom H₂))))
      fun _ hc ↦ Prod.ext
        ((CurveHomology.mk_eq_zero_iff H₁).mpr ((H₁.mem_arcRelations_disjointSum_iff H₂).mp hc).1)
        ((CurveHomology.mk_eq_zero_iff H₂).mpr ((H₁.mem_arcRelations_disjointSum_iff H₂).mp hc).2))
    ((CurveHomology.lift H₁
        ((CurveHomology.mk (H₁.disjointSum H₂)).comp
          ((H₁.joinArcCyclesHom H₂).comp (AddMonoidHom.inl _ _)))
        fun _ hc₁ ↦ (CurveHomology.mk_eq_zero_iff _).mpr
          ((H₁.mem_arcRelations_disjointSum_iff H₂).mpr ⟨hc₁, zero_mem _⟩)).coprod
      (CurveHomology.lift H₂
        ((CurveHomology.mk (H₁.disjointSum H₂)).comp
          ((H₁.joinArcCyclesHom H₂).comp (AddMonoidHom.inr _ _)))
        fun _ hc₂ ↦ (CurveHomology.mk_eq_zero_iff _).mpr
          ((H₁.mem_arcRelations_disjointSum_iff H₂).mpr ⟨zero_mem _, hc₂⟩)))
    (CurveHomology.hom_ext (H₁.disjointSum H₂) <| AddMonoidHom.ext fun c ↦ by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, CurveHomology.lift_mk,
        AddMonoidHom.prod_apply, AddMonoidHom.coprod_apply, AddMonoidHom.coe_fst,
        AddMonoidHom.coe_snd, AddMonoidHom.inl_apply, AddMonoidHom.inr_apply,
        AddMonoidHom.id_apply, ← map_add]
      exact congrArg (CurveHomology.mk _) (Subtype.ext <| by
        ext (_ | _) <;> simp [joinArcCyclesHom, splitArcCyclesHom, joinArcChain, splitArcChain]))
    (AddMonoidHom.ext fun z ↦ by
      obtain ⟨c₁, hc₁⟩ := CurveHomology.mk_surjective H₁ z.1
      obtain ⟨c₂, hc₂⟩ := CurveHomology.mk_surjective H₂ z.2
      rw [← Prod.eta z, ← hc₁, ← hc₂]
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coprod_apply,
        CurveHomology.lift_mk, AddMonoidHom.inl_apply, AddMonoidHom.inr_apply, ← map_add,
        AddMonoidHom.prod_apply, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd, AddMonoidHom.id_apply]
      exact Prod.ext
        (congrArg (CurveHomology.mk H₁) (Subtype.ext <| by
          ext <;> simp [splitArcCyclesHom, joinArcCyclesHom, splitArcChain, joinArcChain]))
        (congrArg (CurveHomology.mk H₂) (Subtype.ext <| by
          ext <;> simp [splitArcCyclesHom, joinArcCyclesHom, splitArcChain, joinArcChain])))

/-- Evaluation of `curveHomologyDisjointSumEquiv` on a cycle class `CurveHomology.mk`. -/
@[simp] theorem curveHomologyDisjointSumEquiv_mk (c : (H₁.disjointSum H₂).arcCycles) :
    H₁.curveHomologyDisjointSumEquiv H₂ (CurveHomology.mk (H₁.disjointSum H₂) c) =
      (CurveHomology.mk H₁ (H₁.splitArcCyclesHom H₂ c).1,
       CurveHomology.mk H₂ (H₁.splitArcCyclesHom H₂ c).2) := by simp [curveHomologyDisjointSumEquiv]

/-- `curveHomologyDisjointSumEquiv` intertwines `epsilon` with `(H₁.epsilon, H₂.epsilon)`. -/
@[simp, grind =] theorem curveHomologyDisjointSumEquiv_epsilon_symm (x₁ y₁ : H₁.Generator)
    (x₂ y₂ : H₂.Generator) :
    H₁.curveHomologyDisjointSumEquiv H₂
      ((H₁.disjointSum H₂).epsilon
        ((H₁.disjointSumGeneratorEquiv H₂).symm (x₁, x₂))
        ((H₁.disjointSumGeneratorEquiv H₂).symm (y₁, y₂))) =
      (H₁.epsilon x₁ y₁, H₂.epsilon x₂ y₂) := by
  obtain ⟨c₁, hc₁⟩ := H₁.exists_isConnectingChain x₁ y₁
  obtain ⟨c₂, hc₂⟩ := H₂.exists_isConnectingChain x₂ y₂
  have hc : (H₁.disjointSum H₂).IsConnectingChain
      ((H₁.disjointSumGeneratorEquiv H₂).symm (x₁, x₂))
      ((H₁.disjointSumGeneratorEquiv H₂).symm (y₁, y₂)) (joinArcChain (c₁, c₂)) := by
    rw [isConnectingChain_iff] at hc₁ hc₂ ⊢
    rw [generatorChain_disjointSum_symm, generatorChain_disjointSum_symm]
    refine ⟨?_, ?_⟩ <;> ext (p₁ | p₂)
    · simpa [joinArcChain] using congrFun hc₁.1 p₁
    · simpa [joinArcChain] using congrFun hc₂.1 p₂
    · simpa [joinArcChain] using congrFun hc₁.2 p₁
    · simpa [joinArcChain] using congrFun hc₂.2 p₂
  rw [hc.epsilon_eq, curveHomologyDisjointSumEquiv_mk, hc₁.epsilon_eq, hc₂.epsilon_eq]
  exact Prod.ext (congrArg (CurveHomology.mk H₁) (Subtype.ext (Prod.ext rfl rfl)))
    (congrArg (CurveHomology.mk H₂) (Subtype.ext (Prod.ext rfl rfl)))

/-- On left points, `pointMeasure` of `H₁.disjointSum H₂` restricts to `H₁.pointMeasure`. -/
@[grind =] theorem pointMeasure_disjointSum_inl (D : Region₁ ⊕ Region₂ → ℤ)
    (p₁ : Point₁) :
    (H₁.disjointSum H₂).pointMeasure D (Sum.inl p₁) = H₁.pointMeasure (D ∘ Sum.inl) p₁ := by
  simp [pointMeasure_apply]

/-- On right points, `pointMeasure` of `H₁.disjointSum H₂` restricts to `H₂.pointMeasure`. -/
@[grind =] theorem pointMeasure_disjointSum_inr (D : Region₁ ⊕ Region₂ → ℤ)
    (p₂ : Point₂) :
    (H₁.disjointSum H₂).pointMeasure D (Sum.inr p₂) = H₂.pointMeasure (D ∘ Sum.inr) p₂ := by
  simp [pointMeasure_apply]

/-- Additivity of `generatorPointMeasure` across `H₁.disjointSum H₂`. -/
@[grind =] theorem generatorPointMeasure_disjointSum (x₁ : H₁.Generator)
    (x₂ : H₂.Generator) (D : Region₁ ⊕ Region₂ → ℤ) :
    (H₁.disjointSum H₂).generatorPointMeasure
      ((H₁.disjointSumGeneratorEquiv H₂).symm (x₁, x₂)) D =
      H₁.generatorPointMeasure x₁ (D ∘ Sum.inl) +
        H₂.generatorPointMeasure x₂ (D ∘ Sum.inr) := by
  rw [generatorPointMeasure_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type,
    generatorPointMeasure_apply, generatorPointMeasure_apply]
  have hcast := H₁.toHeegaardIntersectionSystem.point_disjointSumGeneratorEquiv_symm_castAdd
    H₂.toHeegaardIntersectionSystem (x₁, x₂)
  have hnat := H₁.toHeegaardIntersectionSystem.point_disjointSumGeneratorEquiv_symm_natAdd
    H₂.toHeegaardIntersectionSystem (x₁, x₂)
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (H₁.disjointSum H₂).pointMeasure D
      ((H₁.toHeegaardIntersectionSystem.disjointSum H₂.toHeegaardIntersectionSystem).point
        ((H₁.toHeegaardIntersectionSystem.disjointSumGeneratorEquiv
          H₂.toHeegaardIntersectionSystem).symm (x₁, x₂)) (Fin.castAdd n₂ i)) = _
    rw [hcast i, pointMeasure_disjointSum_inl]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (H₁.disjointSum H₂).pointMeasure D
      ((H₁.toHeegaardIntersectionSystem.disjointSum H₂.toHeegaardIntersectionSystem).point
        ((H₁.toHeegaardIntersectionSystem.disjointSumGeneratorEquiv
          H₂.toHeegaardIntersectionSystem).symm (x₁, x₂)) (Fin.natAdd n₁ j)) = _
    rw [hnat j, pointMeasure_disjointSum_inr]

section CornerEulerMaslov

variable [Fintype Point₁] [Fintype Point₂] [DecidableEq Region₁] [DecidableEq Region₂]

/-- Left regions preserve their corner count in `H₁.disjointSum H₂`. -/
@[simp, grind =] theorem cornerCount_disjointSum_inl (r₁ : Region₁) :
    (H₁.disjointSum H₂).cornerCount (Sum.inl r₁) = H₁.cornerCount r₁ := by
  rw [cornerCount_eq_card, cornerCount_eq_card, Finset.card_filter, Finset.card_filter,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
  have h2 : ∑ p₂ : Point₂, ∑ j : Fin 4,
      (if (H₁.disjointSum H₂).cornerRegion (Sum.inr p₂) j = Sum.inl r₁ then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun p₂ _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      fin_cases j <;> simp [cornerRegion_eq]
  rw [h2, add_zero]
  exact Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    fin_cases j <;> simp [cornerRegion_eq]

/-- Right regions preserve their corner count in `H₁.disjointSum H₂`. -/
@[simp, grind =] theorem cornerCount_disjointSum_inr (r₂ : Region₂) :
    (H₁.disjointSum H₂).cornerCount (Sum.inr r₂) = H₂.cornerCount r₂ := by
  rw [cornerCount_eq_card, cornerCount_eq_card, Finset.card_filter, Finset.card_filter,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
  have h1 : ∑ p₁ : Point₁, ∑ j : Fin 4,
      (if (H₁.disjointSum H₂).cornerRegion (Sum.inl p₁) j = Sum.inr r₂ then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun p₁ _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      fin_cases j <;> simp [cornerRegion_eq]
  rw [h1, zero_add]
  exact Finset.sum_congr rfl fun p₂ _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    fin_cases j <;> simp [cornerRegion_eq]

/-- `H₁.disjointSum H₂` is nice for `Sum.elim χ₁ χ₂` iff both factors are nice. -/
@[simp, grind =] theorem isNice_disjointSum_iff (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ) :
    (H₁.disjointSum H₂).IsNice (Sum.elim χ₁ χ₂) ↔ H₁.IsNice χ₁ ∧ H₂.IsNice χ₂ := by
  rw [isNice_iff, isNice_iff, isNice_iff]; simp [Sum.forall]

variable [Fintype Region₁] [Fintype Region₂]

/-- Additivity of `eulerMeasure` across `H₁.disjointSum H₂`. -/
@[grind =] theorem eulerMeasure_disjointSum (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ)
    (D : Region₁ ⊕ Region₂ → ℤ) :
    (H₁.disjointSum H₂).eulerMeasure (Sum.elim χ₁ χ₂) D =
      H₁.eulerMeasure χ₁ (D ∘ Sum.inl) + H₂.eulerMeasure χ₂ (D ∘ Sum.inr) := by
  rw [eulerMeasure_apply, Fintype.sum_sum_type, eulerMeasure_apply, eulerMeasure_apply]
  simp only [Sum.elim_inl, Sum.elim_inr, cornerCount_disjointSum_inl, cornerCount_disjointSum_inr,
    Function.comp_apply]

/-- Additivity of the combinatorial Maslov index across `H₁.disjointSum H₂`. -/
@[grind =] theorem maslovIndex_disjointSum (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ)
    (x₁ y₁ : H₁.Generator) (x₂ y₂ : H₂.Generator) (D : Region₁ ⊕ Region₂ → ℤ) :
    (H₁.disjointSum H₂).maslovIndex (Sum.elim χ₁ χ₂)
      ((H₁.disjointSumGeneratorEquiv H₂).symm (x₁, x₂))
      ((H₁.disjointSumGeneratorEquiv H₂).symm (y₁, y₂)) D =
      H₁.maslovIndex χ₁ x₁ y₁ (D ∘ Sum.inl) + H₂.maslovIndex χ₂ x₂ y₂ (D ∘ Sum.inr) := by
  rw [maslovIndex_apply, maslovIndex_apply, maslovIndex_apply, eulerMeasure_disjointSum,
    generatorPointMeasure_disjointSum, generatorPointMeasure_disjointSum]; ring

end CornerEulerMaslov

end DisjointSumStructure

end TauCeti.HeegaardRegionSystem

end
