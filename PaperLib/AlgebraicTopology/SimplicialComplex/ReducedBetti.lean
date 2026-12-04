module

public import PaperLib.AlgebraicTopology.SimplicialComplex.HomologySphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.LinkCycle

/-!
# Reduced Simplicial Betti Numbers, Parity, and Sphere Link Evaluations

Reduced simplicial Betti numbers `\tilde{β}_{-1}(K)`, `\tilde{β}_n(K; 𝔽)` (`n ≥ 0`), and total
reduced Betti numbers `\tilde{β}_{\mathrm{tot}}(K; 𝔽)` for simplicial precomplexes over arbitrary
division rings `𝔽`; active-complex face-count and Euler-characteristic bridges; positivity
`1 ≤ β_0(K_{\mathrm{act}}; 𝔽)` for finite nonempty precomplexes; the bounded reduced
Euler–Poincaré formula and mod-`2` parity congruence `\tilde{β}_{\mathrm{tot}}(K; 𝔽) ≡ \tilde{χ}(K)
\pmod{2}`; exact evaluations on induced subcomplexes of single vertices, combinatorial `0`-spheres,
and `1`-dimensional link cycles (including the Edelsbrunner–Harer cyclic sign-transition formula
`|\beta_0^{\mathrm{trans}} - 1|` and single-arc vanishing); and concrete benchmark witnesses on
`Fin 2`, `Fin 4` (`C_4`), and `Fin 6` (`C_6`).

## Main declarations

- `PreAbstractSimplicialComplex.reducedBettiMinusOne`,
  `PreAbstractSimplicialComplex.reducedBettiNumber`,
  `PreAbstractSimplicialComplex.totalReducedBetti`,
  `PreAbstractSimplicialComplex.reducedBettiNumber_bot`,
  `PreAbstractSimplicialComplex.totalReducedBetti_bot`.
- `PreAbstractSimplicialComplex.faceCount_activeComplex_eq`,
  `PreAbstractSimplicialComplex.eulerChar_activeComplex_eq`,
  `PreAbstractSimplicialComplex.one_le_bettiNumber_activeComplex_zero_of_ne_bot`,
  `PreAbstractSimplicialComplex.reducedEulerChar_eq_sum_reducedBettiNumber`,
  `PreAbstractSimplicialComplex.totalReducedBetti_eq_add_sum`,
  `PreAbstractSimplicialComplex.intCast_totalReducedBetti_modEq_reducedEulerChar`,
  `PreAbstractSimplicialComplex.even_totalReducedBetti_iff`.
- `PreAbstractSimplicialComplex.totalReducedBetti_point`,
  `PreAbstractSimplicialComplex.totalReducedBetti_simplex_singleton`,
  `PreAbstractSimplicialComplex.totalReducedBetti_restrict_simplexBoundary_pair`,
  `PreAbstractSimplicialComplex.totalReducedBetti_restrict_simplexBoundary_pair_ne_zero_iff`.
- `PreAbstractSimplicialComplex.IsLinkCycle.reducedBettiNumber_restrict_of_two_le`,
  `PreAbstractSimplicialComplex.IsLinkCycle.totalReducedBetti_restrict_eq`,
  `PreAbstractSimplicialComplex.reducedBettiMinusOne_restrict`,
  `PreAbstractSimplicialComplex.IsLinkCycle.reducedBettiNumber_restrict_one`,
  `PreAbstractSimplicialComplex.IsLinkCycle.intCast_totalReducedBetti_restrict_lt_zero_eq_abs`,
  `PreAbstractSimplicialComplex.IsLinkCycle.totalReducedBetti_restrict_lt_zero_eq_natAbs`,
  `IsLinkCycle.totalReducedBetti_restrict_eq_zero_of_bettiNumber_zero_eq_one`
  (in `PreAbstractSimplicialComplex`).
- `PreAbstractSimplicialComplex.fourCycle`, `PreAbstractSimplicialComplex.sixCycle`,
  `PreAbstractSimplicialComplex.isLinkCycle_fourCycle`,
  `PreAbstractSimplicialComplex.isLinkCycle_sixCycle`,
  `PreAbstractSimplicialComplex.totalReducedBetti_fourCycle_alternating`,
  `PreAbstractSimplicialComplex.totalReducedBetti_fourCycle_single_arc`,
  `PreAbstractSimplicialComplex.totalReducedBetti_sixCycle_alternating`.
-/

@[expose] public section

noncomputable section

/-- Classical decidability helper for local simplicial operations. -/
local instance (priority := 10) instReducedBettiPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

universe u v

open PaperLib.PreAbstractSimplicialComplex (activeComplex mem_activeComplex_iff)

namespace PreAbstractSimplicialComplex

/-! ### 1. Reduced simplicial Betti numbers and total reduced Betti number -/

section MinusOne

variable {ι : Type u}

/-- Degree-`(-1)` reduced Betti number `\tilde{β}_{-1}(K)` of a simplicial precomplex `K`: equal
to `1` if `K = ⊥` and `0` otherwise. -/
def reducedBettiMinusOne (K : PreAbstractSimplicialComplex ι) : ℕ :=
  if K = ⊥ then 1 else 0

/-- Definitional equation for `PreAbstractSimplicialComplex.reducedBettiMinusOne`. -/
theorem reducedBettiMinusOne_def (K : PreAbstractSimplicialComplex ι) :
    K.reducedBettiMinusOne = if K = ⊥ then 1 else 0 := rfl

/-- The void precomplex `⊥` has `\tilde{β}_{-1}(⊥) = 1`. -/
@[simp, grind =]
theorem reducedBettiMinusOne_bot : (⊥ : PreAbstractSimplicialComplex ι).reducedBettiMinusOne = 1 :=
  ite_eq_left rfl

/-- Any nonempty precomplex `K ≠ ⊥` has `\tilde{β}_{-1}(K) = 0`. -/
theorem reducedBettiMinusOne_of_ne_bot {K : PreAbstractSimplicialComplex ι} (hK : K ≠ ⊥) :
    K.reducedBettiMinusOne = 0 := ite_eq_right hK

/-- `\tilde{β}_{-1}(K) = 1` if and only if `K = ⊥`. -/
@[simp, grind =]
theorem reducedBettiMinusOne_eq_one_iff {K : PreAbstractSimplicialComplex ι} :
    K.reducedBettiMinusOne = 1 ↔ K = ⊥ := by
  rw [reducedBettiMinusOne_def]; split_ifs with h <;> simp [h]

/-- `\tilde{β}_{-1}(K) = 0` if and only if `K ≠ ⊥`. -/
@[simp, grind =]
theorem reducedBettiMinusOne_eq_zero_iff {K : PreAbstractSimplicialComplex ι} :
    K.reducedBettiMinusOne = 0 ↔ K ≠ ⊥ := by
  rw [reducedBettiMinusOne_def]; split_ifs with h <;> simp [h]

end MinusOne

section ReducedBettiDefs

variable {ι : Type u} [LinearOrder ι]

/-- Nonnegative reduced simplicial Betti numbers `\tilde{β}_n(K; 𝔽)` of a simplicial precomplex
`K` over a division ring `𝔽`: at `0`, `0` if `K = ⊥` and `β_0(K_{\mathrm{act}}; 𝔽) - 1` otherwise;
at `n + 1`, `β_{n + 1}(K_{\mathrm{act}}; 𝔽)`. -/
def reducedBettiNumber (K : PreAbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] :
    ℕ → ℕ
  | 0 => if K = ⊥ then 0 else (activeComplex K).bettiNumber 𝔽 0 - 1
  | n + 1 => (activeComplex K).bettiNumber 𝔽 (n + 1)

/-- Definitional equation for `PreAbstractSimplicialComplex.reducedBettiNumber`. -/
theorem reducedBettiNumber_def (K : PreAbstractSimplicialComplex ι)
    (𝔽 : Type v) [DivisionRing 𝔽] (n : ℕ) :
    K.reducedBettiNumber 𝔽 n =
      match n with
      | 0 => if K = ⊥ then 0 else (activeComplex K).bettiNumber 𝔽 0 - 1
      | m + 1 => (activeComplex K).bettiNumber 𝔽 (m + 1) := rfl

/-- Degree-`0` formula for `PreAbstractSimplicialComplex.reducedBettiNumber`. -/
theorem reducedBettiNumber_zero (K : PreAbstractSimplicialComplex ι)
    (𝔽 : Type v) [DivisionRing 𝔽] :
    K.reducedBettiNumber 𝔽 0 = if K = ⊥ then 0 else (activeComplex K).bettiNumber 𝔽 0 - 1 := rfl

/-- Positive-degree formula for `PreAbstractSimplicialComplex.reducedBettiNumber`. -/
theorem reducedBettiNumber_succ (K : PreAbstractSimplicialComplex ι)
    (𝔽 : Type v) [DivisionRing 𝔽] (n : ℕ) :
    K.reducedBettiNumber 𝔽 (n + 1) = (activeComplex K).bettiNumber 𝔽 (n + 1) := rfl

/-- Every nonnegative reduced Betti number of the void precomplex `⊥` vanishes. -/
@[simp, grind =]
theorem reducedBettiNumber_bot (𝔽 : Type v) [DivisionRing 𝔽] (n : ℕ) :
    (⊥ : PreAbstractSimplicialComplex ι).reducedBettiNumber 𝔽 n = 0 := by
  cases n with
  | zero => simp [reducedBettiNumber_zero]
  | succ m =>
    rw [reducedBettiNumber_succ]
    exact AbstractSimplicialComplex.bettiNumber_eq_zero_of_bound 𝔽 (d := 0)
      (fun _ hσ ↦ False.elim (mem_activeComplex_iff.mp hσ)) (Nat.zero_le _)

/-- Total reduced Betti number `\tilde{β}_{\mathrm{tot}}(K; 𝔽) = \tilde{β}_{-1}(K) +
∑ᶠ n, \tilde{β}_n(K; 𝔽)` of a simplicial precomplex `K` over a division ring `𝔽`. -/
def totalReducedBetti (K : PreAbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] : ℕ :=
  K.reducedBettiMinusOne + ∑ᶠ n : ℕ, K.reducedBettiNumber 𝔽 n

/-- Definitional equation for `PreAbstractSimplicialComplex.totalReducedBetti`. -/
theorem totalReducedBetti_def (K : PreAbstractSimplicialComplex ι)
    (𝔽 : Type v) [DivisionRing 𝔽] :
    K.totalReducedBetti 𝔽 = K.reducedBettiMinusOne + ∑ᶠ n : ℕ, K.reducedBettiNumber 𝔽 n := rfl

/-- The void precomplex `⊥` has total reduced Betti number `1`. -/
@[simp, grind =]
theorem totalReducedBetti_bot (𝔽 : Type v) [DivisionRing 𝔽] :
    (⊥ : PreAbstractSimplicialComplex ι).totalReducedBetti 𝔽 = 1 := by
  rw [totalReducedBetti_def, reducedBettiMinusOne_bot]
  simp only [reducedBettiNumber_bot, finsum_zero, add_zero]

end ReducedBettiDefs

/-! ### 2. Active-complex bridges, reduced Euler–Poincaré formula, and parity -/

section ActiveComplexEuler

variable {ι : Type u}

private theorem exists_mem_vertices_of_ne_bot {K : PreAbstractSimplicialComplex ι} (hK : K ≠ ⊥) :
    ∃ v : ι, ({v} : Finset ι) ∈ K := by
  by_contra hall; push Not at hall
  refine hK (SetLike.ext fun σ ↦ ⟨fun hσ ↦ ?_, False.elim⟩)
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
  exact hall v (singleton_mem_of_mem hσ hv)

private def toActiveEmb {K : PreAbstractSimplicialComplex ι} {τ : Finset ι} (hτ : τ ∈ K) :
    {x : ι // x ∈ τ} ↪ {v : ι // ({v} : Finset ι) ∈ K} where
  toFun x := ⟨x.1, singleton_mem_of_mem hτ x.2⟩
  inj' _ _ h := Subtype.ext (congrArg (Subtype.val : {v : ι // ({v} : Finset ι) ∈ K} → ι) h)

private theorem map_subtype_toActiveEmb {K : PreAbstractSimplicialComplex ι} {τ : Finset ι}
    (hτ : τ ∈ K) :
    (τ.attach.map (toActiveEmb hτ)).map
      (Function.Embedding.subtype fun v : ι ↦ ({v} : Finset ι) ∈ K) = τ := by
  ext y
  simp only [Finset.mem_map, Finset.mem_attach, Function.Embedding.coe_subtype, true_and]
  constructor
  · rintro ⟨w, ⟨⟨a, ha⟩, hw⟩, rfl⟩
    have hwa : w.1 = a := congrArg Subtype.val hw.symm
    exact hwa ▸ ha
  · intro hy
    exact ⟨⟨y, singleton_mem_of_mem hτ hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩

private def activeFaceEquiv (K : PreAbstractSimplicialComplex ι) :
    TauCeti.SetLike.Face (activeComplex K) ≃ TauCeti.SetLike.Face K where
  toFun σ := ⟨σ.1.map (Function.Embedding.subtype fun v : ι ↦ ({v} : Finset ι) ∈ K),
    mem_activeComplex_iff.mp σ.2⟩
  invFun τ := ⟨τ.1.attach.map (toActiveEmb τ.2),
    mem_activeComplex_iff.mpr ((map_subtype_toActiveEmb τ.2).symm ▸ τ.2)⟩
  left_inv σ := Subtype.ext <| Finset.map_inj.mp
    (map_subtype_toActiveEmb (mem_activeComplex_iff.mp σ.2))
  right_inv τ := Subtype.ext (map_subtype_toActiveEmb τ.2)

private theorem finite_faces_activeComplex_iff {K : PreAbstractSimplicialComplex ι} :
    (activeComplex K).faces.Finite ↔ K.faces.Finite := by
  rw [← Set.finite_coe_iff, ← Set.finite_coe_iff]
  exact Equiv.finite_iff (activeFaceEquiv K)

/-- `activeComplex K` has the same `n`-dimensional face count as `K` in every dimension `n`. -/
@[simp, grind =]
theorem faceCount_activeComplex_eq (K : PreAbstractSimplicialComplex ι) (n : ℕ) :
    (activeComplex K).faceCount n = K.faceCount n := by
  rw [AbstractSimplicialComplex.faceCount_def, faceCount_def, faceCount_def]
  refine Set.ncard_congr
    (fun σ _ ↦ σ.map (Function.Embedding.subtype fun v : ι ↦ ({v} : Finset ι) ∈ K))
    (fun _ ⟨hσ, hc⟩ ↦ ⟨mem_activeComplex_iff.mp hσ, (Finset.card_map _).trans hc⟩)
    (fun _ _ _ _ h ↦ Finset.map_inj.mp h) fun τ ⟨hτ, hc⟩ ↦ ?_
  let σ₀ : Finset {v : ι // ({v} : Finset ι) ∈ K} := τ.attach.map (toActiveEmb hτ)
  have hmap : σ₀.map (Function.Embedding.subtype fun v : ι ↦ ({v} : Finset ι) ∈ K) = τ :=
    map_subtype_toActiveEmb hτ
  exact ⟨σ₀, ⟨mem_activeComplex_iff.mpr (hmap.symm ▸ hτ),
    by rw [← Finset.card_map (Function.Embedding.subtype _), hmap, hc]⟩, hmap⟩

/-- `activeComplex K` has the same combinatorial Euler characteristic as `K`. -/
@[simp, grind =]
theorem eulerChar_activeComplex_eq (K : PreAbstractSimplicialComplex ι) :
    (activeComplex K).eulerChar = K.eulerChar := by
  rw [AbstractSimplicialComplex.eulerChar_def, eulerChar_def, eulerChar_def,
    ← finsum_comp_equiv (activeFaceEquiv K)]
  refine finsum_congr fun σ ↦ ?_
  have hc : ((activeFaceEquiv K) σ).1.card = σ.1.card :=
    Finset.card_map (Function.Embedding.subtype fun v : ι ↦ ({v} : Finset ι) ∈ K)
  rw [hc]

/-- `activeComplex K` has the same reduced Euler characteristic as `K`. -/
@[simp, grind =]
theorem reducedEulerChar_activeComplex_eq (K : PreAbstractSimplicialComplex ι) :
    (activeComplex K).reducedEulerChar = K.reducedEulerChar := by
  rw [AbstractSimplicialComplex.reducedEulerChar_eq_sub_one, eulerChar_activeComplex_eq,
    reducedEulerChar_def]

end ActiveComplexEuler

section ReducedEulerPoincare

variable {ι : Type u} [LinearOrder ι]

/-- Every finite nonempty simplicial precomplex `K ≠ ⊥` has `1 ≤ β_0(K_{\mathrm{act}}; 𝔽)` over
any division ring `𝔽`. -/
theorem one_le_bettiNumber_activeComplex_zero_of_ne_bot {K : PreAbstractSimplicialComplex ι}
    (𝔽 : Type v) [DivisionRing 𝔽] (hfin : K.faces.Finite) (hK : K ≠ ⊥) :
    1 ≤ (activeComplex K).bettiNumber 𝔽 0 := by
  obtain ⟨v₀, hv₀⟩ := exists_mem_vertices_of_ne_bot hK
  let A := activeComplex K
  let x₀ : {v : ι // ({v} : Finset ι) ∈ K} := ⟨v₀, hv₀⟩
  have : Finite (AbstractSimplicialComplex.RealizationCell A 0) :=
    A.finite_realizationCell_of_finite (finite_faces_activeComplex_iff.mpr hfin)
  let ε : TauCeti.OrderedSimplicialChain A 𝔽 0 →ₗ[𝔽] 𝔽 :=
    Finsupp.linearCombination 𝔽 (fun _ ↦ (1 : 𝔽))
  let Bsub : Submodule 𝔽 (LinearMap.ker (A.orderedOutBoundary 𝔽 0)) :=
    (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := A) 𝔽 0)).comap
      (LinearMap.ker (A.orderedOutBoundary 𝔽 0)).subtype
  let εKer : LinearMap.ker (A.orderedOutBoundary 𝔽 0) →ₗ[𝔽] 𝔽 :=
    ε.comp (LinearMap.ker (A.orderedOutBoundary 𝔽 0)).subtype
  have hB_le : Bsub ≤ LinearMap.ker εKer := fun z hz ↦ by
    rw [Submodule.mem_comap, Submodule.coe_subtype] at hz
    exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp
      (LinearMap.range_le_ker_iff.mpr
        (TauCeti.OrderedSimplicialChain.augmentation_comp_boundary 𝔽) hz))
  let φ : A.SimplicialHomology 𝔽 0 →ₗ[𝔽] 𝔽 := Submodule.liftQ Bsub εKer hB_le
  have hsurj : Function.Surjective φ := fun a ↦ by
    refine ⟨Submodule.Quotient.mk
      ⟨Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex A x₀) a, by simp⟩, ?_⟩
    rw [Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      Finsupp.linearCombination_single, smul_eq_mul, mul_one]
  have hdim := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hdim
  change 1 + Module.finrank 𝔽 (LinearMap.ker φ) =
    Module.finrank 𝔽 ((activeComplex K).SimplicialHomology 𝔽 0) at hdim
  rw [← (activeComplex K).bettiNumber_def 𝔽 0] at hdim
  omega

/-- If `K ≠ ⊥` and any two active vertices of `K` are reachable in `K.oneSkeleton`, then
`β_0(K_{\mathrm{act}}; 𝔽) = 1`. -/
theorem bettiNumber_activeComplex_zero_eq_one_of_reachable {K : PreAbstractSimplicialComplex ι}
    (𝔽 : Type v) [DivisionRing 𝔽] (hK : K ≠ ⊥)
    (hconn : ∀ u ∈ K.vertices, ∀ v ∈ K.vertices, K.oneSkeleton.Reachable u v) :
    (activeComplex K).bettiNumber 𝔽 0 = 1 := by
  obtain ⟨v₀, hv₀⟩ := exists_mem_vertices_of_ne_bot hK
  let A := activeComplex K
  let x₀ : {v : ι // ({v} : Finset ι) ∈ K} := ⟨v₀, hv₀⟩
  let ε : TauCeti.OrderedSimplicialChain A 𝔽 0 →ₗ[𝔽] 𝔽 :=
    Finsupp.linearCombination 𝔽 (fun _ ↦ (1 : 𝔽))
  have hker_out : LinearMap.ker (A.orderedOutBoundary 𝔽 0) = ⊤ := by ext x; simp
  have hcone : ∀ (u w : {v : ι // ({v} : Finset ι) ∈ K}), u < w → ({u.1, w.1} : Finset ι) ∈ K →
      Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex A w) (1 : 𝔽) -
        Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex A u) 1 ∈
        LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := A) 𝔽 0) := by
    intro u w hlt hmemK
    have hmemA_gen : ∀ [DecidableEq {v : ι // ({v} : Finset ι) ∈ K}],
        insert w (AbstractSimplicialComplex.RealizationCell.vertex A u).1.1 ∈ A := fun [_] ↦ by
      rw [AbstractSimplicialComplex.RealizationCell.vertex_val, mem_activeComplex_iff]
      simpa [Finset.pair_comm] using hmemK
    let hmemA := @hmemA_gen LinearOrder.toDecidableEq
    have hlt' : ∀ z ∈ (AbstractSimplicialComplex.RealizationCell.vertex A u).1.1, z < w := by
      intro z hz
      rw [AbstractSimplicialComplex.RealizationCell.vertex_val, Finset.mem_singleton] at hz
      exact hz ▸ hlt
    let e := (AbstractSimplicialComplex.RealizationCell.vertex A u).cone w hlt' hmemA
    have hf0 : e.face 0 = AbstractSimplicialComplex.RealizationCell.vertex A w :=
      AbstractSimplicialComplex.RealizationCell.face_cone_zero _ w hlt' hmemA
    have hf1 : e.face 1 = AbstractSimplicialComplex.RealizationCell.vertex A u :=
      AbstractSimplicialComplex.RealizationCell.face_cone_last _ w hlt' hmemA
    refine ⟨Finsupp.single e 1, ?_⟩
    rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two, hf0, hf1]
    simp [sub_eq_add_neg]
  have hstep : ∀ (x y : {v : ι // ({v} : Finset ι) ∈ K}), K.oneSkeleton.Adj x.1 y.1 →
      Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex A y) (1 : 𝔽) -
        Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex A x) 1 ∈
        LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := A) 𝔽 0) := by
    intro x y hadj
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact hcone x y hlt (oneSkeleton_adj.mp hadj).2
    · exact False.elim (K.oneSkeleton.loopless.irrefl x.1 hadj)
    · have hneg := Submodule.neg_mem _ (hcone y x hgt (oneSkeleton_adj.mp hadj.symm).2)
      rwa [neg_sub] at hneg
  have hreach : ∀ (w : {v : ι // ({v} : Finset ι) ∈ K}),
      Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex A w) (1 : 𝔽) -
        Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex A x₀) 1 ∈
        LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := A) 𝔽 0) := by
    intro w
    have hrt := (SimpleGraph.reachable_iff_reflTransGen v₀ w.1).mp
      (hconn v₀ (mem_vertices.mpr hv₀) w.1 (mem_vertices.mpr w.2))
    suffices ∀ z : ι, Relation.ReflTransGen K.oneSkeleton.Adj v₀ z → ∀ hz : ({z} : Finset ι) ∈ K,
        Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex A ⟨z, hz⟩) (1 : 𝔽) -
          Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex A x₀) 1 ∈
          LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := A) 𝔽 0) from
      this w.1 hrt w.2
    intro z hrz
    induction hrz with
    | refl =>
      intro hz0
      have hx : (⟨v₀, hz0⟩ : {v : ι // ({v} : Finset ι) ∈ K}) = x₀ := rfl
      rw [hx, sub_self]
      exact Submodule.zero_mem _
    | @tail b c _ hbc ih =>
      intro hc
      have hb : ({b} : Finset ι) ∈ K := mem_vertices.mp (mem_vertices_of_oneSkeleton_adj hbc.symm)
      have hadd := Submodule.add_mem _ (hstep ⟨b, hb⟩ ⟨c, hc⟩ hbc) (ih hb)
      rwa [sub_add_sub_cancel] at hadd
  have hrange : LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := A) 𝔽 0) =
      LinearMap.ker ε := by
    refine le_antisymm
      (LinearMap.range_le_ker_iff.mpr (TauCeti.OrderedSimplicialChain.augmentation_comp_boundary 𝔽))
      fun z hz ↦ ?_
    rw [LinearMap.mem_ker] at hz
    have hdecomp : z = ε z •
          Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex A x₀) 1 +
        ∑ c ∈ z.support, z c • (Finsupp.single c 1 -
          Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex A x₀) 1) := by
      classical
      have hε : ε z = ∑ c ∈ z.support, z c := by
        simp [ε, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [hε, Finset.sum_smul]
      conv_lhs => rw [← z.sum_single]
      simp only [Finsupp.sum, smul_sub, Finset.sum_sub_distrib, Finsupp.smul_single,
        smul_eq_mul, mul_one]
      abel
    rw [hz, zero_smul, zero_add] at hdecomp
    rw [hdecomp]
    refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_
    rw [c.eq_vertex]
    exact hreach (c.vertexEmbedding 0)
  have hsurj : Function.Surjective ε := fun a ↦
    ⟨Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex A x₀) a, by simp [ε]⟩
  let eTop : (LinearMap.ker (A.orderedOutBoundary 𝔽 0) : Type _) ≃ₗ[𝔽]
      TauCeti.OrderedSimplicialChain A 𝔽 0 :=
    { toFun := Subtype.val
      invFun := fun z ↦ ⟨z, hker_out ▸ Submodule.mem_top⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eHom : A.SimplicialHomology 𝔽 0 ≃ₗ[𝔽] 𝔽 :=
    (Submodule.Quotient.equiv _ (LinearMap.ker ε) eTop (by
      ext x; rw [Submodule.mem_map, LinearMap.mem_ker]
      refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨⟨x, hker_out ▸ Submodule.mem_top⟩, ?_, rfl⟩⟩
      · rw [Submodule.mem_comap, Submodule.coe_subtype, hrange, LinearMap.mem_ker] at hy
        exact hxy ▸ hy
      · rwa [Submodule.mem_comap, Submodule.coe_subtype, hrange, LinearMap.mem_ker])).trans
      (ε.quotKerEquivOfSurjective hsurj)
  rw [AbstractSimplicialComplex.bettiNumber_def, eHom.finrank_eq, Module.finrank_self]

/-- If every face of `K` has cardinality at most `d`, then `\tilde{β}_n(K; 𝔽) = 0` for `d ≤ n`. -/
theorem reducedBettiNumber_eq_zero_of_bound {K : PreAbstractSimplicialComplex ι}
    (𝔽 : Type v) [DivisionRing 𝔽] {d n : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d) (hn : d ≤ n) :
    K.reducedBettiNumber 𝔽 n = 0 := by
  cases n with
  | zero =>
    have hbot : K = ⊥ := SetLike.ext fun σ ↦
      ⟨fun hσ ↦ by
        have := Finset.card_pos.mpr (K.isRelLowerSet_faces hσ).1
        have := hd σ hσ; omega, False.elim⟩
    rw [hbot, reducedBettiNumber_bot]
  | succ m =>
    rw [reducedBettiNumber_succ]
    refine (activeComplex K).bettiNumber_eq_zero_of_bound 𝔽 (d := d) (fun σ hσ ↦ ?_) hn
    rw [← Finset.card_map (Function.Embedding.subtype fun v : ι ↦ ({v} : Finset ι) ∈ K)]
    exact hd _ (mem_activeComplex_iff.mp hσ)

/-- Bounded sum formula for `\tilde{β}_{\mathrm{tot}}(K; 𝔽)` when every face of `K` has
cardinality at most `d`. -/
theorem totalReducedBetti_eq_add_sum {K : PreAbstractSimplicialComplex ι}
    (𝔽 : Type v) [DivisionRing 𝔽] {d : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d) :
    K.totalReducedBetti 𝔽 =
      K.reducedBettiMinusOne + ∑ n ∈ Finset.range d, K.reducedBettiNumber 𝔽 n := by
  rw [totalReducedBetti_def, finsum_eq_sum_of_support_subset _ (s := Finset.range d)]
  intro n hn
  rw [Function.mem_support] at hn
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hnd
  exact hn (K.reducedBettiNumber_eq_zero_of_bound 𝔽 hd (Nat.le_of_not_lt hnd))

/-- Reduced simplicial Euler–Poincaré formula: for any precomplex `K` with finitely many faces of
cardinality at most `d`, `\tilde{χ}(K) = -\tilde{β}_{-1}(K) + ∑_{n = 0}^{d - 1} (-1)^n
\tilde{β}_n(K; 𝔽)`. -/
theorem reducedEulerChar_eq_sum_reducedBettiNumber {K : PreAbstractSimplicialComplex ι}
    (𝔽 : Type v) [DivisionRing 𝔽] {d : ℕ} (hfin : K.faces.Finite)
    (hd : ∀ σ ∈ K, σ.card ≤ d) :
    K.reducedEulerChar =
      -(K.reducedBettiMinusOne : ℤ) +
        ∑ n ∈ Finset.range d, (-1 : ℤ) ^ n * (K.reducedBettiNumber 𝔽 n : ℤ) := by
  by_cases hK : K = ⊥
  · subst hK; simp
  · obtain ⟨v₀, hv₀⟩ := exists_mem_vertices_of_ne_bot hK
    have hd1 : 1 ≤ d := by simpa using hd {v₀} hv₀
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    have : Finite (TauCeti.SetLike.Face (activeComplex K)) :=
      finite_faces_activeComplex_iff.mpr hfin
    have hdA : ∀ σ ∈ activeComplex K, σ.card ≤ m + 1 := fun σ hσ ↦ by
      rw [← Finset.card_map (Function.Embedding.subtype fun v : ι ↦ ({v} : Finset ι) ∈ K)]
      exact hd _ (mem_activeComplex_iff.mp hσ)
    have hep := (activeComplex K).eulerChar_eq_sum_bettiNumber 𝔽 hdA
    rw [eulerChar_activeComplex_eq, Finset.sum_range_succ'] at hep
    have hge1 := one_le_bettiNumber_activeComplex_zero_of_ne_bot 𝔽 hfin hK
    have h0 : (K.reducedBettiNumber 𝔽 0 : ℤ) = ((activeComplex K).bettiNumber 𝔽 0 : ℤ) - 1 := by
      rw [reducedBettiNumber_zero, ite_eq_right hK]; omega
    rw [reducedEulerChar_def, hep, reducedBettiMinusOne_of_ne_bot hK, Finset.sum_range_succ', h0]
    simp_rw [reducedBettiNumber_succ]; ring

private theorem two_dvd_neg_one_pow_sub_one : ∀ n : ℕ, (2 : ℤ) ∣ (-1 : ℤ) ^ n - 1
  | 0 => by norm_num
  | n + 1 => by
    obtain ⟨k, hk⟩ := two_dvd_neg_one_pow_sub_one n
    exact ⟨-k - 1, by rw [pow_succ]; linarith⟩

/-- Parity congruence between the total reduced Betti number and the reduced Euler characteristic:
for any precomplex `K` with finitely many faces, `\tilde{β}_{\mathrm{tot}}(K; 𝔽) ≡ \tilde{χ}(K)
\pmod{2}`. -/
theorem intCast_totalReducedBetti_modEq_reducedEulerChar {K : PreAbstractSimplicialComplex ι}
    (𝔽 : Type v) [DivisionRing 𝔽] (hfin : K.faces.Finite) :
    (K.totalReducedBetti 𝔽 : ℤ) ≡ K.reducedEulerChar [ZMOD 2] := by
  let d := hfin.toFinset.sup Finset.card
  have hd : ∀ σ ∈ K, σ.card ≤ d := fun σ hσ ↦
    Finset.le_sup (f := Finset.card) (hfin.mem_toFinset.mpr hσ)
  rw [Int.modEq_iff_dvd, totalReducedBetti_eq_add_sum 𝔽 hd,
    reducedEulerChar_eq_sum_reducedBettiNumber 𝔽 hfin hd, Nat.cast_add, Nat.cast_sum]
  have hsub :
      (∑ n ∈ Finset.range d, (-1 : ℤ) ^ n * (K.reducedBettiNumber 𝔽 n : ℤ)) -
        (∑ n ∈ Finset.range d, (K.reducedBettiNumber 𝔽 n : ℤ)) =
      ∑ n ∈ Finset.range d, ((-1 : ℤ) ^ n - 1) * (K.reducedBettiNumber 𝔽 n : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiff :
      -(K.reducedBettiMinusOne : ℤ) +
          (∑ n ∈ Finset.range d, (-1 : ℤ) ^ n * (K.reducedBettiNumber 𝔽 n : ℤ)) -
        ((K.reducedBettiMinusOne : ℤ) + ∑ n ∈ Finset.range d, (K.reducedBettiNumber 𝔽 n : ℤ)) =
      2 * (-(K.reducedBettiMinusOne : ℤ)) +
        ∑ n ∈ Finset.range d, ((-1 : ℤ) ^ n - 1) * (K.reducedBettiNumber 𝔽 n : ℤ) := by
    linarith [hsub]
  rw [hdiff]
  exact dvd_add (dvd_mul_right 2 _)
    (Finset.dvd_sum fun n _ ↦ dvd_mul_of_dvd_left (two_dvd_neg_one_pow_sub_one n) _)

/-- `\tilde{β}_{\mathrm{tot}}(K; 𝔽)` is even if and only if `\tilde{χ}(K)` is even. -/
theorem even_totalReducedBetti_iff {K : PreAbstractSimplicialComplex ι}
    (𝔽 : Type v) [DivisionRing 𝔽] (hfin : K.faces.Finite) :
    Even (K.totalReducedBetti 𝔽) ↔ Even K.reducedEulerChar := by
  have hmod : (K.totalReducedBetti 𝔽 : ℤ) % 2 = K.reducedEulerChar % 2 :=
    intCast_totalReducedBetti_modEq_reducedEulerChar 𝔽 hfin
  rw [← Int.even_natCast, Int.even_iff, Int.even_iff, hmod]

end ReducedEulerPoincare

/-! ### 3. Single-vertex and combinatorial `0`-sphere evaluations -/

section PointAndZeroSphereRestrict

variable {ι : Type u}

/-- The single-vertex precomplex `point v` has `\tilde{β}_{-1}(point v) = 0`. -/
@[simp, grind =]
theorem reducedBettiMinusOne_point (v : ι) : (point v).reducedBettiMinusOne = 0 :=
  reducedBettiMinusOne_of_ne_bot (point_ne_bot v)

/-- A vertex restriction `K.induceOn S` is `⊥` if and only if `K.vertices` is disjoint from `S`. -/
@[simp, grind =]
theorem restrict_eq_bot_iff {K : PreAbstractSimplicialComplex ι} {S : Set ι} :
    K.induceOn S = ⊥ ↔ Disjoint K.vertices S := by
  constructor
  · intro hbot
    rw [Set.disjoint_left]
    intro v hvK hvS
    have hsub : (({v} : Finset ι) : Set ι) ⊆ S :=
      Finset.coe_singleton v ▸ Set.singleton_subset_iff.mpr hvS
    have hmem : ({v} : Finset ι) ∈ K.induceOn S := mem_induceOn_iff.mpr ⟨mem_vertices.mp hvK, hsub⟩
    rw [hbot] at hmem; exact hmem
  · intro hdisj
    refine SetLike.ext fun _ ↦ ⟨fun hσ ↦ ?_, False.elim⟩
    obtain ⟨hσK, hσS⟩ := mem_induceOn_iff.mp hσ
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσK).1
    exact Set.disjoint_left.mp hdisj (mem_vertices.mpr (singleton_mem_of_mem hσK hv))
      (hσS (Finset.mem_coe.mpr hv))

/-- Degree-`(-1)` reduced Betti number of any induced subcomplex `K.induceOn S`. -/
theorem reducedBettiMinusOne_restrict (K : PreAbstractSimplicialComplex ι) (S : Set ι) :
    (K.induceOn S).reducedBettiMinusOne = if Disjoint K.vertices S then 1 else 0 := by
  rw [reducedBettiMinusOne_def, restrict_eq_bot_iff]

/-- If `K.vertices ⊆ S`, then `K.induceOn S = K`. -/
theorem restrict_eq_self_of_vertices_subset {K : PreAbstractSimplicialComplex ι} {S : Set ι}
    (h : K.vertices ⊆ S) : K.induceOn S = K :=
  SetLike.ext fun _ ↦
    ⟨fun hσ ↦ (mem_induceOn_iff.mp hσ).1,
     fun hσ ↦ mem_induceOn_iff.mpr
       ⟨hσ, fun _ hv ↦ h (mem_vertices.mpr (singleton_mem_of_mem hσ (Finset.mem_coe.mp hv)))⟩⟩

section DecidableZeroSphere

variable [DecidableEq ι]

/-- Restricting the `0`-sphere `simplexBoundary {a, b}` (`a ≠ b`) to `S` gives `⊥` when
`a ∉ S` and `b ∉ S`. -/
theorem restrict_simplexBoundary_pair_eq_bot {a b : ι} (hab : a ≠ b) {S : Set ι}
    (ha : a ∉ S) (hb : b ∉ S) :
    (simplexBoundary {a, b}).induceOn S = ⊥ := by
  refine SetLike.ext fun σ ↦ ⟨fun hσ ↦ ?_, False.elim⟩
  obtain ⟨hσB, hσS⟩ := mem_induceOn_iff.mp hσ
  have hmem : σ ∈ (simplexBoundary {a, b}).faces := hσB
  rw [faces_simplexBoundary_pair hab] at hmem
  rcases hmem with rfl | rfl
  · exact ha (hσS (by simp))
  · exact hb (hσS (by simp))

/-- Restricting `simplexBoundary {a, b}` (`a ≠ b`) to `S` gives `point a` when `a ∈ S` and
`b ∉ S`. -/
theorem restrict_simplexBoundary_pair_eq_point_left {a b : ι} (hab : a ≠ b) {S : Set ι}
    (ha : a ∈ S) (hb : b ∉ S) :
    (simplexBoundary {a, b}).induceOn S = point a := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_induceOn_iff, mem_point]
  refine ⟨fun ⟨hσB, hσS⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hmem : σ ∈ (simplexBoundary {a, b}).faces := hσB
    rw [faces_simplexBoundary_pair hab] at hmem
    rcases hmem with rfl | h2
    · rfl
    · rw [Set.mem_singleton_iff] at h2; subst h2
      exact False.elim (hb (hσS (by simp)))
  · subst h
    have hmem : ({a} : Finset ι) ∈ (simplexBoundary {a, b}).faces := by
      rw [faces_simplexBoundary_pair hab]; simp
    exact ⟨hmem, Finset.coe_singleton a ▸ Set.singleton_subset_iff.mpr ha⟩

/-- Restricting `simplexBoundary {a, b}` (`a ≠ b`) to `S` gives `point b` when `a ∉ S` and
`b ∈ S`. -/
theorem restrict_simplexBoundary_pair_eq_point_right {a b : ι} (hab : a ≠ b) {S : Set ι}
    (ha : a ∉ S) (hb : b ∈ S) :
    (simplexBoundary {a, b}).induceOn S = point b := by
  rw [Finset.pair_comm]
  exact restrict_simplexBoundary_pair_eq_point_left hab.symm hb ha

/-- Restricting `simplexBoundary {a, b}` to `S` leaves it unchanged when `a ∈ S` and `b ∈ S`. -/
theorem restrict_simplexBoundary_pair_eq_self {a b : ι} {S : Set ι} (ha : a ∈ S) (hb : b ∈ S) :
    (simplexBoundary {a, b}).induceOn S = simplexBoundary {a, b} := by
  refine restrict_eq_self_of_vertices_subset fun _ hv ↦ ?_
  rcases Finset.mem_insert.mp (singleton_mem_simplexBoundary.mp (mem_vertices.mp hv)).1 with
    rfl | hvb
  · exact ha
  · exact Finset.mem_singleton.mp hvb ▸ hb

end DecidableZeroSphere

end PointAndZeroSphereRestrict

section PointAndZeroSphereBetti

variable {ι : Type u} [LinearOrder ι]

/-- Every nonnegative reduced Betti number of `point v` vanishes. -/
@[simp, grind =]
theorem reducedBettiNumber_point (v : ι) (𝔽 : Type v) [DivisionRing 𝔽] (n : ℕ) :
    (point v).reducedBettiNumber 𝔽 n = 0 := by
  have hd : ∀ σ ∈ point v, σ.card ≤ 1 := fun σ hσ ↦ by
    rw [mem_point.mp hσ, Finset.card_singleton]
  cases n with
  | zero =>
    have hfin : (point v).faces.Finite := (Set.finite_singleton {v}).subset fun _ ↦ mem_point.mp
    have hep := reducedEulerChar_eq_sum_reducedBettiNumber 𝔽 hfin hd
    rw [reducedEulerChar_point, reducedBettiMinusOne_point, Finset.sum_range_one] at hep
    omega
  | succ m => exact reducedBettiNumber_eq_zero_of_bound 𝔽 hd (Nat.le_add_left 1 m)

/-- The single-vertex precomplex `point v` has total reduced Betti number `0`. -/
@[simp, grind =]
theorem totalReducedBetti_point (v : ι) (𝔽 : Type v) [DivisionRing 𝔽] :
    (point v).totalReducedBetti 𝔽 = 0 := by
  rw [totalReducedBetti_def, reducedBettiMinusOne_point]
  simp only [reducedBettiNumber_point, finsum_zero, add_zero]

/-- The single-vertex simplex `simplex {v}` has total reduced Betti number `0`. -/
theorem totalReducedBetti_simplex_singleton (v : ι) (𝔽 : Type v) [DivisionRing 𝔽] :
    (simplex {v}).totalReducedBetti 𝔽 = 0 := by
  rw [simplex_singleton, totalReducedBetti_point]

private theorem simplexBoundary_pair_ne_bot {a b : ι} (hab : a ≠ b) :
    simplexBoundary {a, b} ≠ ⊥ := fun h ↦ by
  have ha : ({a} : Finset ι) ∈ (simplexBoundary {a, b}).faces := by
    rw [faces_simplexBoundary_pair hab]; simp
  have ha' : ({a} : Finset ι) ∈ simplexBoundary {a, b} := ha
  rw [h] at ha'; exact ha'

private theorem card_le_one_of_mem_simplexBoundary_pair {a b : ι} (hab : a ≠ b)
    {σ : Finset ι} (hσ : σ ∈ simplexBoundary {a, b}) : σ.card ≤ 1 := by
  have hlt := Finset.card_lt_card (mem_simplexBoundary.mp hσ).2
  rw [Finset.card_pair hab] at hlt; omega

private theorem eulerChar_simplexBoundary_pair {a b : ι} (hab : a ≠ b) :
    (simplexBoundary {a, b}).eulerChar = 2 := by
  have hfin : (simplexBoundary {a, b}).faces.Finite := finite_faces_simplexBoundary {a, b}
  have hto : hfin.toFinset = {{a}, {b}} := Finset.ext fun σ ↦ by
    rw [Set.Finite.mem_toFinset, faces_simplexBoundary_pair hab]; simp
  rw [eulerChar_eq_sum_toFinset hfin, hto,
    Finset.sum_pair (fun h ↦ hab (Finset.singleton_injective h)),
    Finset.card_singleton, Finset.card_singleton]
  norm_num

/-- For `a ≠ b`, the `0`-sphere `simplexBoundary {a, b}` has `\tilde{β}_0 = 1`. -/
theorem reducedBettiNumber_simplexBoundary_pair_zero {a b : ι} (hab : a ≠ b)
    (𝔽 : Type v) [DivisionRing 𝔽] :
    (simplexBoundary {a, b}).reducedBettiNumber 𝔽 0 = 1 := by
  have hep := reducedEulerChar_eq_sum_reducedBettiNumber 𝔽
    (finite_faces_simplexBoundary {a, b}) (fun _ ↦ card_le_one_of_mem_simplexBoundary_pair hab)
  rw [reducedEulerChar_def, eulerChar_simplexBoundary_pair hab,
    reducedBettiMinusOne_of_ne_bot (simplexBoundary_pair_ne_bot hab), Finset.sum_range_one] at hep
  omega

/-- For `a ≠ b`, `activeComplex (simplexBoundary {a, b})` has `β_0 = 2`. -/
theorem bettiNumber_activeComplex_simplexBoundary_pair_zero {a b : ι} (hab : a ≠ b)
    (𝔽 : Type v) [DivisionRing 𝔽] :
    (activeComplex (simplexBoundary {a, b})).bettiNumber 𝔽 0 = 2 := by
  have h0 := reducedBettiNumber_simplexBoundary_pair_zero hab 𝔽
  rw [reducedBettiNumber_zero, ite_eq_right (simplexBoundary_pair_ne_bot hab)] at h0
  omega

/-- For `a ≠ b` and `n : ℕ`, `simplexBoundary {a, b}` has `\tilde{β}_{n + 1} = 0`. -/
theorem reducedBettiNumber_simplexBoundary_pair_succ {a b : ι} (hab : a ≠ b)
    (𝔽 : Type v) [DivisionRing 𝔽] (n : ℕ) :
    (simplexBoundary {a, b}).reducedBettiNumber 𝔽 (n + 1) = 0 :=
  reducedBettiNumber_eq_zero_of_bound 𝔽
    (fun _ ↦ card_le_one_of_mem_simplexBoundary_pair hab) (Nat.le_add_left 1 n)

/-- For `a ≠ b`, the `0`-sphere `simplexBoundary {a, b}` has total reduced Betti number `1`. -/
theorem totalReducedBetti_simplexBoundary_pair {a b : ι} (hab : a ≠ b)
    (𝔽 : Type v) [DivisionRing 𝔽] :
    (simplexBoundary {a, b}).totalReducedBetti 𝔽 = 1 := by
  rw [totalReducedBetti_eq_add_sum 𝔽 (fun _ ↦ card_le_one_of_mem_simplexBoundary_pair hab),
    reducedBettiMinusOne_of_ne_bot (simplexBoundary_pair_ne_bot hab), Finset.sum_range_one,
    reducedBettiNumber_simplexBoundary_pair_zero hab 𝔽, zero_add]

/-- Exact total reduced Betti number of any induced subcomplex of the `0`-sphere
`simplexBoundary {a, b}` (`a ≠ b`): equal to `1` if `a ∈ S ↔ b ∈ S` and `0` otherwise. -/
theorem totalReducedBetti_restrict_simplexBoundary_pair {a b : ι} (hab : a ≠ b)
    (𝔽 : Type v) [DivisionRing 𝔽] (S : Set ι) :
    ((simplexBoundary {a, b}).induceOn S).totalReducedBetti 𝔽 =
      if (a ∈ S ↔ b ∈ S) then 1 else 0 := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · rw [restrict_simplexBoundary_pair_eq_self ha hb, totalReducedBetti_simplexBoundary_pair hab 𝔽,
      ite_eq_left ⟨fun _ ↦ hb, fun _ ↦ ha⟩]
  · rw [restrict_simplexBoundary_pair_eq_point_left hab ha hb, totalReducedBetti_point,
      ite_eq_right (fun h ↦ hb (h.mp ha))]
  · rw [restrict_simplexBoundary_pair_eq_point_right hab ha hb, totalReducedBetti_point,
      ite_eq_right (fun h ↦ ha (h.mpr hb))]
  · rw [restrict_simplexBoundary_pair_eq_bot hab ha hb, totalReducedBetti_bot,
      ite_eq_left ⟨fun h ↦ False.elim (ha h), fun h ↦ False.elim (hb h)⟩]

/-- Characterization of nonzero total reduced Betti number on induced subcomplexes of the
`0`-sphere `simplexBoundary {a, b}` (`a ≠ b`). -/
theorem totalReducedBetti_restrict_simplexBoundary_pair_ne_zero_iff {a b : ι} (hab : a ≠ b)
    (𝔽 : Type v) [DivisionRing 𝔽] (S : Set ι) :
    ((simplexBoundary {a, b}).induceOn S).totalReducedBetti 𝔽 ≠ 0 ↔ (a ∈ S ↔ b ∈ S) := by
  rw [totalReducedBetti_restrict_simplexBoundary_pair hab 𝔽 S]
  split_ifs with h <;> simp [h]

end PointAndZeroSphereBetti

/-! ### 4. `1`-dimensional link cycle evaluations and cyclic sign-transition formula -/

section LinkCycleBetti

variable {ι : Type u}

private theorem finite_faces_of_isLinkCycle {L : PreAbstractSimplicialComplex ι}
    (hL : L.IsLinkCycle) : L.faces.Finite := by
  classical
  have hfinV : L.vertices.Finite := (isLinkCycle_iff.mp hL).1
  exact (hfinV.toFinset.powerset.finite_toSet).subset fun _ hσ ↦
    Finset.mem_coe.mpr <| Finset.mem_powerset.mpr fun _ hv ↦
      hfinV.mem_toFinset.mpr (mem_vertices.mpr (singleton_mem_of_mem hσ hv))

private theorem card_le_two_of_mem_isLinkCycle {L : PreAbstractSimplicialComplex ι}
    (hL : L.IsLinkCycle) {σ : Finset ι} (hσ : σ ∈ L) : σ.card ≤ 2 := by
  obtain ⟨τ, _, hστ, hcard⟩ := isPure_iff.mp (isLinkCycle_iff.mp hL).2.1 σ hσ
  have hle := Finset.card_le_card hστ
  omega

private theorem cycNext_ne_self {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    cycNext (by omega : 0 < k) i ≠ i := fun h ↦ by
  have hv := congrArg Fin.val h
  simp only [cycNext_val] at hv
  by_cases hlast : i.val + 1 = k
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < k)] at hv; omega

private theorem cycNext_ne_cycPrev_of_three_le {k : ℕ} (hk : 3 ≤ k) (j : Fin k) :
    cycNext (by omega : 0 < k) j ≠ cycPrev (by omega : 0 < k) j := fun heq ↦ by
  have hv := congrArg Fin.val heq
  simp only [cycNext_val, cycPrev_val] at hv
  by_cases h0 : j.val = 0
  · rw [h0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega : 1 < k),
      Nat.mod_eq_of_lt (by omega : k - 1 < k)] at hv; omega
  · by_cases h1 : j.val + 1 = k
    · rw [h1, Nat.mod_self, show j.val + k - 1 = (j.val - 1) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : j.val - 1 < k)] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < k),
        show j.val + k - 1 = (j.val - 1) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : j.val - 1 < k)] at hv; omega

private theorem cycEdge_inj {k : ℕ} [DecidableEq ι] (hk : 3 ≤ k) {c : Fin k → ι}
    (hc_inj : Function.Injective c) :
    Function.Injective (fun i : Fin k ↦ ({c i, c (cycNext (by omega) i)} : Finset ι)) := by
  have hm0 : 0 < k := by omega
  intro i j hij
  dsimp only at hij
  have hmem : c i ∈ ({c j, c (cycNext hm0 j)} : Finset ι) := by
    rw [← hij]; exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hmem with hij' | hinext
  · exact hc_inj hij'
  · have hi_eq : i = cycNext hm0 j := hc_inj (Finset.mem_singleton.mp hinext)
    have hmem2 : c (cycNext hm0 i) ∈ ({c j, c (cycNext hm0 j)} : Finset ι) := by
      rw [← hij]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hmem2 with hnextj | hnextnext
    · have hprev : cycPrev hm0 j = i := by rw [← hc_inj hnextj, cycPrev_cycNext]
      exact False.elim (cycNext_ne_cycPrev_of_three_le hk j (hi_eq.symm.trans hprev.symm))
    · exact False.elim (cycNext_ne_self (by omega) i
        ((hc_inj (Finset.mem_singleton.mp hnextnext)).trans hi_eq.symm))

private theorem mem_edges_iff_exists_cycEdge [DecidableEq ι] {L : PreAbstractSimplicialComplex ι}
    {k : ℕ} (hk : 3 ≤ k) {c : Fin k → ι} (hc_inj : Function.Injective c)
    (hverts : L.vertices = Set.range c)
    (hadj : ∀ i j : Fin k, L.oneSkeleton.Adj (c i) (c j) ↔ cycAdj k i j) {σ : Finset ι} :
    (σ ∈ L ∧ σ.card = 2) ↔ ∃ i : Fin k, σ = {c i, c (cycNext (by omega) i)} := by
  have hm0 : 0 < k := by omega
  constructor
  · rintro ⟨hσ, hc⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hc
    have hu : u ∈ Set.range c :=
      hverts ▸ mem_vertices.mpr (singleton_mem_of_mem hσ (Finset.mem_insert_self u {v}))
    have hv : v ∈ Set.range c :=
      hverts ▸ mem_vertices.mpr
        (singleton_mem_of_mem hσ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    rcases (cycAdj_iff_eq_next_or_prev hm0 a b).mp ((hadj a b).mp (oneSkeleton_adj.mpr ⟨huv, hσ⟩))
      with rfl | rfl
    · exact ⟨a, rfl⟩
    · exact ⟨cycPrev hm0 a, by rw [cycNext_cycPrev, Finset.pair_comm]⟩
  · rintro ⟨i, rfl⟩
    have hadj_i : L.oneSkeleton.Adj (c i) (c (cycNext hm0 i)) :=
      (hadj i _).mpr ((cycAdj_iff_eq_next_or_prev hm0 i _).mpr (Or.inl rfl))
    exact ⟨(oneSkeleton_adj.mp hadj_i).2,
      Finset.card_pair (hc_inj.ne (cycNext_ne_self (by omega) i).symm)⟩

private theorem faceCount_restrict_zero_of_cyclic_enum {L : PreAbstractSimplicialComplex ι}
    {k : ℕ} {c : Fin k → ι} (hc_inj : Function.Injective c) (hverts : L.vertices = Set.range c)
    (P : ι → Prop) [DecidablePred P] :
    (L.induceOn {w | P w}).faceCount 0 = (Finset.univ.filter fun i : Fin k ↦ P (c i)).card := by
  classical
  let F := (Finset.univ.filter fun i : Fin k ↦ P (c i)).image fun i ↦ ({c i} : Finset ι)
  have heq : {σ : Finset ι | σ ∈ L.induceOn {w | P w} ∧ σ.card = 1} = (F : Set (Finset ι)) := by
    ext σ
    simp only [Set.mem_ofPred_eq, mem_induceOn_iff, Finset.mem_coe, F, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨hσL, hσP⟩, hc⟩ ↦ ?_, fun ⟨i, hPi, hEq⟩ ↦ ?_⟩
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
      have hvR : v ∈ Set.range c := hverts ▸ mem_vertices.mpr hσL
      obtain ⟨i, rfl⟩ := hvR
      exact ⟨i, hσP (Finset.mem_coe.mpr (Finset.mem_singleton_self _)), rfl⟩
    · subst hEq
      exact ⟨⟨mem_vertices.mp (hverts ▸ Set.mem_range_self i),
        Finset.coe_singleton (c i) ▸ Set.singleton_subset_iff.mpr hPi⟩, Finset.card_singleton _⟩
  rw [faceCount_def, heq, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (fun _ _ h ↦ hc_inj (Finset.singleton_injective h))]

private theorem faceCount_restrict_one_of_cyclic_enum
    {L : PreAbstractSimplicialComplex ι} {k : ℕ} (hk : 3 ≤ k)
    {c : Fin k → ι} (hc_inj : Function.Injective c) (hverts : L.vertices = Set.range c)
    (hadj : ∀ i j : Fin k, L.oneSkeleton.Adj (c i) (c j) ↔ cycAdj k i j)
    (P : ι → Prop) [DecidablePred P] :
    (L.induceOn {w | P w}).faceCount 1 =
      (Finset.univ.filter fun i : Fin k ↦ P (c i) ∧ P (c (cycNext (by omega) i))).card := by
  classical
  let F := (Finset.univ.filter fun i : Fin k ↦ P (c i) ∧ P (c (cycNext (by omega) i))).image
    fun i ↦ ({c i, c (cycNext (by omega) i)} : Finset ι)
  have heq : {σ : Finset ι | σ ∈ L.induceOn {w | P w} ∧ σ.card = 2} = (F : Set (Finset ι)) := by
    ext σ
    simp only [Set.mem_ofPred_eq, mem_induceOn_iff, Finset.mem_coe, F, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨hσL, hσP⟩, hc⟩ ↦ ?_, fun ⟨i, ⟨hP1, hP2⟩, hEq⟩ ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := (mem_edges_iff_exists_cycEdge hk hc_inj hverts hadj).mp ⟨hσL, hc⟩
      exact ⟨i, ⟨hσP (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)),
        hσP (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩, rfl⟩
    · subst hEq
      obtain ⟨hmemL, hcard⟩ := (mem_edges_iff_exists_cycEdge hk hc_inj hverts hadj).mpr ⟨i, rfl⟩
      refine ⟨⟨hmemL, fun x hx ↦ ?_⟩, hcard⟩
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx2
      · exact hP1
      · exact Finset.mem_singleton.mp hx2 ▸ hP2
  rw [faceCount_def, heq, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (cycEdge_inj hk hc_inj)]

section LinearOrderLinkCycle

variable [LinearOrder ι]

/-- Every induced subcomplex `L.induceOn S` of a `1`-dimensional link cycle `L` has
`\tilde{β}_n(L.induceOn S; 𝔽) = 0` for `2 ≤ n`. -/
theorem IsLinkCycle.reducedBettiNumber_restrict_of_two_le {L : PreAbstractSimplicialComplex ι}
    (hL : L.IsLinkCycle) (𝔽 : Type v) [DivisionRing 𝔽] (S : Set ι) {n : ℕ} (hn : 2 ≤ n) :
    (L.induceOn S).reducedBettiNumber 𝔽 n = 0 :=
  reducedBettiNumber_eq_zero_of_bound 𝔽
    (fun _ hσ ↦ card_le_two_of_mem_isLinkCycle hL (induceOn_le L S hσ)) hn

/-- Three-term expansion of `\tilde{β}_{\mathrm{tot}}(L.induceOn S; 𝔽)` for any link cycle `L`
and subset `S`. -/
theorem IsLinkCycle.totalReducedBetti_restrict_eq {L : PreAbstractSimplicialComplex ι}
    (hL : L.IsLinkCycle) (𝔽 : Type v) [DivisionRing 𝔽] (S : Set ι) :
    (L.induceOn S).totalReducedBetti 𝔽 =
      (L.induceOn S).reducedBettiMinusOne +
        (L.induceOn S).reducedBettiNumber 𝔽 0 +
        (L.induceOn S).reducedBettiNumber 𝔽 1 := by
  rw [totalReducedBetti_eq_add_sum 𝔽
      (d := 2) (fun _ hσ ↦ card_le_two_of_mem_isLinkCycle hL (induceOn_le L S hσ)),
    Finset.sum_range_succ, Finset.sum_range_one]
  omega

/-- For any link cycle `L` and vertex subset `S`, `\tilde{β}_1(L.induceOn S; 𝔽)` equals `1` if
`L.vertices ⊆ S` and `0` otherwise. -/
theorem IsLinkCycle.reducedBettiNumber_restrict_one {L : PreAbstractSimplicialComplex ι}
    (hL : L.IsLinkCycle) (𝔽 : Type v) [DivisionRing 𝔽] (S : Set ι) :
    (L.induceOn S).reducedBettiNumber 𝔽 1 = if L.vertices ⊆ S then 1 else 0 := by
  obtain ⟨_, _, hne_bot, hconn, _⟩ := isLinkCycle_iff.mp hL
  by_cases hsub : L.vertices ⊆ S
  · rw [ite_eq_left hsub, restrict_eq_self_of_vertices_subset hsub]
    obtain ⟨c, hc_inj, hverts, hadj⟩ := hL.exists_cyclic_enum
    have hk : 3 ≤ L.vertices.ncard := hL.three_le_ncard_vertices
    have hfin : L.faces.Finite := finite_faces_of_isLinkCycle hL
    have hd2 : ∀ σ ∈ L, σ.card ≤ 2 := fun _ hσ ↦ card_le_two_of_mem_isLinkCycle hL hσ
    have huniv : L = L.induceOn {w : ι | True} := (induceOn_univ L).symm
    have hf0 : L.faceCount 0 = L.vertices.ncard := by
      have h0 := faceCount_restrict_zero_of_cyclic_enum hc_inj hverts (fun _ ↦ True)
      rw [← huniv] at h0
      simpa using h0
    have hf1 : L.faceCount 1 = L.vertices.ncard := by
      have h1 := faceCount_restrict_one_of_cyclic_enum hk hc_inj hverts hadj (fun _ ↦ True)
      rw [← huniv] at h1
      simpa using h1
    have hchi : L.eulerChar = 0 := by
      rw [eulerChar_eq_sum_faceCount hfin hd2, Finset.sum_range_succ, Finset.sum_range_one,
        hf0, hf1]; ring
    have hb0 : L.reducedBettiNumber 𝔽 0 = 0 := by
      rw [reducedBettiNumber_zero, ite_eq_right hne_bot,
        bettiNumber_activeComplex_zero_eq_one_of_reachable 𝔽 hne_bot hconn]
    have hep := reducedEulerChar_eq_sum_reducedBettiNumber 𝔽 hfin hd2
    rw [reducedEulerChar_def, hchi, reducedBettiMinusOne_of_ne_bot hne_bot,
      Finset.sum_range_succ, Finset.sum_range_one, hb0] at hep
    omega
  · rw [ite_eq_right hsub, reducedBettiNumber_succ]
    obtain ⟨b, hbV, hbS⟩ := Set.not_subset.mp hsub
    obtain ⟨c, hc_inj, hverts, hadj, hc0⟩ := hL.exists_cyclic_enum_at hbV
    let k := L.vertices.ncard
    have hk : 3 ≤ k := hL.three_le_ncard_vertices
    have hm0 : 0 < k := by omega
    let A := activeComplex (L.induceOn S)
    have hAfin : A.faces.Finite :=
      finite_faces_activeComplex_iff.mpr ((finite_faces_of_isLinkCycle hL).subset (induceOn_le L S))
    have : Finite (AbstractSimplicialComplex.RealizationCell A 1) :=
      A.finite_realizationCell_of_finite hAfin
    let _ := Fintype.ofFinite (AbstractSimplicialComplex.RealizationCell A 1)
    let emb := Function.Embedding.subtype fun v : ι ↦ ({v} : Finset ι) ∈ L.induceOn S
    have hker : LinearMap.ker (A.orderedOutBoundary 𝔽 1) = ⊥ := by
      rw [eq_bot_iff]; intro z hz
      have hz' : TauCeti.OrderedSimplicialChain.boundary (K := A) 𝔽 0 z = 0 :=
        LinearMap.mem_ker.mp hz
      have hunroll : ∀ (r : ℕ) (hr : r < k) (e : AbstractSimplicialComplex.RealizationCell A 1),
          e.1.1.map emb = {c ⟨r, hr⟩, c (cycNext hm0 ⟨r, hr⟩)} → z e = 0 := by
        intro r; induction r with
        | zero =>
          intro hr e he
          have hc0S : c ⟨0, hm0⟩ ∈ S :=
            (mem_induceOn_iff.mp (mem_activeComplex_iff.mp e.1.2)).2
              (Finset.mem_coe.mpr (he ▸ Finset.mem_insert_self _ _))
          exact False.elim (hbS (hc0 ▸ hc0S))
        | succ r ih =>
          intro hr1 e he
          obtain ⟨v, hv_e, hval⟩ :=
            Finset.mem_map.mp (he ▸ Finset.mem_insert_self (c ⟨r + 1, hr1⟩) _)
          let vCell := AbstractSimplicialComplex.RealizationCell.vertex A v
          have hz_sum : z = ∑ e' : AbstractSimplicialComplex.RealizationCell A 1,
              Finsupp.single e' (z e') := by ext d; simp
          have hval_bd : (TauCeti.OrderedSimplicialChain.boundary (K := A) 𝔽 0 z) vCell = 0 := by
            rw [hz']; rfl
          rw [hz_sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single e] at hval_bd
          · rw [TauCeti.OrderedSimplicialChain.boundary_single] at hval_bd
            obtain ⟨j₀, hj₀⟩ := (e.exists_face_eq_iff_subset vCell).mpr
              (by simpa [vCell] using hv_e)
            rw [← hj₀, Finsupp.finsetSum_apply, Finset.sum_eq_single j₀] at hval_bd
            · simp only [Finsupp.smul_apply, Finsupp.single_eq_same] at hval_bd
              have hunit : ((-1 : 𝔽) ^ (j₀ : ℕ)) * ((-1 : 𝔽) ^ (j₀ : ℕ) • z e) = 0 := by
                rw [hval_bd, mul_zero]
              rwa [smul_eq_mul, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
                one_pow, one_mul] at hunit
            · exact fun j _ hjj₀ ↦ by simp [show e.face j ≠ e.face j₀ from
                fun h ↦ hjj₀ (e.face_injective h)]
            · simp
          · intro e' _ he'e
            by_cases hve' : v ∈ e'.1.1
            · obtain ⟨j, hj⟩ := (mem_edges_iff_exists_cycEdge hk hc_inj hverts hadj).mp
                ⟨(mem_induceOn_iff.mp (mem_activeComplex_iff.mp e'.1.2)).1,
                  (Finset.card_map emb).trans e'.2⟩
              have hcmem : c ⟨r + 1, hr1⟩ ∈ ({c j, c (cycNext hm0 j)} : Finset ι) := by
                rw [← hj, ← hval]; exact Finset.mem_map_of_mem emb hve'
              rcases Finset.mem_insert.mp hcmem with hj1 | hj2
              · exact False.elim <| he'e <| AbstractSimplicialComplex.RealizationCell.ext
                  (Finset.map_inj.mp (hj.trans (hc_inj hj1 ▸ he.symm)))
              · have hj_r : j = ⟨r, by omega⟩ := by
                  have hnext : ⟨r + 1, hr1⟩ = cycNext hm0 j :=
                    hc_inj (Finset.mem_singleton.mp hj2)
                  have hprev : j = cycPrev hm0 ⟨r + 1, hr1⟩ := by rw [hnext, cycPrev_cycNext]
                  rw [hprev]; apply Fin.ext; simp only [cycPrev_val]
                  rw [show r + 1 + k - 1 = r + k by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega : r < k)]
                rw [ih (by omega) e' (hj_r ▸ hj), Finsupp.single_zero, map_zero,
                  Finsupp.coe_zero, Pi.zero_apply]
            · rw [TauCeti.OrderedSimplicialChain.boundary_single, Finsupp.finsetSum_apply]
              have hv_in : v ∈ vCell.1.1 := by
                rw [AbstractSimplicialComplex.RealizationCell.vertex_val]
                exact Finset.mem_singleton_self v
              exact Finset.sum_eq_zero fun j _ ↦ by
                simp [show e'.face j ≠ vCell from fun hf ↦
                  hve' (e'.face_val_subset j (hf ▸ hv_in))]
          · simp
      ext e
      obtain ⟨i, hi⟩ := (mem_edges_iff_exists_cycEdge hk hc_inj hverts hadj).mp
        ⟨(mem_induceOn_iff.mp (mem_activeComplex_iff.mp e.1.2)).1,
          (Finset.card_map emb).trans e.2⟩
      exact hunroll i.val i.isLt e hi
    have : Subsingleton (LinearMap.ker (A.orderedOutBoundary 𝔽 1)) := by rw [hker]; infer_instance
    have : Subsingleton (A.SimplicialHomology 𝔽 1) := inferInstance
    rw [AbstractSimplicialComplex.bettiNumber_def]
    exact Module.finrank_zero_of_subsingleton

/-- Edelsbrunner–Harer cyclic sign-transition formula (`ℤ` form): for a `1`-dimensional link cycle
`L` with cyclic vertex enumeration `c : Fin k → ι` (`k ≥ 3`) and vertex function `φ : ι → ℝ`
nonzero on `L`, `\tilde{β}_{\mathrm{tot}}(L[\{φ < 0\}]; 𝔽) = |\beta_0^{\mathrm{trans}} - 1|`,
where `\beta_0^{\mathrm{trans}} = \#\{i \mid φ(c_i) < 0 ∧ 0 < φ(c_{i + 1})\}`. -/
theorem IsLinkCycle.intCast_totalReducedBetti_restrict_lt_zero_eq_abs
    {L : PreAbstractSimplicialComplex ι} (hL : L.IsLinkCycle)
    (𝔽 : Type v) [DivisionRing 𝔽] {k : ℕ} (hk : 3 ≤ k) {c : Fin k → ι}
    (hc_inj : Function.Injective c) (hverts : L.vertices = Set.range c)
    (hadj : ∀ i j : Fin k, L.oneSkeleton.Adj (c i) (c j) ↔ cycAdj k i j)
    {φ : ι → ℝ} (hφ : ∀ i : Fin k, φ (c i) ≠ 0) :
    ((L.induceOn {w | φ w < 0}).totalReducedBetti 𝔽 : ℤ) =
      |((Finset.univ.filter fun i : Fin k ↦
          φ (c i) < 0 ∧ 0 < φ (c (cycNext (by omega) i))).card : ℤ) - 1| := by
  obtain ⟨_, _, hne_bot_L, hconn_L, _⟩ := isLinkCycle_iff.mp hL
  let NegIdx : Finset (Fin k) := Finset.univ.filter fun i ↦ φ (c i) < 0
  let EdgeIdx : Finset (Fin k) :=
    Finset.univ.filter fun i ↦ φ (c i) < 0 ∧ φ (c (cycNext (by omega) i)) < 0
  let TransIdx : Finset (Fin k) :=
    Finset.univ.filter fun i ↦ φ (c i) < 0 ∧ 0 < φ (c (cycNext (by omega) i))
  change ((L.induceOn {w | φ w < 0}).totalReducedBetti 𝔽 : ℤ) = |(TransIdx.card : ℤ) - 1|
  rcases NegIdx.eq_empty_or_nonempty with hemp | hne
  · have hdisj : Disjoint L.vertices {w | φ w < 0} := Set.disjoint_left.mpr fun v hv hlt ↦ by
      have hvR : v ∈ Set.range c := hverts ▸ hv
      obtain ⟨i, rfl⟩ := hvR
      have hiN : i ∈ NegIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      rw [hemp] at hiN; exact Finset.notMem_empty i hiN
    have htr_emp : TransIdx = ∅ := Finset.eq_empty_of_forall_notMem fun i hi ↦ by
      have hiN : i ∈ NegIdx := Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
      rw [hemp] at hiN; exact Finset.notMem_empty i hiN
    rw [restrict_eq_bot_iff.mpr hdisj, totalReducedBetti_bot, htr_emp, Finset.card_empty]
    norm_num
  · by_cases huniv : NegIdx = Finset.univ
    · have hsub : L.vertices ⊆ {w | φ w < 0} := fun v hv ↦ by
        have hvR : v ∈ Set.range c := hverts ▸ hv
        obtain ⟨i, rfl⟩ := hvR
        have hiN : i ∈ NegIdx := by rw [huniv]; exact Finset.mem_univ i
        exact (Finset.mem_filter.mp hiN).2
      have htr_emp : TransIdx = ∅ := Finset.eq_empty_of_forall_notMem fun i hi ↦ by
        have hnN : cycNext (by omega) i ∈ NegIdx := by rw [huniv]; exact Finset.mem_univ _
        linarith [(Finset.mem_filter.mp hi).2.2, (Finset.mem_filter.mp hnN).2]
      have hb0 : L.reducedBettiNumber 𝔽 0 = 0 := by
        rw [reducedBettiNumber_zero, ite_eq_right hne_bot_L,
          bettiNumber_activeComplex_zero_eq_one_of_reachable 𝔽 hne_bot_L hconn_L]
      have hb1 : L.reducedBettiNumber 𝔽 1 = 1 := by
        have h1 := hL.reducedBettiNumber_restrict_one 𝔽 Set.univ
        rwa [induceOn_univ, ite_eq_left (Set.subset_univ _)] at h1
      rw [hL.totalReducedBetti_restrict_eq 𝔽, restrict_eq_self_of_vertices_subset hsub,
        reducedBettiMinusOne_of_ne_bot hne_bot_L, hb0, hb1, htr_emp, Finset.card_empty]
      norm_num
    · obtain ⟨i₁, hi₁⟩ := hne
      have hne_bot : L.induceOn {w | φ w < 0} ≠ ⊥ := by
        rw [Ne, restrict_eq_bot_iff, Set.not_disjoint_iff]
        exact ⟨c i₁, hverts ▸ Set.mem_range_self i₁, (Finset.mem_filter.mp hi₁).2⟩
      have hnot_sub : ¬ L.vertices ⊆ {w | φ w < 0} := fun hsub ↦ huniv <|
        Finset.eq_univ_iff_forall.mpr fun i ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsub (hverts ▸ Set.mem_range_self i)⟩
      let L' := L.induceOn {w | φ w < 0}
      have hfin' : L'.faces.Finite := (finite_faces_of_isLinkCycle hL).subset (induceOn_le L _)
      have hd2 : ∀ σ ∈ L', σ.card ≤ 2 := fun _ hσ ↦
        card_le_two_of_mem_isLinkCycle hL (induceOn_le L _ hσ)
      have hb1 : L'.reducedBettiNumber 𝔽 1 = 0 := by
        dsimp only [L']; rw [hL.reducedBettiNumber_restrict_one 𝔽, ite_eq_right hnot_sub]
      have htot : L'.totalReducedBetti 𝔽 = L'.reducedBettiNumber 𝔽 0 := by
        dsimp only [L']
        rw [hL.totalReducedBetti_restrict_eq 𝔽, reducedBettiMinusOne_of_ne_bot hne_bot]
        change 0 + L'.reducedBettiNumber 𝔽 0 + L'.reducedBettiNumber 𝔽 1 = _
        rw [hb1, zero_add, add_zero]
      have hep := reducedEulerChar_eq_sum_reducedBettiNumber 𝔽 hfin' hd2
      rw [reducedBettiMinusOne_of_ne_bot hne_bot, Finset.sum_range_succ, Finset.sum_range_one,
        hb1] at hep
      norm_num at hep
      have hchi : L'.reducedEulerChar = (L'.faceCount 0 : ℤ) - (L'.faceCount 1 : ℤ) - 1 := by
        rw [reducedEulerChar_def, eulerChar_eq_sum_faceCount hfin' hd2, Finset.sum_range_succ,
          Finset.sum_range_one]; ring
      have hf0 : L'.faceCount 0 = NegIdx.card :=
        faceCount_restrict_zero_of_cyclic_enum hc_inj hverts (fun w ↦ φ w < 0)
      have hf1 : L'.faceCount 1 = EdgeIdx.card :=
        faceCount_restrict_one_of_cyclic_enum hk hc_inj hverts hadj (fun w ↦ φ w < 0)
      have hdisj_ET : Disjoint EdgeIdx TransIdx := Finset.disjoint_left.mpr fun _ hiE hiT ↦ by
        linarith [(Finset.mem_filter.mp hiE).2.2, (Finset.mem_filter.mp hiT).2.2]
      have hunion_ET : EdgeIdx ∪ TransIdx = NegIdx := Finset.ext fun i ↦ by
        simp only [Finset.mem_union, EdgeIdx, TransIdx, NegIdx, Finset.mem_filter,
          Finset.mem_univ, true_and]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hiN ↦ ?_⟩
        exact (lt_or_gt_of_ne (hφ (cycNext (by omega) i))).imp (⟨hiN, ·⟩) (⟨hiN, ·⟩)
      have hcards : EdgeIdx.card + TransIdx.card = NegIdx.card := by
        rw [← Finset.card_union_of_disjoint hdisj_ET, hunion_ET]
      have hb0_eq : (L'.reducedBettiNumber 𝔽 0 : ℤ) = (TransIdx.card : ℤ) - 1 := by omega
      have hnonneg : 0 ≤ (TransIdx.card : ℤ) - 1 := hb0_eq ▸ Nat.cast_nonneg _
      change (L'.totalReducedBetti 𝔽 : ℤ) = _
      rw [htot, hb0_eq, abs_of_nonneg hnonneg]

/-- Edelsbrunner–Harer cyclic sign-transition formula (`ℕ` form). -/
theorem IsLinkCycle.totalReducedBetti_restrict_lt_zero_eq_natAbs
    {L : PreAbstractSimplicialComplex ι} (hL : L.IsLinkCycle)
    (𝔽 : Type v) [DivisionRing 𝔽] {k : ℕ} (hk : 3 ≤ k) {c : Fin k → ι}
    (hc_inj : Function.Injective c) (hverts : L.vertices = Set.range c)
    (hadj : ∀ i j : Fin k, L.oneSkeleton.Adj (c i) (c j) ↔ cycAdj k i j)
    {φ : ι → ℝ} (hφ : ∀ i : Fin k, φ (c i) ≠ 0) :
    (L.induceOn {w | φ w < 0}).totalReducedBetti 𝔽 =
      (((Finset.univ.filter fun i : Fin k ↦
          φ (c i) < 0 ∧ 0 < φ (c (cycNext (by omega) i))).card : ℤ) - 1).natAbs := by
  have habs := congrArg Int.natAbs
    (hL.intCast_totalReducedBetti_restrict_lt_zero_eq_abs 𝔽 hk hc_inj hverts hadj hφ)
  rwa [Int.natAbs_natCast, Int.natAbs_abs] at habs

/-- Single-arc vanishing: if `L.induceOn S` is a single proper nonempty connected component of a
link cycle `L` (`L.induceOn S ≠ ⊥`, `¬ L.vertices ⊆ S`, and `β_0 = 1`), then its total reduced
Betti number vanishes. -/
theorem IsLinkCycle.totalReducedBetti_restrict_eq_zero_of_bettiNumber_zero_eq_one
    {L : PreAbstractSimplicialComplex ι} (hL : L.IsLinkCycle)
    (𝔽 : Type v) [DivisionRing 𝔽] {S : Set ι}
    (hne : L.induceOn S ≠ ⊥) (hnsub : ¬ L.vertices ⊆ S)
    (hconn : (activeComplex (L.induceOn S)).bettiNumber 𝔽 0 = 1) :
    (L.induceOn S).totalReducedBetti 𝔽 = 0 := by
  rw [hL.totalReducedBetti_restrict_eq 𝔽 S, reducedBettiMinusOne_of_ne_bot hne,
    reducedBettiNumber_zero, ite_eq_right hne, hconn, hL.reducedBettiNumber_restrict_one 𝔽 S,
    ite_eq_right hnsub]

end LinearOrderLinkCycle

end LinkCycleBetti

/-! ### 5. Concrete benchmark witnesses on `Fin 2`, `Fin 4` (`C_4`), and `Fin 6` (`C_6`) -/

section BenchmarkWitnesses

private theorem cycNext_eq_mk {m : ℕ} (hm : 0 < m) (i : Fin m) :
    cycNext hm i = ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ :=
  Fin.ext (cycNext_val hm i)

/-- On `Fin 2`, the `0`-sphere `simplexBoundary {0, 1}` has total reduced Betti number `1` on
`{0, 1}` and `0` on `{0}`. -/
theorem exists_zeroSphere_restrict_witnesses_fin_two (𝔽 : Type v) [DivisionRing 𝔽] :
    ((simplexBoundary ({0, 1} : Finset (Fin 2))).induceOn {0, 1}).totalReducedBetti 𝔽 = 1 ∧
    ((simplexBoundary ({0, 1} : Finset (Fin 2))).induceOn {0}).totalReducedBetti 𝔽 = 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [totalReducedBetti_restrict_simplexBoundary_pair h01 𝔽,
    totalReducedBetti_restrict_simplexBoundary_pair h01 𝔽]
  simp

/-- The `4`-cycle precomplex `C_4` on `Fin 4` with edges `{0, 1}`, `{1, 2}`, `{2, 3}`, `{3, 0}`. -/
def fourCycle : PreAbstractSimplicialComplex (Fin 4) :=
  ofFacetFinset {{0, 1}, {1, 2}, {2, 3}, {3, 0}}

/-- Definitional equation for `PreAbstractSimplicialComplex.fourCycle`. -/
theorem fourCycle_def :
    fourCycle = ofFacetFinset ({{0, 1}, {1, 2}, {2, 3}, {3, 0}} : Finset (Finset (Fin 4))) :=
  rfl

private theorem vertices_fourCycle : fourCycle.vertices = Set.range (id : Fin 4 → Fin 4) := by
  ext v; rw [mem_vertices, fourCycle_def, mem_ofFacetFinset_iff]
  simp only [id_eq, Set.mem_range, exists_eq, iff_true, Finset.singleton_nonempty, true_and]
  fin_cases v
  · exact ⟨{0, 1}, by decide, by decide⟩
  · exact ⟨{1, 2}, by decide, by decide⟩
  · exact ⟨{2, 3}, by decide, by decide⟩
  · exact ⟨{3, 0}, by decide, by decide⟩

private theorem adj_fourCycle_iff (i j : Fin 4) :
    fourCycle.oneSkeleton.Adj i j ↔ cycAdj 4 i j := by
  rw [oneSkeleton_adj, fourCycle_def, mem_ofFacetFinset_iff, cycAdj_iff]
  fin_cases i <;> fin_cases j <;> decide

/-- `fourCycle` on `Fin 4` is a `1`-dimensional link cycle. -/
theorem isLinkCycle_fourCycle : fourCycle.IsLinkCycle :=
  isLinkCycle_of_cyclic_enum (m := 4) (by decide)
    (fourCycle_def ▸ isPure_ofFacetFinset (by decide))
    id Function.injective_id vertices_fourCycle adj_fourCycle_iff

/-- Alternating signs `(-1, 1, -1, 1)` on `fourCycle` yield `2` negative-to-positive transitions
and total reduced Betti number `|2 - 1| = 1`. -/
theorem totalReducedBetti_fourCycle_alternating (𝔽 : Type v) [DivisionRing 𝔽] :
    (fourCycle.induceOn {w : Fin 4 | (![(-1 : ℝ), 1, -1, 1] w) < 0}).totalReducedBetti 𝔽 = 1 := by
  let φ : Fin 4 → ℝ := ![(-1 : ℝ), 1, -1, 1]
  have hφ : ∀ i : Fin 4, φ i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [φ]
  rw [isLinkCycle_fourCycle.totalReducedBetti_restrict_lt_zero_eq_natAbs 𝔽 (by decide : 3 ≤ 4)
    Function.injective_id vertices_fourCycle adj_fourCycle_iff hφ]
  simp only [id_eq]
  have hfilt : (Finset.univ.filter fun i : Fin 4 ↦
      φ i < 0 ∧ 0 < φ (cycNext (by omega) i)) = {0, 2} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, cycNext_eq_mk]
    fin_cases i <;> norm_num [φ]
  rw [hfilt]; decide

/-- Single-arc signs `(-1, -1, 1, 1)` on `fourCycle` yield `1` negative-to-positive transition
and vanishing total reduced Betti number `|1 - 1| = 0`. -/
theorem totalReducedBetti_fourCycle_single_arc (𝔽 : Type v) [DivisionRing 𝔽] :
    (fourCycle.induceOn {w : Fin 4 | (![(-1 : ℝ), -1, 1, 1] w) < 0}).totalReducedBetti 𝔽 = 0 := by
  let φ : Fin 4 → ℝ := ![(-1 : ℝ), -1, 1, 1]
  have hφ : ∀ i : Fin 4, φ i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [φ]
  rw [isLinkCycle_fourCycle.totalReducedBetti_restrict_lt_zero_eq_natAbs 𝔽 (by decide : 3 ≤ 4)
    Function.injective_id vertices_fourCycle adj_fourCycle_iff hφ]
  simp only [id_eq]
  have hfilt : (Finset.univ.filter fun i : Fin 4 ↦
      φ i < 0 ∧ 0 < φ (cycNext (by omega) i)) = {1} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, cycNext_eq_mk]
    fin_cases i <;> norm_num [φ]
  rw [hfilt]; decide

/-- The `6`-cycle precomplex `C_6` on `Fin 6` with edges `{i, i + 1 mod 6}`. -/
def sixCycle : PreAbstractSimplicialComplex (Fin 6) :=
  ofFacetFinset {{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 0}}

/-- Definitional equation for `PreAbstractSimplicialComplex.sixCycle`. -/
theorem sixCycle_def :
    sixCycle =
      ofFacetFinset ({{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 0}} : Finset (Finset (Fin 6))) :=
  rfl

private theorem vertices_sixCycle : sixCycle.vertices = Set.range (id : Fin 6 → Fin 6) := by
  ext v; rw [mem_vertices, sixCycle_def, mem_ofFacetFinset_iff]
  simp only [id_eq, Set.mem_range, exists_eq, iff_true, Finset.singleton_nonempty, true_and]
  fin_cases v
  · exact ⟨{0, 1}, by decide, by decide⟩
  · exact ⟨{1, 2}, by decide, by decide⟩
  · exact ⟨{2, 3}, by decide, by decide⟩
  · exact ⟨{3, 4}, by decide, by decide⟩
  · exact ⟨{4, 5}, by decide, by decide⟩
  · exact ⟨{5, 0}, by decide, by decide⟩

private theorem adj_sixCycle_iff (i j : Fin 6) :
    sixCycle.oneSkeleton.Adj i j ↔ cycAdj 6 i j := by
  rw [oneSkeleton_adj, sixCycle_def, mem_ofFacetFinset_iff, cycAdj_iff]
  fin_cases i <;> fin_cases j <;> decide

/-- `sixCycle` on `Fin 6` is a `1`-dimensional link cycle. -/
theorem isLinkCycle_sixCycle : sixCycle.IsLinkCycle :=
  isLinkCycle_of_cyclic_enum (m := 6) (by decide)
    (sixCycle_def ▸ isPure_ofFacetFinset (by decide))
    id Function.injective_id vertices_sixCycle adj_sixCycle_iff

/-- Alternating signs `(-1, 1, -2, 2, -3, 3)` on `sixCycle` yield `3` negative-to-positive
transitions and multiplicity `|3 - 1| = 2`. -/
theorem totalReducedBetti_sixCycle_alternating (𝔽 : Type v) [DivisionRing 𝔽] :
    (sixCycle.induceOn
      {w : Fin 6 | (![(-1 : ℝ), 1, -2, 2, -3, 3] w) < 0}).totalReducedBetti 𝔽 = 2 := by
  let φ : Fin 6 → ℝ := ![(-1 : ℝ), 1, -2, 2, -3, 3]
  have hφ : ∀ i : Fin 6, φ i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [φ]
  rw [isLinkCycle_sixCycle.totalReducedBetti_restrict_lt_zero_eq_natAbs 𝔽 (by decide : 3 ≤ 6)
    Function.injective_id vertices_sixCycle adj_sixCycle_iff hφ]
  simp only [id_eq]
  have hfilt : (Finset.univ.filter fun i : Fin 6 ↦
      φ i < 0 ∧ 0 < φ (cycNext (by omega) i)) = {0, 2, 4} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, cycNext_eq_mk]
    fin_cases i <;> norm_num [φ]
  rw [hfilt]; decide

end BenchmarkWitnesses

end PreAbstractSimplicialComplex
