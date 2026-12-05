module

public import PaperLib.AlgebraicGeometry.Birational.Morphism
public import PaperLib.AlgebraicGeometry.FlagVariety.RichardsonCell
public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.Subexpression

/-!
# Tits-System Bott--Samelson Resolutions and Scheme-Theoretic One-to-One Loci

This module develops three layers for Bott--Samelson resolutions of Schubert varieties:

1. **Tits-system Bott--Samelson spaces**: minimal parabolics $P_s = P_{\{s\}}$, the quotient
   $\mathrm{BS}(Q) = (P_{s_1} \times \cdots \times P_{s_m}) / B^m$, the left $B$-equivariant
   multiplication map $\mu_Q \colon \mathrm{BS}(Q) \to G / P_\emptyset$ with image
   $X_{\delta(Q)}^{P_\emptyset}$ ($X_{\pi(Q)}^{P_\emptyset}$ when $Q$ is reduced), the injective
   subword embedding $\{0, 1\}^m \hookrightarrow \mathrm{BS}(Q)$, and open-cell bijectivity of
   $\mu_Q$ over $C_{\pi(Q)}^{P_\emptyset}$ for reduced $Q$.
2. **Set-theoretic one-to-one / many-to-one loci and $B$-invariant Bruhat paving**:
   `bottSamelsonOneToOneLocus`, `bottSamelsonManyToOneLocus`, left-$B$-invariance, disjointness
   from $C_{\pi(Q)}^{P_\emptyset}$ for reduced $Q$, Bruhat-cell and Schubert-variety pavings of
   left-$B$-invariant subsets of $G / P_\emptyset$, and injectivity/bijectivity away from the
   many-to-one image.
3. **Scheme-theoretic one-to-one locus**: `f.oneToOneLocus := f ⁻¹ᵁ f.maxIsoOpen`, automorphism
   equivariance, closedness of `f '' f.exceptionalLocus` for proper `f`, and base-change
   isomorphism `pullback f ι ≅ Z` away from `f '' f.exceptionalLocus`.

## Main declarations

* `TauCeti.TitsSystem.minimalParabolic`, `BottSamelsonTuple`, `BottSamelson`, `bottSamelsonMap`,
  `instMulActionSubgroupBBottSamelson`, `bottSamelsonSubwordPt`, `range_bottSamelsonMap`,
  `range_bottSamelsonMap_of_isReduced`, `bottSamelsonSubwordPt_injective`,
  `bijOn_bottSamelsonMap_parabolicSchubertCell`.
* `TauCeti.TitsSystem.bottSamelsonManyToOneLocus`, `bottSamelsonOneToOneLocus`,
  `compl_bottSamelsonOneToOneLocus_eq`, `smul_bottSamelsonOneToOneLocus`,
  `disjoint_image_bottSamelsonManyToOneLocus_parabolicSchubertCell`,
  `exists_smul_eq_of_mem_parabolicSchubertCell`,
  `eq_biUnion_parabolicSchubertCell_of_smul_invariant`,
  `eq_biUnion_parabolicSchubertVariety_of_smul_invariant`,
  `injOn_bottSamelsonMap_of_disjoint_image_manyToOneLocus`,
  `bijOn_bottSamelsonMap_of_disjoint_image_manyToOneLocus`.
* `AlgebraicGeometry.Scheme.Hom.oneToOneLocus`, `maxIsoOpen_of_iso`, `maxIsoOpen_equivariant`,
  `oneToOneLocus_equivariant`, `exceptionalLocus_equivariant`,
  `image_exceptionalLocus_equivariant`, `isClosed_image_exceptionalLocus`,
  `pullbackIsoOfDisjointImageExceptionalLocus`.
-/

@[expose] public section

open scoped Pointwise

universe u

/-! ### Tits-system Bott--Samelson spaces and multiplication maps -/

namespace TauCeti.TitsSystem

section BottSamelson

variable {G : Type u} [Group G] (T : TitsSystem G)

/-- The **minimal (rank-one) standard parabolic subgroup** $P_s \coloneqq P_{\{s\}} \le G$. -/
noncomputable def minimalParabolic (s : T.simple) : Subgroup G := T.standardParabolic {s}

/-- Definitional unfolding of `TauCeti.TitsSystem.minimalParabolic`. -/
theorem minimalParabolic_def (s : T.simple) : T.minimalParabolic s = T.standardParabolic {s} := rfl

/-- The Borel subgroup $B$ is contained in every minimal parabolic subgroup $P_s$. -/
theorem subgroupB_le_minimalParabolic (s : T.simple) : T.subgroupB ≤ T.minimalParabolic s :=
  T.subgroupB_le_standardParabolic {s}

/-- Set-theoretic Bruhat decomposition $P_s = B \cup B s B$. -/
theorem coe_minimalParabolic (s : T.simple) :
    (T.minimalParabolic s : Set G) = (T.subgroupB : Set G) ∪ T.bruhatCell (s : T.WeylGroup) :=
  T.coe_standardParabolic_singleton s

/-- Membership criterion for a minimal parabolic subgroup: $g \in P_s$ iff $g \in B$ or
$g \in B s B$. -/
@[simp, grind =] theorem mem_minimalParabolic_iff {s : T.simple} {g : G} :
    g ∈ T.minimalParabolic s ↔ g ∈ T.subgroupB ∨ g ∈ T.bruhatCell (s : T.WeylGroup) := by
  simpa [SetLike.mem_coe] using Set.ext_iff.mp (T.coe_minimalParabolic s) g

/-- For every simple reflection $s \in S$, $B$ and $B s B$ are disjoint. -/
theorem disjoint_subgroupB_bruhatCell_simple (s : T.simple) :
    Disjoint (T.subgroupB : Set G) (T.bruhatCell (s : T.WeylGroup)) :=
  Set.disjoint_left.mpr fun _ hgB hgs ↦
    T.simple_ne_one s.property (T.eq_of_mem_bruhatCell_of_mem hgs (T.bruhatCell_one.symm ▸ hgB))

/-- The product $P_{s_1} \times \cdots \times P_{s_m}$ attached to $Q = (s_1, \dots, s_m)$. -/
def BottSamelsonTuple (Q : List T.simple) : Type u :=
  ∀ i : Fin Q.length, T.minimalParabolic (Q.get i)

/-- Coercion of `T.BottSamelsonTuple Q` to its dependent coordinate function. -/
instance instCoeFunBottSamelsonTuple (Q : List T.simple) :
    CoeFun (T.BottSamelsonTuple Q) (fun _ ↦ ∀ i : Fin Q.length, T.minimalParabolic (Q.get i)) where
  coe p := p

/-- Extensionality for `T.BottSamelsonTuple Q`. -/
@[ext] theorem bottSamelsonTuple_ext {Q : List T.simple} {p q : T.BottSamelsonTuple Q}
    (h : ∀ i : Fin Q.length, (p i : G) = (q i : G)) : p = q := funext fun i ↦ Subtype.ext (h i)

/-- The middle $B^m$-action on $P_{s_1} \times \cdots \times P_{s_m}$ given by
$(b \cdot p)_k = b_{k-1} p_k b_k^{-1}$ (with $b_{-1} = 1$). -/
noncomputable instance instMulActionBottSamelsonTuple (Q : List T.simple) :
    MulAction (Fin Q.length → T.subgroupB) (T.BottSamelsonTuple Q) where
  smul b p := fun k ↦
    ⟨(if h : 0 < k.1 then (b ⟨k.1 - 1, by omega⟩ : G) else 1) * (p k : G) * (b k : G)⁻¹,
      (T.minimalParabolic _).mul_mem ((T.minimalParabolic _).mul_mem
        (by split_ifs; exacts [T.subgroupB_le_minimalParabolic _ (b _).2,
          (T.minimalParabolic _).one_mem]) (p k).2)
        ((T.minimalParabolic _).inv_mem (T.subgroupB_le_minimalParabolic _ (b k).2))⟩
  one_smul p := T.bottSamelsonTuple_ext fun k ↦ by
    change (if h : 0 < k.1 then (1 : G) else 1) * (p k : G) * (1 : G)⁻¹ = (p k : G)
    split_ifs <;> simp
  mul_smul b₁ b₂ p := T.bottSamelsonTuple_ext fun k ↦ by
    change (if h : 0 < k.1 then ((b₁ * b₂) ⟨k.1 - 1, by omega⟩ : G) else 1) * (p k : G) *
        ((b₁ * b₂) k : G)⁻¹ = (if h : 0 < k.1 then (b₁ ⟨k.1 - 1, by omega⟩ : G) else 1) *
        ((if h : 0 < k.1 then (b₂ ⟨k.1 - 1, by omega⟩ : G) else 1) * (p k : G) * (b₂ k : G)⁻¹) *
        (b₁ k : G)⁻¹
    split_ifs <;> simp [mul_assoc]

/-- Coordinatewise formula for the middle $B^m$-action on `BottSamelsonTuple Q`. -/
@[simp, grind =] theorem bottSamelsonTuple_smul_apply {Q : List T.simple}
    (b : Fin Q.length → T.subgroupB) (p : T.BottSamelsonTuple Q) (k : Fin Q.length) :
    ((b • p) k : G) =
      (if h : 0 < k.1 then (b ⟨k.1 - 1, by omega⟩ : G) else 1) * (p k : G) * (b k : G)⁻¹ := rfl

/-- The **Bott--Samelson space**
$\mathrm{BS}(Q) \coloneqq (P_{s_1} \times \cdots \times P_{s_m}) / B^m$ associated to a word
$Q = (s_1, \dots, s_m)$ of simple reflections in a Tits system. -/
noncomputable def BottSamelson (Q : List T.simple) : Type u :=
  MulAction.orbitRel.Quotient (Fin Q.length → T.subgroupB) (T.BottSamelsonTuple Q)

/-- Canonical quotient projection $P_{s_1} \times \cdots \times P_{s_m} \to \mathrm{BS}(Q)$. -/
noncomputable def bottSamelsonMk (Q : List T.simple) (p : T.BottSamelsonTuple Q) :
    T.BottSamelson Q := Quotient.mk'' p

/-- Definitional unfolding of `TauCeti.TitsSystem.bottSamelsonMk`. -/
theorem bottSamelsonMk_def (Q : List T.simple) (p : T.BottSamelsonTuple Q) :
    T.bottSamelsonMk Q p = Quotient.mk'' p := rfl

/-- Equality of Bott--Samelson classes is equivalence under the middle $B^m$-action. -/
@[simp, grind =] theorem bottSamelsonMk_eq_iff {Q : List T.simple} {p q : T.BottSamelsonTuple Q} :
    T.bottSamelsonMk Q p = T.bottSamelsonMk Q q ↔ ∃ b : Fin Q.length → T.subgroupB, b • q = p := by
  change Quotient.mk'' p = Quotient.mk'' q ↔ _; rw [Quotient.eq'']; exact Iff.rfl

/-- Surjectivity of the quotient projection `bottSamelsonMk Q`. -/
theorem bottSamelsonMk_surjective (Q : List T.simple) : Function.Surjective (T.bottSamelsonMk Q) :=
  Quotient.mk''_surjective

/-- The ordered product $p_1 \cdots p_m \in G$ of a Bott--Samelson tuple. -/
def bottSamelsonTupleProd {Q : List T.simple} (p : T.BottSamelsonTuple Q) : G :=
  (List.ofFn fun i : Fin Q.length ↦ (p i : G)).prod

/-- Definitional unfolding of `TauCeti.TitsSystem.bottSamelsonTupleProd`. -/
theorem bottSamelsonTupleProd_def {Q : List T.simple} (p : T.BottSamelsonTuple Q) :
    T.bottSamelsonTupleProd p = (List.ofFn fun i : Fin Q.length ↦ (p i : G)).prod := rfl

private theorem tupleProd_nil (p : T.BottSamelsonTuple []) : T.bottSamelsonTupleProd p = 1 := rfl

private theorem tupleProd_cons {s : T.simple} {Q : List T.simple}
    (p : T.BottSamelsonTuple (s :: Q)) : T.bottSamelsonTupleProd p =
      (p 0 : G) * T.bottSamelsonTupleProd (show T.BottSamelsonTuple Q from fun i ↦ p i.succ) := by
  simp only [bottSamelsonTupleProd_def, List.length_cons, List.ofFn_succ, List.prod_cons]; rfl

private theorem tupleProd_smul {Q : List T.simple} (b : Fin Q.length → T.subgroupB)
    (p : T.BottSamelsonTuple Q) :
    ∃ c : T.subgroupB, T.bottSamelsonTupleProd (b • p) = T.bottSamelsonTupleProd p * (c : G) := by
  induction Q with
  | nil => exact ⟨1, by simp [tupleProd_nil]⟩
  | cons s Q ih =>
    cases Q with
    | nil =>
      refine ⟨(b 0)⁻¹, ?_⟩
      rw [T.tupleProd_cons (b • p), T.tupleProd_cons p, T.tupleProd_nil, T.tupleProd_nil,
        mul_one, mul_one, T.bottSamelsonTuple_smul_apply]; simp
    | cons s' Q' =>
      let p' : T.BottSamelsonTuple (s' :: Q') := fun i ↦ p i.succ
      let b' : Fin (s' :: Q').length → T.subgroupB := fun i ↦ b i.succ
      obtain ⟨c, hc⟩ := ih b' p'
      refine ⟨c, ?_⟩
      let bpTail : T.BottSamelsonTuple (s' :: Q') := fun i ↦ (b • p) i.succ
      have htail : T.bottSamelsonTupleProd bpTail =
          (b 0 : G) * T.bottSamelsonTupleProd (b' • p') := by
        rw [T.tupleProd_cons bpTail, T.tupleProd_cons (b' • p')]
        have hhead : (bpTail 0 : G) = (b 0 : G) * ((b' • p') 0 : G) := by
          change ((b • p) (Fin.succ (0 : Fin (s' :: Q').length)) : G) = _
          rw [T.bottSamelsonTuple_smul_apply, T.bottSamelsonTuple_smul_apply]
          simp [b', p', mul_assoc]
        have hrest : (show T.BottSamelsonTuple Q' from fun j ↦ bpTail j.succ) =
            (show T.BottSamelsonTuple Q' from fun j ↦ (b' • p') j.succ) :=
          T.bottSamelsonTuple_ext fun j ↦ by
            change ((b • p) j.succ.succ : G) = ((b' • p') j.succ : G)
            rw [T.bottSamelsonTuple_smul_apply, T.bottSamelsonTuple_smul_apply]; simp [b', p']
        rw [hhead, hrest, mul_assoc]
      rw [T.tupleProd_cons (b • p), show (show T.BottSamelsonTuple (s' :: Q') from
          fun i ↦ (b • p) i.succ) = bpTail from rfl, htail, hc, T.tupleProd_cons p,
        T.bottSamelsonTuple_smul_apply]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, one_mul]
      change (p 0 : G) * (b 0 : G)⁻¹ * ((b 0 : G) * (T.bottSamelsonTupleProd p' * (c : G))) =
        (p 0 : G) * T.bottSamelsonTupleProd p' * (c : G); group

/-- The **Bott--Samelson multiplication map** $\mu_Q \colon \mathrm{BS}(Q) \to G / P_\emptyset$
sending $\llbracket (p_1, \dots, p_m) \rrbracket$ to $p_1 \cdots p_m P_\emptyset$. -/
noncomputable def bottSamelsonMap (Q : List T.simple) :
    T.BottSamelson Q → G ⧸ T.standardParabolic ∅ :=
  Quotient.lift (fun p : T.BottSamelsonTuple Q ↦ QuotientGroup.mk (T.bottSamelsonTupleProd p))
    fun _ q ⟨b, h⟩ ↦ by
      subst h; obtain ⟨c, hc⟩ := T.tupleProd_smul b q; rw [hc, QuotientGroup.eq]
      have hinv : (T.bottSamelsonTupleProd q * (c : G))⁻¹ * T.bottSamelsonTupleProd q =
          (c : G)⁻¹ := by group
      rw [hinv, T.standardParabolic_empty]; exact inv_mem c.2

/-- Definitional evaluation of `TauCeti.TitsSystem.bottSamelsonMap` on a quotient class. -/
@[simp, grind =] theorem bottSamelsonMap_mk (Q : List T.simple) (p : T.BottSamelsonTuple Q) :
    T.bottSamelsonMap Q (T.bottSamelsonMk Q p) = QuotientGroup.mk (T.bottSamelsonTupleProd p) := rfl

/-- Left $B$-action on `T.BottSamelsonTuple Q`, multiplying the first coordinate by $b_0 \in B$
when $Q$ is nonempty. -/
noncomputable def bottSamelsonLeftBAct {Q : List T.simple} (b₀ : T.subgroupB)
    (p : T.BottSamelsonTuple Q) : T.BottSamelsonTuple Q :=
  fun k ↦ if k.1 = 0 then
    ⟨(b₀ : G) * (p k : G),
      (T.minimalParabolic _).mul_mem (T.subgroupB_le_minimalParabolic _ b₀.2) (p k).2⟩ else p k

/-- Coordinatewise formula for `bottSamelsonLeftBAct`. -/
@[simp, grind =] theorem bottSamelsonLeftBAct_apply {Q : List T.simple} (b₀ : T.subgroupB)
    (p : T.BottSamelsonTuple Q) (k : Fin Q.length) :
    (T.bottSamelsonLeftBAct b₀ p k : G) =
      if k.1 = 0 then (b₀ : G) * (p k : G) else (p k : G) := by
  unfold bottSamelsonLeftBAct; split_ifs <;> rfl

/-- Left $B$-action on the Bott--Samelson space $\mathrm{BS}(Q)$, acting by left multiplication on
the first coordinate when $Q$ is nonempty and trivially when $Q = []$. -/
noncomputable instance instMulActionSubgroupBBottSamelson (Q : List T.simple) :
    MulAction T.subgroupB (T.BottSamelson Q) where
  smul b₀ := Quotient.map' (T.bottSamelsonLeftBAct b₀) fun _ q ⟨b, h⟩ ↦
    ⟨b, h ▸ (T.bottSamelsonTuple_ext fun k ↦ by
      rw [T.bottSamelsonLeftBAct_apply, T.bottSamelsonTuple_smul_apply,
        T.bottSamelsonTuple_smul_apply, T.bottSamelsonLeftBAct_apply]
      by_cases hk : k.1 = 0 <;> simp [hk, mul_assoc]).symm⟩
  one_smul x := by
    obtain ⟨p, rfl⟩ := T.bottSamelsonMk_surjective Q x
    exact congrArg (T.bottSamelsonMk Q) (T.bottSamelsonTuple_ext fun k ↦ by
      rw [T.bottSamelsonLeftBAct_apply]; split_ifs <;> simp)
  mul_smul b₁ b₂ x := by
    obtain ⟨p, rfl⟩ := T.bottSamelsonMk_surjective Q x
    exact congrArg (T.bottSamelsonMk Q) (T.bottSamelsonTuple_ext fun k ↦ by
      simp only [T.bottSamelsonLeftBAct_apply]; split_ifs <;> simp [mul_assoc])

/-- Action of $b_0 \in B$ on a quotient class $\llbracket p \rrbracket \in \mathrm{BS}(Q)$. -/
theorem bottSamelson_smul_mk {Q : List T.simple} (b₀ : T.subgroupB) (p : T.BottSamelsonTuple Q) :
    b₀ • T.bottSamelsonMk Q p = T.bottSamelsonMk Q (T.bottSamelsonLeftBAct b₀ p) := rfl

private theorem tupleProd_leftBAct_cons {s : T.simple} {Q : List T.simple} (b₀ : T.subgroupB)
    (p : T.BottSamelsonTuple (s :: Q)) :
    T.bottSamelsonTupleProd (T.bottSamelsonLeftBAct b₀ p) =
      (b₀ : G) * T.bottSamelsonTupleProd p := by
  rw [T.tupleProd_cons (T.bottSamelsonLeftBAct b₀ p), T.tupleProd_cons p]
  have h0 : (T.bottSamelsonLeftBAct b₀ p 0 : G) = (b₀ : G) * (p 0 : G) := by simp
  have htail : (show T.BottSamelsonTuple Q from fun i ↦ T.bottSamelsonLeftBAct b₀ p i.succ) =
      (show T.BottSamelsonTuple Q from fun i ↦ p i.succ) := T.bottSamelsonTuple_ext fun i ↦ by simp
  rw [h0, htail, mul_assoc]

/-- The Bott--Samelson multiplication map $\mu_Q \colon \mathrm{BS}(Q) \to G / P_\emptyset$ is
left $B$-equivariant. -/
@[simp, grind =] theorem bottSamelsonMap_smul (Q : List T.simple) (b₀ : T.subgroupB)
    (x : T.BottSamelson Q) : T.bottSamelsonMap Q (b₀ • x) = b₀ • T.bottSamelsonMap Q x := by
  obtain ⟨p, rfl⟩ := T.bottSamelsonMk_surjective Q x
  cases Q with
  | nil =>
    rw [T.bottSamelson_smul_mk, T.bottSamelsonMap_mk, T.bottSamelsonMap_mk,
      T.tupleProd_nil, T.tupleProd_nil]
    change QuotientGroup.mk (1 : G) = QuotientGroup.mk ((b₀ : G) * 1)
    rw [mul_one, QuotientGroup.eq, inv_one, one_mul, T.standardParabolic_empty]; exact b₀.2
  | cons s Q =>
    rw [T.bottSamelson_smul_mk, T.bottSamelsonMap_mk, T.bottSamelsonMap_mk,
      T.tupleProd_leftBAct_cons]; rfl

private theorem range_tupleProd (Q : List T.simple) :
    Set.range (T.bottSamelsonTupleProd (Q := Q)) = T.rankOneParabolicProd Q := by
  induction Q with
  | nil =>
    ext g; simp only [Set.mem_range, rankOneParabolicProd_nil, Set.mem_one]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨fun i ↦ Fin.elim0 i, h.symm⟩⟩
  | cons s Q ih =>
    ext g; rw [rankOneParabolicProd_cons, Set.mem_mul]; constructor
    · rintro ⟨p, rfl⟩; rw [T.tupleProd_cons p]
      exact ⟨(p 0 : G), (p 0).2, _, ih ▸ ⟨fun i ↦ p i.succ, rfl⟩, rfl⟩
    · rintro ⟨a, ha, _, hb, rfl⟩; rw [← ih] at hb; obtain ⟨p', rfl⟩ := hb
      let p : T.BottSamelsonTuple (s :: Q) := fun i ↦ Fin.cases ⟨a, ha⟩ (fun j ↦ p' j) i
      exact ⟨p, by rw [T.tupleProd_cons p]; rfl⟩

/-- **Image of the Bott--Samelson multiplication map**: for any word $Q$, the image of
$\mu_Q \colon \mathrm{BS}(Q) \to G / P_\emptyset$ equals the Schubert variety
$X_{\delta(Q)}^{P_\emptyset}$ of the Demazure product $\delta(Q)$. -/
theorem range_bottSamelsonMap (Q : List T.simple) :
    Set.range (T.bottSamelsonMap Q) =
      T.parabolicSchubertVariety ∅ (T.coxeterSystem.demazureProd Q) := by
  rw [← T.image_mk_rankOneParabolicProd_mul_eq_parabolicSchubertVariety ∅ Q]
  ext x; simp only [Set.mem_range, Set.mem_image, Set.mem_mul]; constructor
  · rintro ⟨y, rfl⟩; obtain ⟨p, rfl⟩ := T.bottSamelsonMk_surjective Q y
    exact ⟨_, ⟨_, T.range_tupleProd Q ▸ ⟨p, rfl⟩, 1, (T.standardParabolic ∅).one_mem, mul_one _⟩,
      rfl⟩
  · rintro ⟨_, ⟨g, hg, b, hb, rfl⟩, rfl⟩; rw [← T.range_tupleProd Q] at hg; obtain ⟨p, rfl⟩ := hg
    refine ⟨T.bottSamelsonMk Q p, ?_⟩; rw [T.bottSamelsonMap_mk, QuotientGroup.eq]
    have hinv : (T.bottSamelsonTupleProd p)⁻¹ * (T.bottSamelsonTupleProd p * b) = b := by group
    rwa [hinv]

/-- When $Q$ is a reduced word, the image of $\mu_Q \colon \mathrm{BS}(Q) \to G / P_\emptyset$
equals the Schubert variety $X_{\pi(Q)}^{P_\emptyset}$. -/
theorem range_bottSamelsonMap_of_isReduced {Q : List T.simple}
    (hQ : T.coxeterSystem.IsReduced Q) :
    Set.range (T.bottSamelsonMap Q) =
      T.parabolicSchubertVariety ∅ (T.coxeterSystem.wordProd Q) := by
  rw [T.range_bottSamelsonMap Q, T.coxeterSystem.demazureProd_eq_wordProd_of_isReduced hQ]

/-! ### Subword points in Bott--Samelson spaces -/

/-- Any normalizer lift of a simple reflection $s \in S$ belongs to the minimal parabolic $P_s$. -/
theorem rep_mem_minimalParabolic {s : T.simple} {n : T.subgroupN}
    (hn : (QuotientGroup.mk n : T.WeylGroup) = s) : (n : G) ∈ T.minimalParabolic s := by
  rw [T.mem_minimalParabolic_iff]
  exact Or.inr (by rw [← hn, T.bruhatCell_mk]; exact DoubleCoset.mem_doubleCoset_self _ _ _)

/-- The tuple in $P_{s_1} \times \cdots \times P_{s_m}$ attached to a normalizer section `rep` and
a Boolean mask $\sigma \colon \mathrm{Fin}\,|Q| \to \mathrm{Bool}$. -/
noncomputable def bottSamelsonSubwordTuple (rep : T.simple → T.subgroupN)
    (hrep : ∀ s, (QuotientGroup.mk (rep s) : T.WeylGroup) = s)
    (Q : List T.simple) (σ : Fin Q.length → Bool) : T.BottSamelsonTuple Q :=
  fun k ↦ if σ k then ⟨(rep (Q.get k) : G), T.rep_mem_minimalParabolic (hrep (Q.get k))⟩ else 1

/-- Coordinatewise formula for `bottSamelsonSubwordTuple`. -/
@[simp, grind =] theorem bottSamelsonSubwordTuple_apply (rep : T.simple → T.subgroupN)
    (hrep : ∀ s, (QuotientGroup.mk (rep s) : T.WeylGroup) = s)
    (Q : List T.simple) (σ : Fin Q.length → Bool) (k : Fin Q.length) :
    (T.bottSamelsonSubwordTuple rep hrep Q σ k : G) =
      if σ k then (rep (Q.get k) : G) else 1 := by
  unfold bottSamelsonSubwordTuple; split_ifs <;> rfl

/-- The **subword point** $x_\sigma \in \mathrm{BS}(Q)$ attached to a normalizer section `rep` of
simple reflections and a Boolean mask $\sigma \colon \mathrm{Fin}\,|Q| \to \mathrm{Bool}$. -/
noncomputable def bottSamelsonSubwordPt (rep : T.simple → T.subgroupN)
    (hrep : ∀ s, (QuotientGroup.mk (rep s) : T.WeylGroup) = s)
    (Q : List T.simple) (σ : Fin Q.length → Bool) : T.BottSamelson Q :=
  T.bottSamelsonMk Q (T.bottSamelsonSubwordTuple rep hrep Q σ)

/-- Definitional unfolding of `TauCeti.TitsSystem.bottSamelsonSubwordPt`. -/
theorem bottSamelsonSubwordPt_def (rep : T.simple → T.subgroupN)
    (hrep : ∀ s, (QuotientGroup.mk (rep s) : T.WeylGroup) = s)
    (Q : List T.simple) (σ : Fin Q.length → Bool) :
    T.bottSamelsonSubwordPt rep hrep Q σ =
      T.bottSamelsonMk Q (T.bottSamelsonSubwordTuple rep hrep Q σ) := rfl

/-- Distinct Boolean masks $\sigma_1 \ne \sigma_2$ define distinct subword points in
$\mathrm{BS}(Q)$ (since $P_s = B \sqcup B s B$ disjointly). -/
theorem bottSamelsonSubwordPt_injective (rep : T.simple → T.subgroupN)
    (hrep : ∀ s, (QuotientGroup.mk (rep s) : T.WeylGroup) = s) (Q : List T.simple) :
    Function.Injective (T.bottSamelsonSubwordPt rep hrep Q) := by
  intro σ₁ σ₂ heq
  rw [bottSamelsonSubwordPt_def, bottSamelsonSubwordPt_def, T.bottSamelsonMk_eq_iff] at heq
  obtain ⟨b, hb⟩ := heq; funext k
  have hk := congrArg (fun p : T.BottSamelsonTuple Q ↦ (p k : G)) hb
  rw [T.bottSamelsonTuple_smul_apply] at hk
  have hleftB : (if h : 0 < k.1 then (b ⟨k.1 - 1, by omega⟩ : G) else 1) ∈ T.subgroupB := by
    split_ifs; · exact (b _).2
    · exact T.subgroupB.one_mem
  have hrightB : (b k : G)⁻¹ ∈ T.subgroupB := inv_mem (b k).2
  have hmem_iff (σ : Fin Q.length → Bool) :
      (T.bottSamelsonSubwordTuple rep hrep Q σ k : G) ∈ T.subgroupB ↔ σ k = false := by
    rw [T.bottSamelsonSubwordTuple_apply]; cases hσ : σ k
    · simp [T.subgroupB.one_mem]
    · simp only [Bool.true_eq_false, iff_false]; intro hmemB
      have hmemS : (rep (Q.get k) : G) ∈ T.bruhatCell (Q.get k : T.WeylGroup) := by
        rw [← hrep (Q.get k), T.bruhatCell_mk]; exact DoubleCoset.mem_doubleCoset_self _ _ _
      exact Set.disjoint_left.mp (T.disjoint_subgroupB_bruhatCell_simple (Q.get k)) hmemB hmemS
  have heqB : (T.bottSamelsonSubwordTuple rep hrep Q σ₁ k : G) ∈ T.subgroupB ↔
      (T.bottSamelsonSubwordTuple rep hrep Q σ₂ k : G) ∈ T.subgroupB := by
    rw [← hk]; refine ⟨fun h ↦ ?_, fun h ↦ mul_mem (mul_mem hleftB h) hrightB⟩
    convert mul_mem (mul_mem (inv_mem hleftB) h) (inv_mem hrightB) using 1; group
  have hfalse : σ₁ k = false ↔ σ₂ k = false := by rwa [← hmem_iff σ₁, ← hmem_iff σ₂]
  cases h₁ : σ₁ k <;> cases h₂ : σ₂ k <;> simp_all

private theorem prod_ofFn_subexpr (Q : List T.simple) (σ : Fin Q.length → Bool) :
    (List.ofFn fun k : Fin Q.length ↦ if σ k then T.coxeterSystem.simple (Q.get k) else 1).prod =
      T.coxeterSystem.subexprProd Q σ := by
  induction Q with
  | nil => simp
  | cons s Q ih =>
    rw [T.coxeterSystem.subexprProd_cons]
    simp only [List.length_cons, List.ofFn_succ, List.prod_cons, List.get_eq_getElem, Fin.val_zero,
      Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ← ih (σ ∘ Fin.succ),
      Function.comp_apply]
    split_ifs <;> simp

/-- The Bott--Samelson multiplication map sends every subword point $x_\sigma \in \mathrm{BS}(Q)$
into the Schubert cell $C_{\mathrm{subexprProd}(Q, \sigma)}^{P_\emptyset}$. -/
theorem bottSamelsonMap_bottSamelsonSubwordPt_mem (rep : T.simple → T.subgroupN)
    (hrep : ∀ s, (QuotientGroup.mk (rep s) : T.WeylGroup) = s)
    (Q : List T.simple) (σ : Fin Q.length → Bool) :
    T.bottSamelsonMap Q (T.bottSamelsonSubwordPt rep hrep Q σ) ∈
      T.parabolicSchubertCell ∅ (T.coxeterSystem.subexprProd Q σ) := by
  let nσ : T.subgroupN :=
    (List.ofFn fun k : Fin Q.length ↦ if σ k then rep (Q.get k) else 1).prod
  have hcoe : (nσ : G) = T.bottSamelsonTupleProd (T.bottSamelsonSubwordTuple rep hrep Q σ) := by
    rw [bottSamelsonTupleProd_def]
    change T.subgroupN.subtype (List.ofFn fun k : Fin Q.length ↦
      if σ k then rep (Q.get k) else 1).prod = _
    rw [map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun k ↦ ?_))
    rw [Function.comp_apply, T.bottSamelsonSubwordTuple_apply]; cases σ k <;> simp
  have hmk : (QuotientGroup.mk nσ : T.WeylGroup) = T.coxeterSystem.subexprProd Q σ := by
    rw [← T.prod_ofFn_subexpr Q σ]
    change (QuotientGroup.mk' _) (List.ofFn fun k : Fin Q.length ↦
      if σ k then rep (Q.get k) else 1).prod = _
    rw [map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun k ↦ ?_))
    cases h : σ k <;> simp [h, hrep, T.coxeterSystem_simple]
  rw [bottSamelsonSubwordPt_def, T.bottSamelsonMap_mk, ← hcoe]
  exact ⟨(nσ : G),
    by rw [← hmk, T.bruhatCell_mk]; exact DoubleCoset.mem_doubleCoset_self _ _ _, rfl⟩

/-! ### Bijectivity of $\mu_Q$ over the open Schubert cell for reduced words -/

private theorem head_and_tail_of_isReduced_prod_mem {s : T.simple} {Q : List T.simple}
    (hQ : T.coxeterSystem.IsReduced (s :: Q)) (p : T.BottSamelsonTuple (s :: Q))
    (hp : T.bottSamelsonTupleProd p ∈ T.bruhatCell (T.coxeterSystem.wordProd (s :: Q))) :
    (p 0 : G) ∈ T.bruhatCell (s : T.WeylGroup) ∧
      T.bottSamelsonTupleProd (show T.BottSamelsonTuple Q from fun i ↦ p i.succ) ∈
        T.bruhatCell (T.coxeterSystem.wordProd Q) := by
  let p' : T.BottSamelsonTuple Q := fun i ↦ p i.succ
  have htail_mem : T.bottSamelsonTupleProd p' ∈ T.rankOneParabolicProd Q * (T.subgroupB : Set G) :=
    ⟨T.bottSamelsonTupleProd p', T.range_tupleProd Q ▸ ⟨p', rfl⟩, 1, T.subgroupB.one_mem, mul_one _⟩
  rw [T.rankOneParabolicProd_mul_subgroupB Q, Set.mem_iUnion] at htail_mem
  obtain ⟨⟨v, hvsub⟩, hgv⟩ := htail_mem
  have hv_len : T.coxeterSystem.length (T.coxeterSystem.wordProd v) ≤ Q.length :=
    (T.coxeterSystem.length_wordProd_le v).trans hvsub.length_le
  have hprod_len : T.coxeterSystem.length (T.coxeterSystem.wordProd (s :: Q)) = Q.length + 1 := by
    simpa using hQ.eq
  have hprod_mul : (p 0 : G) * T.bottSamelsonTupleProd p' ∈
      T.bruhatCell (T.coxeterSystem.wordProd (s :: Q)) := by rwa [← T.tupleProd_cons p]
  have hp0_notB : (p 0 : G) ∉ T.subgroupB := fun hB ↦ by
    have hmul : (p 0 : G) * T.bottSamelsonTupleProd p' ∈
        T.bruhatCell (T.coxeterSystem.wordProd v) :=
      T.subgroupB_mul_bruhatCell _ ▸ Set.mul_mem_mul hB hgv
    rw [T.eq_of_mem_bruhatCell_of_mem hprod_mul hmul] at hprod_len; omega
  have hp0_cell : (p 0 : G) ∈ T.bruhatCell (s : T.WeylGroup) :=
    ((T.mem_minimalParabolic_iff.mp (p 0).2)).resolve_left hp0_notB
  rcases T.bruhatCell_mul_subset_union_of_mem_simple s.property _
      (Set.mul_mem_mul hp0_cell hgv) with h1 | h2
  · have heq := T.eq_of_mem_bruhatCell_of_mem hprod_mul h1
    rw [T.coxeterSystem.wordProd_cons, T.coxeterSystem_simple] at heq
    exact ⟨hp0_cell, (mul_left_cancel heq).symm ▸ hgv⟩
  · have heq := T.eq_of_mem_bruhatCell_of_mem hprod_mul h2
    dsimp only at heq; rw [heq] at hprod_len; omega

private theorem exists_smul_eq_of_isReduced {Q : List T.simple}
    (hQ : T.coxeterSystem.IsReduced Q) {p q : T.BottSamelsonTuple Q}
    (hp : T.bottSamelsonTupleProd p ∈ T.bruhatCell (T.coxeterSystem.wordProd Q))
    (hmk : (QuotientGroup.mk (T.bottSamelsonTupleProd p) : G ⧸ T.standardParabolic ∅) =
      QuotientGroup.mk (T.bottSamelsonTupleProd q)) :
    ∃ b : Fin Q.length → T.subgroupB, b • p = q := by
  induction Q with
  | nil => exact ⟨fun i ↦ Fin.elim0 i, T.bottSamelsonTuple_ext fun i ↦ Fin.elim0 i⟩
  | cons s Q ih =>
    have hQ' : T.coxeterSystem.IsReduced Q := by simpa using hQ.drop 1
    have hbend : (T.bottSamelsonTupleProd p)⁻¹ * T.bottSamelsonTupleProd q ∈ T.subgroupB := by
      simpa only [T.standardParabolic_empty] using QuotientGroup.eq.mp hmk
    let bEnd : T.subgroupB := ⟨(T.bottSamelsonTupleProd p)⁻¹ * T.bottSamelsonTupleProd q, hbend⟩
    have hq_eq : T.bottSamelsonTupleProd q = T.bottSamelsonTupleProd p * (bEnd : G) := by
      change _ = T.bottSamelsonTupleProd p * (_⁻¹ * T.bottSamelsonTupleProd q); group
    have hq : T.bottSamelsonTupleProd q ∈ T.bruhatCell (T.coxeterSystem.wordProd (s :: Q)) :=
      hq_eq ▸ T.bruhatCell_mul_subgroupB _ ▸ Set.mul_mem_mul hp bEnd.2
    obtain ⟨_, hp_tail⟩ := T.head_and_tail_of_isReduced_prod_mem hQ p hp
    obtain ⟨_, hq_tail⟩ := T.head_and_tail_of_isReduced_prod_mem hQ q hq
    let p' : T.BottSamelsonTuple Q := fun i ↦ p i.succ
    let q' : T.BottSamelsonTuple Q := fun i ↦ q i.succ
    have hprod : (q 0 : G) * T.bottSamelsonTupleProd q' =
        (p 0 : G) * T.bottSamelsonTupleProd p' * (bEnd : G) := by
      rw [← T.tupleProd_cons q, ← T.tupleProd_cons p, hq_eq]
    have hq0p0_B : (q 0 : G)⁻¹ * (p 0 : G) ∈ T.subgroupB := by
      rcases T.mem_minimalParabolic_iff.mp
          ((T.minimalParabolic s).mul_mem ((T.minimalParabolic s).inv_mem (q 0).2) (p 0).2) with
        hB | hS
      · exact hB
      · exfalso
        have hlen_le : T.simpleGenerators.wordLength (T.coxeterSystem.wordProd Q) ≤
            T.simpleGenerators.wordLength ((s : T.WeylGroup) * T.coxeterSystem.wordProd Q) := by
          simp only [← T.coxeterSystem_length]; have h1 := hQ.eq; have h2 := hQ'.eq
          rw [T.coxeterSystem.wordProd_cons, T.coxeterSystem_simple, List.length_cons] at h1; omega
        have hrel : T.bottSamelsonTupleProd q' * (bEnd : G)⁻¹ =
            ((q 0 : G)⁻¹ * (p 0 : G)) * T.bottSamelsonTupleProd p' := by
          rw [show T.bottSamelsonTupleProd q' = (q 0 : G)⁻¹ * ((q 0 : G) *
            T.bottSamelsonTupleProd q') by group, hprod]; group
        have hmem1 : T.bottSamelsonTupleProd q' * (bEnd : G)⁻¹ ∈
            T.bruhatCell ((s : T.WeylGroup) * T.coxeterSystem.wordProd Q) :=
          hrel ▸ T.bruhatCell_mul_eq_of_wordLength_le s.property hlen_le ▸
            Set.mul_mem_mul hS hp_tail
        have hmem2 : T.bottSamelsonTupleProd q' * (bEnd : G)⁻¹ ∈
            T.bruhatCell (T.coxeterSystem.wordProd Q) :=
          T.bruhatCell_mul_subgroupB _ ▸ Set.mul_mem_mul hq_tail (inv_mem bEnd.2)
        have hsw := T.eq_of_mem_bruhatCell_of_mem hmem1 hmem2
        exact T.simple_ne_one s.property
          (by simpa using congrArg (· * (T.coxeterSystem.wordProd Q)⁻¹) hsw)
    let b₀ : T.subgroupB := ⟨(q 0 : G)⁻¹ * (p 0 : G), hq0p0_B⟩
    have hb₀_act : (p 0 : G) * (b₀ : G)⁻¹ = (q 0 : G) := by
      change (p 0 : G) * ((q 0 : G)⁻¹ * (p 0 : G))⁻¹ = (q 0 : G); group
    cases Q with
    | nil =>
      refine ⟨fun _ ↦ b₀, T.bottSamelsonTuple_ext fun k ↦ ?_⟩
      have hk0 : k = 0 :=
        Fin.ext (by have := k.isLt; simp only [List.length_singleton, Fin.val_zero] at *; omega)
      subst hk0; rw [T.bottSamelsonTuple_smul_apply]; simpa using hb₀_act
    | cons s' Q' =>
      let p'' : T.BottSamelsonTuple (s' :: Q') := T.bottSamelsonLeftBAct b₀ p'
      have hp''_prod : T.bottSamelsonTupleProd p'' = (b₀ : G) * T.bottSamelsonTupleProd p' :=
        T.tupleProd_leftBAct_cons b₀ p'
      have hp''_cell : T.bottSamelsonTupleProd p'' ∈
          T.bruhatCell (T.coxeterSystem.wordProd (s' :: Q')) :=
        hp''_prod ▸ T.subgroupB_mul_bruhatCell _ ▸ Set.mul_mem_mul b₀.2 hp_tail
      have hp''_mk : (QuotientGroup.mk (T.bottSamelsonTupleProd p'') : G ⧸ T.standardParabolic ∅) =
          QuotientGroup.mk (T.bottSamelsonTupleProd q') := by
        rw [QuotientGroup.eq, T.standardParabolic_empty, hp''_prod]
        have hrel : ((b₀ : G) * T.bottSamelsonTupleProd p')⁻¹ * T.bottSamelsonTupleProd q' =
            (bEnd : G) := by
          change (((q 0 : G)⁻¹ * (p 0 : G)) * T.bottSamelsonTupleProd p')⁻¹ *
              T.bottSamelsonTupleProd q' = (bEnd : G)
          rw [show (((q 0 : G)⁻¹ * (p 0 : G)) * T.bottSamelsonTupleProd p')⁻¹ *
              T.bottSamelsonTupleProd q' = ((p 0 : G) * T.bottSamelsonTupleProd p')⁻¹ *
              ((q 0 : G) * T.bottSamelsonTupleProd q') by group, hprod]; group
        rw [hrel]; exact bEnd.2
      obtain ⟨b', hb'⟩ := ih hQ' hp''_cell hp''_mk
      let b : Fin (s :: s' :: Q').length → T.subgroupB := fun i ↦ Fin.cases b₀ b' i
      refine ⟨b, T.bottSamelsonTuple_ext fun k ↦
        Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun r ↦ ?_) j) k⟩
      · rw [T.bottSamelsonTuple_smul_apply b p 0]; simpa [b] using hb₀_act
      · rw [T.bottSamelsonTuple_smul_apply b p (Fin.succ 0)]
        have hj0 := congrArg (fun t : T.BottSamelsonTuple (s' :: Q') ↦ (t 0 : G)) hb'
        rw [T.bottSamelsonTuple_smul_apply b' p'' 0, T.bottSamelsonLeftBAct_apply] at hj0
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, one_mul, ↓reduceIte] at hj0
        simp only [b, Fin.val_succ, Fin.val_zero, Nat.succ_pos, ↓reduceDIte, Nat.sub_self,
          Fin.mk_zero, Fin.cases_zero, Fin.cases_succ]; exact hj0
      · rw [T.bottSamelsonTuple_smul_apply b p r.succ.succ]
        have hjr := congrArg (fun t : T.BottSamelsonTuple (s' :: Q') ↦ (t r.succ : G)) hb'
        rw [T.bottSamelsonTuple_smul_apply b' p'' r.succ, T.bottSamelsonLeftBAct_apply] at hjr
        simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceIte] at hjr
        simpa [b, p', q'] using hjr

/-- **Bijectivity of $\mu_Q$ over the open Schubert cell**: for every reduced word $Q$, the
Bott--Samelson multiplication map $\mu_Q \colon \mathrm{BS}(Q) \to G / P_\emptyset$ restricts to a
bijection from $\mu_Q^{-1}(C_{\pi(Q)}^{P_\emptyset})$ onto $C_{\pi(Q)}^{P_\emptyset}$. -/
theorem bijOn_bottSamelsonMap_parabolicSchubertCell {Q : List T.simple}
    (hQ : T.coxeterSystem.IsReduced Q) :
    Set.BijOn (T.bottSamelsonMap Q)
      ((T.bottSamelsonMap Q) ⁻¹' T.parabolicSchubertCell ∅ (T.coxeterSystem.wordProd Q))
      (T.parabolicSchubertCell ∅ (T.coxeterSystem.wordProd Q)) := by
  refine ⟨Set.mapsTo_preimage _ _, fun x₁ hx₁ x₂ _ heq ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := T.bottSamelsonMk_surjective Q x₁
    obtain ⟨q, rfl⟩ := T.bottSamelsonMk_surjective Q x₂
    have hp_cell : T.bottSamelsonTupleProd p ∈ T.bruhatCell (T.coxeterSystem.wordProd Q) := by
      obtain ⟨v, hv, hgv⟩ := T.mk_mem_parabolicSchubertCell_iff.mp hx₁
      have hv1 : v = 1 := by simpa [CoxeterSystem.parabolic_empty] using hv
      rwa [hv1, mul_one] at hgv
    obtain ⟨b, hb⟩ := T.exists_smul_eq_of_isReduced hQ hp_cell heq
    exact (T.bottSamelsonMk_eq_iff.mpr ⟨b, hb⟩).symm
  · have hy_var : y ∈ Set.range (T.bottSamelsonMap Q) := T.range_bottSamelsonMap_of_isReduced hQ ▸
      T.parabolicSchubertCell_subset_parabolicSchubertVariety ∅ _ hy
    obtain ⟨x, rfl⟩ := hy_var; exact ⟨x, hy, rfl⟩

/-! ### Set-theoretic one-to-one / many-to-one loci and $B$-invariant Bruhat paving -/

/-- The **set-theoretic many-to-one locus** of $\mu_Q \colon \mathrm{BS}(Q) \to G / P_\emptyset$:
points $x \in \mathrm{BS}(Q)$ sharing their image with some $x' \neq x$. -/
def bottSamelsonManyToOneLocus (Q : List T.simple) : Set (T.BottSamelson Q) :=
  {x | ∃ x' ≠ x, T.bottSamelsonMap Q x' = T.bottSamelsonMap Q x}

/-- Definitional unfolding of `TauCeti.TitsSystem.bottSamelsonManyToOneLocus`. -/
theorem bottSamelsonManyToOneLocus_def (Q : List T.simple) :
    T.bottSamelsonManyToOneLocus Q =
      {x | ∃ x' ≠ x, T.bottSamelsonMap Q x' = T.bottSamelsonMap Q x} := rfl

/-- Membership characterization for `TauCeti.TitsSystem.bottSamelsonManyToOneLocus`. -/
@[simp, grind =] theorem mem_bottSamelsonManyToOneLocus_iff {Q : List T.simple}
    {x : T.BottSamelson Q} : x ∈ T.bottSamelsonManyToOneLocus Q ↔
      ∃ x' ≠ x, T.bottSamelsonMap Q x' = T.bottSamelsonMap Q x := Iff.rfl

/-- The **set-theoretic one-to-one locus** of $\mu_Q \colon \mathrm{BS}(Q) \to G / P_\emptyset$:
points $x \in \mathrm{BS}(Q)$ uniquely determined by $\mu_Q(x)$. -/
def bottSamelsonOneToOneLocus (Q : List T.simple) : Set (T.BottSamelson Q) :=
  {x | ∀ x', T.bottSamelsonMap Q x' = T.bottSamelsonMap Q x → x' = x}

/-- Definitional unfolding of `TauCeti.TitsSystem.bottSamelsonOneToOneLocus`. -/
theorem bottSamelsonOneToOneLocus_def (Q : List T.simple) :
    T.bottSamelsonOneToOneLocus Q =
      {x | ∀ x', T.bottSamelsonMap Q x' = T.bottSamelsonMap Q x → x' = x} := rfl

/-- Membership characterization for `TauCeti.TitsSystem.bottSamelsonOneToOneLocus`. -/
@[simp, grind =] theorem mem_bottSamelsonOneToOneLocus_iff {Q : List T.simple}
    {x : T.BottSamelson Q} : x ∈ T.bottSamelsonOneToOneLocus Q ↔
      ∀ x', T.bottSamelsonMap Q x' = T.bottSamelsonMap Q x → x' = x := Iff.rfl

/-- The complement of `bottSamelsonOneToOneLocus Q` is `bottSamelsonManyToOneLocus Q`. -/
@[simp, grind =] theorem compl_bottSamelsonOneToOneLocus_eq (Q : List T.simple) :
    (T.bottSamelsonOneToOneLocus Q)ᶜ = T.bottSamelsonManyToOneLocus Q := by
  ext x
  simp only [Set.mem_compl_iff, mem_bottSamelsonOneToOneLocus_iff,
    mem_bottSamelsonManyToOneLocus_iff]; push Not
  exact ⟨fun ⟨x', h1, h2⟩ ↦ ⟨x', h2, h1⟩, fun ⟨x', h1, h2⟩ ↦ ⟨x', h2, h1⟩⟩

/-- `bottSamelsonManyToOneLocus Q` is empty iff `bottSamelsonMap Q` is injective. -/
theorem bottSamelsonManyToOneLocus_eq_empty_iff (Q : List T.simple) :
    T.bottSamelsonManyToOneLocus Q = ∅ ↔ Function.Injective (T.bottSamelsonMap Q) := by
  rw [Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h x₁ x₂ heq ↦ by_contra fun hne ↦ h x₂ ⟨x₁, hne, heq⟩,
    fun h x ⟨x', hne, heq⟩ ↦ hne (h heq)⟩

/-- Left $B$-invariance of `bottSamelsonOneToOneLocus Q` (pointwise). -/
theorem smul_mem_bottSamelsonOneToOneLocus_iff (Q : List T.simple) (b : T.subgroupB)
    {x : T.BottSamelson Q} :
    b • x ∈ T.bottSamelsonOneToOneLocus Q ↔ x ∈ T.bottSamelsonOneToOneLocus Q := by
  have hfwd : ∀ (c : T.subgroupB) {y : T.BottSamelson Q},
      y ∈ T.bottSamelsonOneToOneLocus Q → c • y ∈ T.bottSamelsonOneToOneLocus Q := fun c y hy x' h ↦
    inv_smul_eq_iff.mp (hy _ (by rw [T.bottSamelsonMap_smul, h, T.bottSamelsonMap_smul,
      inv_smul_smul]))
  exact ⟨fun h ↦ by simpa [inv_smul_smul] using hfwd b⁻¹ h, hfwd b⟩

/-- Left $B$-invariance of `bottSamelsonOneToOneLocus Q` as a set. -/
theorem smul_bottSamelsonOneToOneLocus (Q : List T.simple) (b : T.subgroupB) :
    b • T.bottSamelsonOneToOneLocus Q = T.bottSamelsonOneToOneLocus Q := by
  ext x; rw [Set.mem_smul_set_iff_inv_smul_mem, T.smul_mem_bottSamelsonOneToOneLocus_iff]

/-- Left $B$-invariance of `bottSamelsonManyToOneLocus Q` (pointwise). -/
theorem smul_mem_bottSamelsonManyToOneLocus_iff (Q : List T.simple) (b : T.subgroupB)
    {x : T.BottSamelson Q} :
    b • x ∈ T.bottSamelsonManyToOneLocus Q ↔ x ∈ T.bottSamelsonManyToOneLocus Q := by
  rw [← T.compl_bottSamelsonOneToOneLocus_eq, Set.mem_compl_iff, Set.mem_compl_iff,
    T.smul_mem_bottSamelsonOneToOneLocus_iff]

/-- Left $B$-invariance of `bottSamelsonManyToOneLocus Q` as a set. -/
theorem smul_bottSamelsonManyToOneLocus (Q : List T.simple) (b : T.subgroupB) :
    b • T.bottSamelsonManyToOneLocus Q = T.bottSamelsonManyToOneLocus Q := by
  ext x; rw [Set.mem_smul_set_iff_inv_smul_mem, T.smul_mem_bottSamelsonManyToOneLocus_iff]

/-- Left $B$-invariance of `T.bottSamelsonMap Q '' T.bottSamelsonManyToOneLocus Q` (pointwise). -/
theorem smul_mem_image_bottSamelsonManyToOneLocus_iff (Q : List T.simple) (b : T.subgroupB)
    {y : G ⧸ T.standardParabolic ∅} :
    b • y ∈ T.bottSamelsonMap Q '' T.bottSamelsonManyToOneLocus Q ↔
      y ∈ T.bottSamelsonMap Q '' T.bottSamelsonManyToOneLocus Q := by
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨b⁻¹ • x, (T.smul_mem_bottSamelsonManyToOneLocus_iff Q b⁻¹).mpr hx,
      by rw [T.bottSamelsonMap_smul, hxy, inv_smul_smul]⟩,
    fun ⟨x, hx, hxy⟩ ↦ ⟨b • x, (T.smul_mem_bottSamelsonManyToOneLocus_iff Q b).mpr hx,
      by rw [T.bottSamelsonMap_smul, hxy]⟩⟩

/-- Left $B$-invariance of `T.bottSamelsonMap Q '' T.bottSamelsonManyToOneLocus Q` as a set. -/
theorem smul_image_bottSamelsonManyToOneLocus (Q : List T.simple) (b : T.subgroupB) :
    b • (T.bottSamelsonMap Q '' T.bottSamelsonManyToOneLocus Q) =
      T.bottSamelsonMap Q '' T.bottSamelsonManyToOneLocus Q := by
  ext y; rw [Set.mem_smul_set_iff_inv_smul_mem, T.smul_mem_image_bottSamelsonManyToOneLocus_iff]

/-- For reduced $Q$, the image of `bottSamelsonManyToOneLocus Q` is disjoint from the open Schubert
cell $C_{\pi(Q)}^{P_\emptyset}$. -/
theorem disjoint_image_bottSamelsonManyToOneLocus_parabolicSchubertCell {Q : List T.simple}
    (hQ : T.coxeterSystem.IsReduced Q) :
    Disjoint (T.bottSamelsonMap Q '' T.bottSamelsonManyToOneLocus Q)
      (T.parabolicSchubertCell ∅ (T.coxeterSystem.wordProd Q)) := by
  refine Set.disjoint_left.mpr fun y ⟨x, ⟨x', hne, hxeq⟩, hxy⟩ hy ↦ hne ?_
  exact (T.bijOn_bottSamelsonMap_parabolicSchubertCell hQ).injOn
    (show T.bottSamelsonMap Q x' ∈ _ by rw [hxeq, hxy]; exact hy)
    (show T.bottSamelsonMap Q x ∈ _ by rwa [hxy]) hxeq

/-- The Borel subgroup $B$ acts transitively by left translation on every parabolic Schubert cell
$C_w^{P_J} \subseteq G / P_J$. -/
theorem exists_smul_eq_of_mem_parabolicSchubertCell {J : Set T.simple} {w : T.WeylGroup}
    {x y : G ⧸ T.standardParabolic J} (hx : x ∈ T.parabolicSchubertCell J w)
    (hy : y ∈ T.parabolicSchubertCell J w) : ∃ b : T.subgroupB, b • x = y := by
  obtain ⟨g₁, hg₁, rfl⟩ := hx; obtain ⟨g₂, hg₂, rfl⟩ := hy
  obtain ⟨n, -, hn⟩ := T.exists_mem_bruhatCell w
  have hcell : T.bruhatCell w = DoubleCoset.doubleCoset (n : G) T.subgroupB T.subgroupB :=
    T.bruhatCell_eq_doubleCoset hn
  rw [hcell, DoubleCoset.mem_doubleCoset] at hg₁ hg₂
  obtain ⟨b₁, hb₁, b₁', hb₁', rfl⟩ := hg₁; obtain ⟨b₂, hb₂, b₂', hb₂', rfl⟩ := hg₂
  refine ⟨⟨b₂ * b₁⁻¹, mul_mem hb₂ (inv_mem hb₁)⟩, ?_⟩
  change QuotientGroup.mk ((b₂ * b₁⁻¹) * (b₁ * (n : G) * b₁')) =
    QuotientGroup.mk (b₂ * (n : G) * b₂')
  rw [QuotientGroup.eq]
  have hmul : ((b₂ * b₁⁻¹) * (b₁ * (n : G) * b₁'))⁻¹ * (b₂ * (n : G) * b₂') = b₁'⁻¹ * b₂' := by
    group
  rw [hmul]; exact T.subgroupB_le_standardParabolic J (mul_mem (inv_mem hb₁') hb₂')

/-- Every left-$B$-invariant subset $E \subseteq G / P_J$ is the union of the parabolic Schubert
cells $C_w^{P_J}$ that it meets. -/
theorem eq_biUnion_parabolicSchubertCell_of_smul_invariant {J : Set T.simple}
    {E : Set (G ⧸ T.standardParabolic J)}
    (hE : ∀ (b : T.subgroupB) {x : G ⧸ T.standardParabolic J}, x ∈ E → b • x ∈ E) :
    E = ⋃ w ∈ {w : T.WeylGroup | (T.parabolicSchubertCell J w ∩ E).Nonempty},
      T.parabolicSchubertCell J w := by
  ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  refine ⟨fun hx ↦ ?_, fun ⟨w, ⟨y, hyw, hyE⟩, hxw⟩ ↦ ?_⟩
  · obtain ⟨w, hxw⟩ := Set.mem_iUnion.mp (T.iUnion_parabolicSchubertCell_eq_univ J ▸ Set.mem_univ x)
    exact ⟨w.1, ⟨x, hxw, hx⟩, hxw⟩
  · obtain ⟨b, rfl⟩ := T.exists_smul_eq_of_mem_parabolicSchubertCell hyw hxw; exact hE b hyE

/-- A left-$B$-invariant subset $E \subseteq G / P_\emptyset$ whose set of met Bruhat cells is
downward closed in Bruhat order is the union of the corresponding Schubert varieties
$X_w^{P_\emptyset}$. -/
theorem eq_biUnion_parabolicSchubertVariety_of_smul_invariant
    {E : Set (G ⧸ T.standardParabolic ∅)}
    (hE : ∀ (b : T.subgroupB) {x : G ⧸ T.standardParabolic ∅}, x ∈ E → b • x ∈ E)
    (hdown : ∀ {u w : T.WeylGroup}, T.coxeterSystem.BruhatLE u w →
      (T.parabolicSchubertCell ∅ w ∩ E).Nonempty → (T.parabolicSchubertCell ∅ u ∩ E).Nonempty) :
    E = ⋃ w ∈ {w : T.WeylGroup | (T.parabolicSchubertCell ∅ w ∩ E).Nonempty},
      T.parabolicSchubertVariety ∅ w := by
  have hpave := T.eq_biUnion_parabolicSchubertCell_of_smul_invariant hE
  refine Set.Subset.antisymm (Set.Subset.trans (le_of_eq hpave) (Set.iUnion₂_mono fun w _ ↦
      T.parabolicSchubertCell_subset_parabolicSchubertVariety ∅ w))
    (Set.iUnion₂_subset fun w hw x hx ↦ ?_)
  obtain ⟨u, -, hle, hxu⟩ := T.mem_parabolicSchubertVariety_iff.mp hx
  have hmin : T.coxeterSystem.minimalCosetRep ∅ w = w := by
    have hmem := T.coxeterSystem.inv_mul_minimalCosetRep_mem ∅ w
    rw [CoxeterSystem.parabolic_empty, Subgroup.mem_bot] at hmem
    exact (eq_of_inv_mul_eq_one hmem).symm
  rw [hmin] at hle; rw [hpave]; exact Set.mem_biUnion (hdown hle hw) hxu

/-- $\mu_Q$ is injective on $\mu_Q^{-1}(S)$ whenever $S$ is disjoint from the image of the
many-to-one locus of $\mu_Q$. -/
theorem injOn_bottSamelsonMap_of_disjoint_image_manyToOneLocus (Q : List T.simple)
    {S : Set (G ⧸ T.standardParabolic ∅)}
    (hdisj : Disjoint S (T.bottSamelsonMap Q '' T.bottSamelsonManyToOneLocus Q)) :
    Set.InjOn (T.bottSamelsonMap Q) ((T.bottSamelsonMap Q) ⁻¹' S) := fun x₁ hx₁ x₂ _ heq ↦
  by_contra fun hne ↦ Set.disjoint_left.mp hdisj hx₁ ⟨x₁, ⟨x₂, Ne.symm hne, heq.symm⟩, rfl⟩

/-- $\mu_Q$ restricts to a bijection $\mu_Q^{-1}(S) \to S$ whenever $S \subseteq \mathrm{im}(\mu_Q)$
is disjoint from the image of the many-to-one locus of $\mu_Q$. -/
theorem bijOn_bottSamelsonMap_of_disjoint_image_manyToOneLocus (Q : List T.simple)
    {S : Set (G ⧸ T.standardParabolic ∅)}
    (hsub : S ⊆ Set.range (T.bottSamelsonMap Q))
    (hdisj : Disjoint S (T.bottSamelsonMap Q '' T.bottSamelsonManyToOneLocus Q)) :
    Set.BijOn (T.bottSamelsonMap Q) ((T.bottSamelsonMap Q) ⁻¹' S) S :=
  ⟨Set.mapsTo_preimage _ _, T.injOn_bottSamelsonMap_of_disjoint_image_manyToOneLocus Q hdisj,
    fun _ hy ↦ by obtain ⟨x, rfl⟩ := hsub hy; exact ⟨x, hy, rfl⟩⟩

end BottSamelson

/-! ### Concrete `[Nontrivial]` Bott--Samelson witnesses on $\mathrm{GL}_2(\mathbb{Q})$ -/

section Witnesses

/-- Concrete `[Nontrivial]` Bott--Samelson witness on $\mathrm{GL}_2(\mathbb{Q})$: for the unique
simple reflection $s_0$, both $\mathrm{BS}([s_0])$ and $\mathrm{BS}([s_0, s_0])$ are nontrivial
and share the same image, while $[s_0]$ is reduced with $\mu_{[s_0]}$ injective whereas $[s_0, s_0]$
is not reduced and $\mu_{[s_0, s_0]}$ is not injective. -/
theorem gl2RatBottSamelson_witness :
    let T := @TauCeti.glTitsSystem ℚ _ TauCeti.nontrivial_rat_units 1
    let s₀ : T.simple := TauCeti.gl2RatSimple
    Nontrivial (T.BottSamelson [s₀]) ∧ Nontrivial (T.BottSamelson [s₀, s₀]) ∧
      T.coxeterSystem.IsReduced [s₀] ∧ ¬ T.coxeterSystem.IsReduced [s₀, s₀] ∧
      Set.range (T.bottSamelsonMap [s₀]) = Set.range (T.bottSamelsonMap [s₀, s₀]) ∧
      Function.Injective (T.bottSamelsonMap [s₀]) ∧
      ¬ Function.Injective (T.bottSamelsonMap [s₀, s₀]) := by
  have : Nontrivial ℚˣ := TauCeti.nontrivial_rat_units
  let T := TauCeti.glTitsSystem ℚ 1; let s₀ : T.simple := TauCeti.gl2RatSimple
  let n₀ : T.subgroupN := TauCeti.glTitsSystemSimpleRep ℚ 1 0
  have hrep : ∀ s : T.simple, (QuotientGroup.mk n₀ : T.WeylGroup) = s := fun s ↦ by
    obtain ⟨i, hi⟩ := (Set.ext_iff.mp (TauCeti.glTitsSystem_simple ℚ 1) s.1).mp s.2
    have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0; exact hi
  have hred1 : T.coxeterSystem.IsReduced [s₀] := by
    rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_singleton, CoxeterSystem.length_simple,
      List.length_singleton]
  have hnotred2 : ¬ T.coxeterSystem.IsReduced [s₀, s₀] := fun h ↦ by
    have heq := h.eq
    rw [T.coxeterSystem.wordProd_cons, T.coxeterSystem.wordProd_singleton,
      T.coxeterSystem.simple_mul_simple_self, T.coxeterSystem.length_one] at heq; simp at heq
  have hne1 : T.bottSamelsonSubwordPt (fun _ ↦ n₀) hrep [s₀] (fun _ ↦ false) ≠
      T.bottSamelsonSubwordPt (fun _ ↦ n₀) hrep [s₀] (fun _ ↦ true) := fun h ↦
    Bool.false_ne_true (congrFun (T.bottSamelsonSubwordPt_injective (fun _ ↦ n₀) hrep [s₀] h) 0)
  have hne2 : T.bottSamelsonSubwordPt (fun _ ↦ n₀) hrep [s₀, s₀] (fun _ ↦ false) ≠
      T.bottSamelsonSubwordPt (fun _ ↦ n₀) hrep [s₀, s₀] (fun _ ↦ true) := fun h ↦
    Bool.false_ne_true (congrFun (T.bottSamelsonSubwordPt_injective (fun _ ↦ n₀) hrep [s₀, s₀] h) 0)
  refine ⟨⟨_, _, hne1⟩, ⟨_, _, hne2⟩, hred1, hnotred2, ?_, ?_, ?_⟩
  · rw [T.range_bottSamelsonMap, T.range_bottSamelsonMap,
      T.coxeterSystem.demazureProd_cons_cons_self]
  · intro x₁ x₂ hmap
    obtain ⟨p, rfl⟩ := T.bottSamelsonMk_surjective [s₀] x₁
    obtain ⟨q, rfl⟩ := T.bottSamelsonMk_surjective [s₀] x₂
    let G₂ := Matrix.GeneralLinearGroup (Fin 2) ℚ
    have hmem : (p 0 : G₂)⁻¹ * (q 0 : G₂) ∈ T.subgroupB := by
      rw [T.bottSamelsonMap_mk, T.bottSamelsonMap_mk] at hmap
      have heq := QuotientGroup.eq.mp hmap
      rw [T.standardParabolic_empty, T.bottSamelsonTupleProd_def,
        T.bottSamelsonTupleProd_def] at heq; simpa [List.ofFn_succ] using heq
    refine T.bottSamelsonMk_eq_iff.mpr ⟨fun _ ↦ ⟨(p 0 : _)⁻¹ * (q 0 : _), hmem⟩,
      T.bottSamelsonTuple_ext fun k ↦ ?_⟩
    have hk0 : k = 0 := Fin.ext (by have := k.isLt; simp at *)
    subst hk0; rw [T.bottSamelsonTuple_smul_apply]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, one_mul, Subgroup.coe_inv]
    change (q 0 : G₂) * ((p 0 : G₂)⁻¹ * (q 0 : G₂))⁻¹ = _; group
  · intro hinj; apply hne2; apply hinj
    rw [bottSamelsonSubwordPt_def, bottSamelsonSubwordPt_def, T.bottSamelsonMap_mk,
      T.bottSamelsonMap_mk, QuotientGroup.eq, T.standardParabolic_empty,
      T.bottSamelsonTupleProd_def, T.bottSamelsonTupleProd_def]
    let G₂ := Matrix.GeneralLinearGroup (Fin 2) ℚ
    have h0 : (List.ofFn fun i : Fin ([s₀, s₀] : List T.simple).length ↦
        (T.bottSamelsonSubwordTuple (fun _ ↦ n₀) hrep [s₀, s₀] (fun _ ↦ false) i : G₂)).prod = 1 :=
      by simp [List.ofFn_succ]
    have h1 : (List.ofFn fun i : Fin ([s₀, s₀] : List T.simple).length ↦
        (T.bottSamelsonSubwordTuple (fun _ ↦ n₀) hrep [s₀, s₀] (fun _ ↦ true) i : G₂)).prod =
        (n₀ : G₂) * (n₀ : G₂) := by simp [List.ofFn_succ]
    rw [h0, h1, inv_one, one_mul]
    have hmk_sq : (QuotientGroup.mk (n₀ * n₀) : T.WeylGroup) = 1 := by
      rw [QuotientGroup.mk_mul, hrep s₀, ← T.coxeterSystem_simple s₀,
        T.coxeterSystem.simple_mul_simple_self]
    simpa [T.mem_intersection] using (QuotientGroup.eq_one_iff _).mp hmk_sq

/-- On $\mathrm{GL}_2(\mathbb{Q})$, `bottSamelsonManyToOneLocus [s₀]` is empty whereas
`bottSamelsonManyToOneLocus [s₀, s₀]` is nonempty. -/
theorem gl2RatBottSamelsonManyToOneLocus_witness :
    let T := @TauCeti.glTitsSystem ℚ _ TauCeti.nontrivial_rat_units 1
    let s₀ : T.simple := TauCeti.gl2RatSimple
    T.bottSamelsonManyToOneLocus [s₀] = ∅ ∧ (T.bottSamelsonManyToOneLocus [s₀, s₀]).Nonempty := by
  have ⟨_, _, _, _, _, hinj, hnotinj⟩ := gl2RatBottSamelson_witness
  exact ⟨(bottSamelsonManyToOneLocus_eq_empty_iff _ _).mpr hinj,
    Set.nonempty_iff_ne_empty.mpr (mt (bottSamelsonManyToOneLocus_eq_empty_iff _ _).mp hnotinj)⟩

end Witnesses
end TauCeti.TitsSystem

/-! ### Scheme-theoretic one-to-one locus, equivariant invariance, and pullback isomorphisms -/

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory Limits MorphismProperty

section OneToOneLocus

variable {X Y Z : Scheme.{u}}

/-- The **one-to-one locus** `f.oneToOneLocus := f ⁻¹ᵁ f.maxIsoOpen` of `f : X ⟶ Y`. -/
def oneToOneLocus (f : X ⟶ Y) : X.Opens := f ⁻¹ᵁ f.maxIsoOpen

/-- Definitional unfolding of `Scheme.Hom.oneToOneLocus`. -/
theorem oneToOneLocus_def (f : X ⟶ Y) : f.oneToOneLocus = f ⁻¹ᵁ f.maxIsoOpen := rfl

/-- A point `x : X` lies in `f.oneToOneLocus` if and only if `f x ∈ f.maxIsoOpen`. -/
@[simp, grind =] theorem mem_oneToOneLocus_iff (f : X ⟶ Y) {x : X} :
    x ∈ f.oneToOneLocus ↔ f x ∈ f.maxIsoOpen := Iff.rfl

/-- The restriction `f ∣_ f.maxIsoOpen : f.oneToOneLocus ⟶ f.maxIsoOpen` is an isomorphism. -/
theorem isIso_morphismRestrict_oneToOneLocus (f : X ⟶ Y) :
    IsIso (show f.oneToOneLocus.toScheme ⟶ f.maxIsoOpen.toScheme from f ∣_ f.maxIsoOpen) :=
  f.isIso_morphismRestrict_maxIsoOpen

/-- The complement of `f.oneToOneLocus` in `X` is `f.exceptionalLocus`. -/
@[simp, grind =] theorem compl_oneToOneLocus_eq_exceptionalLocus (f : X ⟶ Y) :
    (f.oneToOneLocus : Set X)ᶜ = f.exceptionalLocus := rfl

/-- For an isomorphism of schemes, the one-to-one locus is the whole source `⊤`. -/
@[simp, grind =] theorem oneToOneLocus_eq_top_of_isIso (f : X ⟶ Y) [IsIso f] :
    f.oneToOneLocus = ⊤ := by
  rw [oneToOneLocus_def, f.maxIsoOpen_eq_top_iff.mpr ‹_›, f.preimage_top]

/-- The open immersion `f.oneToOneLocus.ι ≫ f : f.oneToOneLocus ⟶ Y`. -/
instance isOpenImmersion_oneToOneLocus_ι_comp (f : X ⟶ Y) :
    IsOpenImmersion (f.oneToOneLocus.ι ≫ f) := by
  rw [oneToOneLocus_def, ← morphismRestrict_ι f f.maxIsoOpen]
  exact IsOpenImmersion.comp (f ∣_ f.maxIsoOpen) f.maxIsoOpen.ι

/-- Functorial transport of `maxIsoOpen` across a commuting square of scheme isomorphisms. -/
theorem maxIsoOpen_of_iso {X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (eX : X' ≅ X) (eY : Y' ≅ Y) (hcomm : f' ≫ eY.hom = eX.hom ≫ f) :
    eY.hom ⁻¹ᵁ f.maxIsoOpen = f'.maxIsoOpen := by
  have hle : ∀ {A B A' B' : Scheme.{u}} {g : A ⟶ B} {g' : A' ⟶ B'}
      (a : A' ≅ A) (b : B' ≅ B), g' ≫ b.hom = a.hom ≫ g →
      b.hom ⁻¹ᵁ g.maxIsoOpen ≤ g'.maxIsoOpen := by
    intro A B A' B' g g' a b hsq; rw [g'.le_maxIsoOpen_iff]
    have ha : IsIso (a.hom ∣_ (g ⁻¹ᵁ g.maxIsoOpen)) := a.hom.le_maxIsoOpen_iff.mp
      (by rw [a.hom.maxIsoOpen_eq_top_iff.mpr inferInstance]; exact le_top)
    have hb : IsIso (b.hom ∣_ g.maxIsoOpen) := b.hom.le_maxIsoOpen_iff.mp
      (by rw [b.hom.maxIsoOpen_eq_top_iff.mpr inferInstance]; exact le_top)
    have hcomp : IsIso ((g' ≫ b.hom) ∣_ g.maxIsoOpen) := by
      rw [hsq, morphismRestrict_comp]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ ha g.isIso_morphismRestrict_maxIsoOpen
    rw [morphismRestrict_comp] at hcomp
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (g' ∣_ (b.hom ⁻¹ᵁ g.maxIsoOpen))
      (b.hom ∣_ g.maxIsoOpen) hb hcomp
  refine le_antisymm (hle eX eY hcomm) ?_
  have hcomm_inv : f ≫ eY.inv = eX.inv ≫ f' := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hcomm, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hpre : eY.hom ⁻¹ᵁ (eY.inv ⁻¹ᵁ f'.maxIsoOpen) ≤ eY.hom ⁻¹ᵁ f.maxIsoOpen :=
    eY.hom.preimage_mono (hle eX.symm eY.symm hcomm_inv)
  rwa [← Scheme.Hom.comp_preimage, Iso.hom_inv_id, Scheme.Hom.id_preimage] at hpre

/-- **Equivariant invariance of `maxIsoOpen`** under intertwining scheme automorphisms. -/
theorem maxIsoOpen_equivariant (f : X ⟶ Y) (gX : X ≅ X) (gY : Y ≅ Y)
    (hcomm : gX.hom ≫ f = f ≫ gY.hom) : gY.hom ⁻¹ᵁ f.maxIsoOpen = f.maxIsoOpen :=
  maxIsoOpen_of_iso gX gY hcomm.symm

/-- **Equivariant invariance of `oneToOneLocus`** under intertwining scheme automorphisms. -/
theorem oneToOneLocus_equivariant (f : X ⟶ Y) (gX : X ≅ X) (gY : Y ≅ Y)
    (hcomm : gX.hom ≫ f = f ≫ gY.hom) : gX.hom ⁻¹ᵁ f.oneToOneLocus = f.oneToOneLocus := by
  rw [oneToOneLocus_def, ← Scheme.Hom.comp_preimage, hcomm, Scheme.Hom.comp_preimage,
    f.maxIsoOpen_equivariant gX gY hcomm]

/-- **Equivariant invariance of `exceptionalLocus`** under intertwining scheme automorphisms. -/
theorem exceptionalLocus_equivariant (f : X ⟶ Y) (gX : X ≅ X) (gY : Y ≅ Y)
    (hcomm : gX.hom ≫ f = f ≫ gY.hom) : gX.hom ⁻¹' f.exceptionalLocus = f.exceptionalLocus := by
  rw [← f.compl_oneToOneLocus_eq_exceptionalLocus, Set.preimage_compl]
  exact congrArg (fun U : X.Opens ↦ (U : Set X)ᶜ) (f.oneToOneLocus_equivariant gX gY hcomm)

/-- **Equivariant invariance of the image of the many-to-one locus** under intertwining
automorphisms. -/
theorem image_exceptionalLocus_equivariant (f : X ⟶ Y) (gX : X ≅ X) (gY : Y ≅ Y)
    (hcomm : gX.hom ≫ f = f ≫ gY.hom) :
    gY.hom '' (f '' f.exceptionalLocus) = f '' f.exceptionalLocus := by
  have hcomm_inv : gX.inv ≫ f = f ≫ gY.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hcomm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hinv : gX.inv ⁻¹' f.exceptionalLocus = f.exceptionalLocus := by
    simpa only [Iso.symm_hom] using f.exceptionalLocus_equivariant gX.symm gY.symm hcomm_inv
  have himgX : gX.hom '' f.exceptionalLocus = f.exceptionalLocus := by
    ext x; constructor
    · rintro ⟨x', hx', rfl⟩; rw [← hinv, Set.mem_preimage]
      have hc : gX.inv (gX.hom x') = x' := by rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
      rwa [hc]
    · intro hx; refine ⟨gX.inv x, by rwa [← hinv, Set.mem_preimage] at hx, ?_⟩
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
  rw [← Set.image_comp, show (gY.hom ∘ f : X → Y) = (f ≫ gY.hom) from rfl, ← hcomm,
    show ((gX.hom ≫ f : X ⟶ Y) : X → Y) = f ∘ gX.hom from rfl, Set.image_comp, himgX]

/-- For every proper morphism `f : X ⟶ Y`, the image `f '' f.exceptionalLocus` is closed in `Y`. -/
theorem isClosed_image_exceptionalLocus (f : X ⟶ Y) [IsProper f] :
    IsClosed (f '' f.exceptionalLocus) := f.isClosedMap _ f.isClosed_exceptionalLocus

/-- If `ι : Z ⟶ Y` has image contained in `f.maxIsoOpen`, then `pullback.snd f ι` is an
isomorphism of schemes. -/
theorem isIso_pullback_snd_of_range_subset_maxIsoOpen (f : X ⟶ Y) (ι : Z ⟶ Y)
    (hι : Set.range ι ⊆ (f.maxIsoOpen : Set Y)) : IsIso (pullback.snd f ι) := by
  let ι' : Z ⟶ f.maxIsoOpen.toScheme :=
    IsOpenImmersion.lift f.maxIsoOpen.ι ι (by rwa [Scheme.Opens.range_ι])
  have hι'_fac : ι' ≫ f.maxIsoOpen.ι = ι := IsOpenImmersion.lift_fac _ _ _
  have hpb_top : IsPullback (pullback.fst (f ∣_ f.maxIsoOpen) ι')
      (pullback.snd (f ∣_ f.maxIsoOpen) ι') (f ∣_ f.maxIsoOpen) ι' := IsPullback.of_hasPullback _ _
  have hpb_rect : IsPullback (pullback.fst (f ∣_ f.maxIsoOpen) ι' ≫ (f ⁻¹ᵁ f.maxIsoOpen).ι)
      (pullback.snd (f ∣_ f.maxIsoOpen) ι') f ι := by
    simpa only [hι'_fac] using hpb_top.paste_horiz (isPullback_morphismRestrict f f.maxIsoOpen).flip
  have : IsIso (hpb_rect.isoPullback.hom ≫ pullback.snd f ι) := by
    rw [hpb_rect.isoPullback_hom_snd]; exact hpb_top.isIso_snd_of_isIso
  exact IsIso.of_isIso_comp_left hpb_rect.isoPullback.hom (pullback.snd f ι)

/-- **Pullback isomorphism away from the image of the many-to-one locus**: for surjective
`f : X ⟶ Y` and `ι : Z ⟶ Y` disjoint from `f '' f.exceptionalLocus`, `pullback.snd f ι` is an
isomorphism of schemes. -/
theorem isIso_pullback_snd_of_disjoint_image_exceptionalLocus (f : X ⟶ Y) [Surjective f]
    (ι : Z ⟶ Y) (hdisj : Disjoint (Set.range ι) (f '' f.exceptionalLocus)) :
    IsIso (pullback.snd f ι) :=
  f.isIso_pullback_snd_of_range_subset_maxIsoOpen ι fun y hy ↦ by_contra fun hnot ↦ by
    obtain ⟨x, rfl⟩ := f.surjective y; exact Set.disjoint_left.mp hdisj hy ⟨x, hnot, rfl⟩

/-- The canonical isomorphism `pullback f ι ≅ Z` when `f` is surjective and `Set.range ι` is
disjoint from `f '' f.exceptionalLocus`. -/
noncomputable def pullbackIsoOfDisjointImageExceptionalLocus (f : X ⟶ Y) [Surjective f]
    (ι : Z ⟶ Y) (hdisj : Disjoint (Set.range ι) (f '' f.exceptionalLocus)) : pullback f ι ≅ Z :=
  have := f.isIso_pullback_snd_of_disjoint_image_exceptionalLocus ι hdisj
  asIso (pullback.snd f ι)

/-- The forward morphism of `pullbackIsoOfDisjointImageExceptionalLocus` is `pullback.snd f ι`. -/
@[simp, grind =] theorem pullbackIsoOfDisjointImageExceptionalLocus_hom (f : X ⟶ Y) [Surjective f]
    (ι : Z ⟶ Y) (hdisj : Disjoint (Set.range ι) (f '' f.exceptionalLocus)) :
    (f.pullbackIsoOfDisjointImageExceptionalLocus ι hdisj).hom = pullback.snd f ι := rfl

/-- Separation witness for `oneToOneLocus` over $\mathbb{Q}$: `𝟙 (Spec ℚ)` has `oneToOneLocus = ⊤`,
whereas `Spec (ℚ × ℚ) ⟶ Spec ℚ` has `oneToOneLocus = ⊥`. -/
theorem oneToOneLocus_witness :
    oneToOneLocus (𝟙 (Spec (.of ℚ))) = ⊤ ∧
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ)))).oneToOneLocus = ⊥ := by
  refine ⟨oneToOneLocus_eq_top_of_isIso _, ?_⟩
  let φ := CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ))
  let f : Spec (.of (ℚ × ℚ)) ⟶ Spec (.of ℚ) := Spec.map φ
  have hnot_iso : ¬ IsIso f := fun hf ↦ by
    have : IsIso (Scheme.Spec.map φ.op) := hf
    have : IsIso φ.op := isIso_of_fully_faithful Scheme.Spec φ.op
    have : IsIso φ := isIso_of_op φ
    let e : ℚ ≃+* ℚ × ℚ := (asIso φ).commRingCatIsoToRingEquiv
    rcases mul_eq_zero.mp (show e.symm (1, 0) * e.symm (0, 1) = 0 by rw [← map_mul]; simp) with
      h | h <;> exact absurd (congrArg e h) (by simp)
  have hmax_bot : f.maxIsoOpen = ⊥ := by
    by_contra hne; apply hnot_iso; apply f.maxIsoOpen_eq_top_iff.mp
    ext y; simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
    obtain ⟨y₀, hy₀⟩ := Set.nonempty_iff_ne_empty.mpr fun he ↦
      hne (TopologicalSpace.Opens.ext (show (f.maxIsoOpen : Set (Spec (.of ℚ))) = ∅ from he))
    exact (PrimeSpectrum.ext ((@Ideal.eq_bot_of_prime _ _ y.asIdeal y.isPrime).trans
      (@Ideal.eq_bot_of_prime _ _ y₀.asIdeal y₀.isPrime).symm)) ▸ hy₀
  rw [oneToOneLocus_def, hmax_bot]; rfl

end OneToOneLocus
end AlgebraicGeometry.Scheme.Hom
