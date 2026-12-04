module

public import PaperLib.AlgebraicTopology.SimplicialComplex.GroupComplexity
public import PaperLib.AlgebraicTopology.SimplicialComplex.NarrowFilling
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph

/-!
# Bestvina–Mess Bounded Joins, Covolume Bounds, and Connectivity

This module develops the Bestvina–Mess bounded `(m + 1)`-fold join complex
(`SimpleGraph.boundedJoinComplex`) on `V × Fin (m + 1)` together with its dimension bound, diagonal
isometric `G`-action, double barycentric subdivision freeness from trivial vertex stabilizers,
explicit quotient simplicial-volume covolume bound, (under standard Lean axioms) connectivity for `m
= 0, 1`, asymptotic
connectivity predicate (`SimpleGraph.HasBoundedJoinConnectivity`), topological group complexity
upper bounds, and `[Nontrivial]` negative witness.

## Main declarations

- `SimpleGraph.boundedJoinComplex`, `SimpleGraph.boundedJoinComplex_def`,
  `SimpleGraph.mem_boundedJoinComplex_iff`, `SimpleGraph.boundedJoinComplex_mono`,
  `SimpleGraph.dimension_boundedJoinComplex_le`: Bestvina–Mess bounded `(m + 1)`-fold join complex
  on `V × Fin (m + 1)` with pairwise `X`-distance at most `d`.
- `SimpleGraph.boundedJoinMulAction`, `SimpleGraph.sd2BoundedJoinMulAction`,
  `SimpleGraph.isSimplicialAction_boundedJoinComplex`,
  `SimpleGraph.isFreeSimplicialAction_sd2_boundedJoinComplex`,
  `SimpleGraph.enatCard_orbitRel_boundedJoinComplex_le`,
  `SimpleGraph.simplicialVolume_quotient_sd2_boundedJoinComplex_le`: diagonal isometric action,
  double barycentric subdivision freeness from trivial vertex stabilizers, and explicit quotient
  simplicial-volume covolume bound.
- `SimpleGraph.isConnBelow_zero_boundedJoinComplex`,
  `SimpleGraph.isConnBelow_one_boundedJoinComplex`, `SimpleGraph.HasBoundedJoinConnectivity`,
  `SimpleGraph.hasBoundedJoinConnectivity_def`, `SimpleGraph.hasBoundedJoinConnectivity_iff`,
  `SimpleGraph.hasBoundedJoinConnectivity_zero`, `SimpleGraph.hasBoundedJoinConnectivity_one`,
  `SimpleGraph.simplicialComplexity_le_of_boundedJoin`,
  `SimpleGraph.simplicialComplexity_le_of_hasBoundedJoinConnectivity`,
  `SimpleGraph.not_hasBoundedJoinConnectivity_bot_fin_two`: low-dimensional (Lean with standard
  axioms) connectivity,
  connectivity predicate, topological group complexity upper bound, and `[Nontrivial]` negative
  witness.
-/

@[expose] public section

open Finset Set Topology TauCeti TauCeti.SetLike
open scoped ContinuousMap Topology

universe u

namespace SimpleGraph

section BoundedJoin

variable {V : Type*}

/-- The Bestvina–Mess bounded `(m + 1)`-fold join complex `X.boundedJoinComplex m d` on
`V × Fin (m + 1)`: nonempty finite subsets whose vertices occupy pairwise distinct join coordinates
and are pairwise reachable in `X` at graph distance at most `d`. -/
def boundedJoinComplex (X : SimpleGraph V) (m d : ℕ) :
    AbstractSimplicialComplex (V × Fin (m + 1)) where
  faces := {σ : Finset (V × Fin (m + 1)) |
    σ.Nonempty ∧
    (∀ p ∈ σ, ∀ q ∈ σ, p.2 = q.2 → p.1 = q.1) ∧
    (∀ p ∈ σ, ∀ q ∈ σ, X.Reachable p.1 q.1 ∧ X.dist p.1 q.1 ≤ d)}
  isRelLowerSet_faces := fun {_} ⟨hne, hinj, hdist⟩ ↦
    ⟨hne, fun _ hτσ hτ ↦
      ⟨hτ, fun p hp q hq h2 ↦ hinj p (hτσ hp) q (hτσ hq) h2,
        fun p hp q hq ↦ hdist p (hτσ hp) q (hτσ hq)⟩⟩
  singleton_mem p := ⟨Finset.singleton_nonempty p,
    fun a ha b hb _ ↦ by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb],
    fun a ha b hb ↦ by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
      exact ⟨Reachable.refl _, by simp⟩⟩

/-- Definitional unfolding of `SimpleGraph.boundedJoinComplex`. -/
lemma boundedJoinComplex_def (X : SimpleGraph V) (m d : ℕ) :
    (X.boundedJoinComplex m d).faces =
      {σ : Finset (V × Fin (m + 1)) |
        σ.Nonempty ∧
        (∀ p ∈ σ, ∀ q ∈ σ, p.2 = q.2 → p.1 = q.1) ∧
        (∀ p ∈ σ, ∀ q ∈ σ, X.Reachable p.1 q.1 ∧ X.dist p.1 q.1 ≤ d)} := rfl

/-- Membership characterization for `SimpleGraph.boundedJoinComplex`. -/
@[simp, grind =]
theorem mem_boundedJoinComplex_iff (X : SimpleGraph V) (m d : ℕ)
    (σ : Finset (V × Fin (m + 1))) :
    σ ∈ X.boundedJoinComplex m d ↔
      σ.Nonempty ∧
      (∀ p ∈ σ, ∀ q ∈ σ, p.2 = q.2 → p.1 = q.1) ∧
      (∀ p ∈ σ, ∀ q ∈ σ, X.Reachable p.1 q.1 ∧ X.dist p.1 q.1 ≤ d) := Iff.rfl

/-- `SimpleGraph.boundedJoinComplex` is monotone in the distance bound `d`. -/
theorem boundedJoinComplex_mono (X : SimpleGraph V) (m : ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    X.boundedJoinComplex m d₁ ≤ X.boundedJoinComplex m d₂ := fun _ ⟨hne, hinj, hdist⟩ ↦
  ⟨hne, hinj, fun p hp q hq ↦ ⟨(hdist p hp q hq).1, (hdist p hp q hq).2.trans h⟩⟩

/-- The Bestvina–Mess bounded `(m + 1)`-fold join has dimension at most `m`. -/
theorem dimension_boundedJoinComplex_le (X : SimpleGraph V) (m d : ℕ) :
    (X.boundedJoinComplex m d).dimension ≤ (m : WithBot ℕ∞) := by
  rw [AbstractSimplicialComplex.dimension_le_iff]; intro σ hσ
  have hinj : Set.InjOn Prod.snd (σ : Set (V × Fin (m + 1))) := fun p hp q hq h2 ↦
    Prod.ext (hσ.2.1 p hp q hq h2) h2
  have hle : σ.card ≤ m + 1 := by
    classical
    calc σ.card = (σ.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = m + 1 := by simp
  exact_mod_cast (show σ.card - 1 ≤ m by omega)

/-- Diagonal left `G`-action on `V × Fin (m + 1)` acting on the first factor and fixing join
coordinates. -/
@[instance_reducible]
def boundedJoinMulAction (G : Type*) (V : Type*) [Group G] [MulAction G V] (m : ℕ) :
    MulAction G (V × Fin (m + 1)) where
  smul g p := (g • p.1, p.2)
  one_smul p := Prod.ext (one_smul G p.1) rfl
  mul_smul g h p := Prod.ext (mul_smul g h p.1) rfl

/-- An isometric `G`-action on `X` induces a simplicial action on `X.boundedJoinComplex m d` via
`SimpleGraph.boundedJoinMulAction`. -/
theorem isSimplicialAction_boundedJoinComplex (X : SimpleGraph V) (G : Type*) [Group G]
    [MulAction G V] [X.IsIsometricAction G] (m d : ℕ) :
    let _ : MulAction G (V × Fin (m + 1)) := boundedJoinMulAction G V m
    (X.boundedJoinComplex m d).IsSimplicialAction G := by
  let _ : MulAction G (V × Fin (m + 1)) := boundedJoinMulAction G V m
  rw [AbstractSimplicialComplex.isSimplicialAction_iff]; intro g σ hσ
  refine ⟨Finset.Nonempty.map hσ.1, fun _ hp _ hq h2 ↦ ?_, fun _ hp _ hq ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hp; obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hq
    exact congrArg (g • ·) (hσ.2.1 a ha b hb h2)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hp; obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨hr, hdist⟩ := hσ.2.2 a ha b hb
    exact ⟨hr.map (X.mulActionIso (G := G) g).toHom, by
      change X.dist (g • a.1) (g • b.1) ≤ d; simpa [dist_smul] using hdist⟩

/-- Induced left `G`-action on the vertices of the double barycentric subdivision
`sd²(X.boundedJoinComplex m d)` from an isometric `G`-action on `X`. -/
@[instance_reducible]
noncomputable def sd2BoundedJoinMulAction (X : SimpleGraph V) (G : Type*) [Group G]
    [MulAction G V] [X.IsIsometricAction G] (m d : ℕ) :
    MulAction G (Face (X.boundedJoinComplex m d).barycentricSubdivision) :=
  let _ : MulAction G (V × Fin (m + 1)) := boundedJoinMulAction G V m
  have _ : (X.boundedJoinComplex m d).IsSimplicialAction G :=
    isSimplicialAction_boundedJoinComplex X G m d
  let _ : MulAction G (Face (X.boundedJoinComplex m d)) :=
    AbstractSimplicialComplex.faceMulAction (X.boundedJoinComplex m d) G
  have _ : (X.boundedJoinComplex m d).barycentricSubdivision.IsSimplicialAction G :=
    AbstractSimplicialComplex.IsSimplicialAction.barycentricSubdivision
  AbstractSimplicialComplex.faceMulAction (X.boundedJoinComplex m d).barycentricSubdivision G

/-- If `G` acts isometrically on `X` with trivial vertex stabilizers, then `G` acts with trivial
simplex stabilizers on `X.boundedJoinComplex m d`, and hence induces a **free simplicial action**
on its double barycentric subdivision. -/
theorem isFreeSimplicialAction_sd2_boundedJoinComplex (X : SimpleGraph V) (G : Type*) [Group G]
    [MulAction G V] [X.IsIsometricAction G]
    (hfree : ∀ (g : G) (v : V), g • v = v → g = 1) (m d : ℕ) :
    let _ : MulAction G (Face (X.boundedJoinComplex m d).barycentricSubdivision) :=
      sd2BoundedJoinMulAction X G m d
    (X.boundedJoinComplex m d).barycentricSubdivision.barycentricSubdivision.IsFreeSimplicialAction
      G := by
  let _ : MulAction G (V × Fin (m + 1)) := boundedJoinMulAction G V m
  have _ : (X.boundedJoinComplex m d).IsSimplicialAction G :=
    isSimplicialAction_boundedJoinComplex X G m d
  refine AbstractSimplicialComplex.IsSimplicialAction.isFreeSimplicialAction_sd2
    (K := X.boundedJoinComplex m d) (G := G) fun g σ hσ hstab ↦ ?_
  obtain ⟨p, hp⟩ := hσ.1
  have hgp : g • p ∈ σ := hstab ▸ Finset.mem_map.mpr ⟨p, hp, rfl⟩
  exact hfree g p.1 (hσ.2.1 (g • p) hgp p hp rfl)

/-- Orbit-count upper bound on the faces of `X.boundedJoinComplex m d` in terms of the uniform
`d`-ball cardinality bound `B` and `ENat.card (V / G)`. -/
theorem enatCard_orbitRel_boundedJoinComplex_le (X : SimpleGraph V) (G : Type*) [Group G]
    [MulAction G V] [X.IsIsometricAction G] {m d B : ℕ}
    (hball : ∀ v : V, ENat.card {w : V // X.Reachable v w ∧ X.dist v w ≤ d} ≤ (B : ℕ∞)) :
    let _ : MulAction G (V × Fin (m + 1)) := boundedJoinMulAction G V m
    have _ : (X.boundedJoinComplex m d).IsSimplicialAction G :=
      isSimplicialAction_boundedJoinComplex X G m d
    let _ : MulAction G (X.boundedJoinComplex m d).faces :=
      AbstractSimplicialComplex.faceMulAction (X.boundedJoinComplex m d) G
    ENat.card (MulAction.orbitRel.Quotient G (X.boundedJoinComplex m d).faces) ≤
      (((B + 1) ^ (m + 1) : ℕ) : ℕ∞) * ENat.card (MulAction.orbitRel.Quotient G V) := by
  let _ : MulAction G (V × Fin (m + 1)) := boundedJoinMulAction G V m
  have _ : (X.boundedJoinComplex m d).IsSimplicialAction G :=
    isSimplicialAction_boundedJoinComplex X G m d
  let _ : MulAction G (X.boundedJoinComplex m d).faces :=
    AbstractSimplicialComplex.faceMulAction (X.boundedJoinComplex m d) G
  classical
  let ball (v : V) := {w : V // X.Reachable v w ∧ X.dist v w ≤ d}
  have hfinBall : ∀ v : V, Finite (ball v) := fun v ↦
    ENat.card_lt_top.mp ((hball v).trans_lt (ENat.natCast_lt_top B))
  let ballEquiv (v : V) : ball v ↪ Fin B :=
    let _ : Fintype (ball v) := Fintype.ofFinite (ball v)
    have hle : Fintype.card (ball v) ≤ B := by
      have h := hball v; rw [ENat.card_eq_coe_fintype_card] at h; exact Nat.cast_le.mp h
    (Fintype.equivFin (ball v)).toEmbedding.trans (Fin.castLEEmb hle)
  let qvOf (q : MulAction.orbitRel.Quotient G (X.boundedJoinComplex m d).faces) :
      MulAction.orbitRel.Quotient G V :=
    AbstractSimplicialComplex.orbitQuotMk G q.out.2.1.choose.1
  let gOf (q : MulAction.orbitRel.Quotient G (X.boundedJoinComplex m d).faces) : G :=
    (Quotient.exact (Quotient.out_eq (qvOf q))).choose
  have hgOf : ∀ q, gOf q • q.out.2.1.choose.1 = (qvOf q).out := fun q ↦
    (Quotient.exact (Quotient.out_eq (qvOf q))).choose_spec
  let σShift (q : MulAction.orbitRel.Quotient G (X.boundedJoinComplex m d).faces) :
      Face (X.boundedJoinComplex m d) := gOf q • q.out
  have hmem_ball : ∀ q, ∀ p ∈ (σShift q).1,
      X.Reachable (qvOf q).out p.1 ∧ X.dist (qvOf q).out p.1 ≤ d := fun q p hp ↦ by
    have h0 : gOf q • q.out.2.1.choose ∈ (σShift q).1 :=
      Finset.mem_map.mpr ⟨q.out.2.1.choose, q.out.2.1.choose_spec, rfl⟩
    have hd' := (σShift q).2.2.2 (gOf q • q.out.2.1.choose) h0 p hp
    rwa [show (gOf q • q.out.2.1.choose).1 = (qvOf q).out from hgOf q] at hd'
  let code (q : MulAction.orbitRel.Quotient G (X.boundedJoinComplex m d).faces) :
      Fin (m + 1) → Option (Fin B) := fun j ↦
    if h : ∃ p ∈ (σShift q).1, p.2 = j then
      some (ballEquiv (qvOf q).out ⟨h.choose.1, hmem_ball q h.choose h.choose_spec.1⟩)
    else none
  have hcode_pos : ∀ q j (h : ∃ p ∈ (σShift q).1, p.2 = j),
      code q j = some (ballEquiv (qvOf q).out ⟨h.choose.1, hmem_ball q h.choose h.choose_spec.1⟩) :=
    fun q j h ↦ by dsimp only [code]; split_ifs; rfl
  have hcode_neg : ∀ q j, ¬ (∃ p ∈ (σShift q).1, p.2 = j) → code q j = none :=
    fun q j h ↦ by dsimp only [code]; split_ifs; rfl
  have hsub_of_code : ∀ q₁ q₂, qvOf q₁ = qvOf q₂ → code q₁ = code q₂ →
      (σShift q₁).1 ⊆ (σShift q₂).1 := by
    intro q₁ q₂ hqv hcode ⟨w, j⟩ h1
    have hj := congrFun hcode j
    have hex1 : ∃ p ∈ (σShift q₁).1, p.2 = j := ⟨(w, j), h1, rfl⟩
    rw [hcode_pos q₁ j hex1] at hj
    by_cases hex2 : ∃ p ∈ (σShift q₂).1, p.2 = j
    · rw [hcode_pos q₂ j hex2] at hj
      have hsome := Option.some.inj hj
      have hw1 : hex1.choose = (w, j) :=
        Prod.ext ((σShift q₁).2.2.1 _ hex1.choose_spec.1 _ h1 hex1.choose_spec.2) hex1.choose_spec.2
      have hball_eq : hex1.choose.1 = hex2.choose.1 := by
        have hcast : ∀ (v₁ v₂ : V) (hv : v₁ = v₂) (a : ball v₁) (b : ball v₂),
            ballEquiv v₁ a = ballEquiv v₂ b → a.1 = b.1 := by
          rintro _ _ rfl a b h; exact congrArg Subtype.val ((ballEquiv _).injective h)
        exact hcast (qvOf q₁).out (qvOf q₂).out (congrArg Quotient.out hqv) _ _ hsome
      have hw2 : hex2.choose = (w, j) :=
        Prod.ext (hball_eq.symm.trans (congrArg Prod.fst hw1)) hex2.choose_spec.2
      exact hw2 ▸ hex2.choose_spec.1
    · rw [hcode_neg q₂ j hex2] at hj
      exact absurd hj (Option.some_ne_none _)
  let inj : MulAction.orbitRel.Quotient G (X.boundedJoinComplex m d).faces →
      MulAction.orbitRel.Quotient G V × (Fin (m + 1) → Option (Fin B)) := fun q ↦ ⟨qvOf q, code q⟩
  have hinj : Function.Injective inj := fun q₁ q₂ h ↦ by
    have hqv : qvOf q₁ = qvOf q₂ := congrArg Prod.fst h
    have hcode : code q₁ = code q₂ := congrArg Prod.snd h
    have hshift : σShift q₁ = σShift q₂ :=
      Subtype.ext (Finset.Subset.antisymm (hsub_of_code q₁ q₂ hqv hcode)
        (hsub_of_code q₂ q₁ hqv.symm hcode.symm))
    have hrel : Quotient.mk (MulAction.orbitRel G (X.boundedJoinComplex m d).faces) q₁.out =
        Quotient.mk (MulAction.orbitRel G (X.boundedJoinComplex m d).faces) q₂.out := by
      refine Quotient.sound ⟨(gOf q₁)⁻¹ * gOf q₂, ?_⟩
      change ((gOf q₁)⁻¹ * gOf q₂) • q₂.out = q₁.out
      rw [mul_smul, ← show σShift q₂ = gOf q₂ • q₂.out from rfl, ← hshift]
      simp [σShift]
    simpa only [Quotient.out_eq] using hrel
  refine (ENat.card_le_card_of_injective hinj).trans ?_
  rw [ENat.card_prod, mul_comm, ENat.card_eq_coe_fintype_card, Fintype.card_fun,
    Fintype.card_option, Fintype.card_fin, Fintype.card_fin]

/-- **Bounded-Join Double-Subdivision Covolume Bound**: under a vertex-free isometric `G`-action on
`X` with uniform `d`-ball cardinality bound `B`, the simplicial volume of the quotient of the
double barycentric subdivision `sd²(X.boundedJoinComplex m d) / G` is bounded by
`(2 ^ 2 ^ (m + 1)) ^ 2 * (B + 1) ^ (m + 1) * ENat.card (V / G)`. -/
theorem simplicialVolume_quotient_sd2_boundedJoinComplex_le (X : SimpleGraph V) (G : Type*)
    [Group G] [MulAction G V] [X.IsIsometricAction G]
    (hfree : ∀ (g : G) (v : V), g • v = v → g = 1) {m d B : ℕ}
    (hball : ∀ v : V, ENat.card {w : V // X.Reachable v w ∧ X.dist v w ≤ d} ≤ (B : ℕ∞)) :
    let _ : MulAction G (Face (X.boundedJoinComplex m d).barycentricSubdivision) :=
      sd2BoundedJoinMulAction X G m d
    ((X.boundedJoinComplex m d).barycentricSubdivision.barycentricSubdivision.quotient
      G).simplicialVolume ≤
      ((2 ^ 2 ^ (m + 1) : ℕ) : ℕ∞) ^ 2 * (((B + 1) ^ (m + 1) : ℕ) : ℕ∞) *
        ENat.card (MulAction.orbitRel.Quotient G V) := by
  let _ : MulAction G (V × Fin (m + 1)) := boundedJoinMulAction G V m
  have _ : (X.boundedJoinComplex m d).IsSimplicialAction G :=
    isSimplicialAction_boundedJoinComplex X G m d
  let _ : MulAction G (Face (X.boundedJoinComplex m d)) :=
    AbstractSimplicialComplex.faceMulAction (X.boundedJoinComplex m d) G
  have _ : (X.boundedJoinComplex m d).barycentricSubdivision.IsSimplicialAction G :=
    AbstractSimplicialComplex.IsSimplicialAction.barycentricSubdivision
  let _ : MulAction G (Face (X.boundedJoinComplex m d).barycentricSubdivision) :=
    sd2BoundedJoinMulAction X G m d
  let sd2 := (X.boundedJoinComplex m d).barycentricSubdivision.barycentricSubdivision
  have _ : sd2.IsFreeSimplicialAction G :=
    isFreeSimplicialAction_sd2_boundedJoinComplex X G hfree m d
  let _ : MulAction G sd2.faces := AbstractSimplicialComplex.faceMulAction sd2 G
  have hdim0 := dimension_boundedJoinComplex_le X m d
  have hdim1 := AbstractSimplicialComplex.dimension_barycentricSubdivision_le hdim0
  have hvol_eq : (sd2.quotient G).simplicialVolume =
      ENat.card (MulAction.orbitRel.Quotient G sd2.faces) := by
    rw [AbstractSimplicialComplex.simplicialVolume_def]
    exact ENat.card_congr (sd2.quotientFacesEquiv G)
  have hsd2 :=
    AbstractSimplicialComplex.enatCard_orbitRel_barycentricSubdivision_le
      (K := (X.boundedJoinComplex m d).barycentricSubdivision) (G := G) hdim1
  have hsd1 :=
    AbstractSimplicialComplex.enatCard_orbitRel_barycentricSubdivision_le
      (K := X.boundedJoinComplex m d) (G := G) hdim0
  have h0 := enatCard_orbitRel_boundedJoinComplex_le X G (m := m) hball
  dsimp only
  rw [hvol_eq]
  calc ENat.card (MulAction.orbitRel.Quotient G sd2.faces)
      ≤ ((2 ^ 2 ^ (m + 1) : ℕ) : ℕ∞) * ENat.card (MulAction.orbitRel.Quotient G
          (X.boundedJoinComplex m d).barycentricSubdivision.faces) := hsd2
    _ ≤ ((2 ^ 2 ^ (m + 1) : ℕ) : ℕ∞) * (((2 ^ 2 ^ (m + 1) : ℕ) : ℕ∞) *
          ENat.card (MulAction.orbitRel.Quotient G (X.boundedJoinComplex m d).faces)) :=
        mul_le_mul_right hsd1 _
    _ ≤ ((2 ^ 2 ^ (m + 1) : ℕ) : ℕ∞) * (((2 ^ 2 ^ (m + 1) : ℕ) : ℕ∞) *
          ((((B + 1) ^ (m + 1) : ℕ) : ℕ∞) * ENat.card (MulAction.orbitRel.Quotient G V))) :=
        mul_le_mul_right (mul_le_mul_right h0 _) _
    _ = ((2 ^ 2 ^ (m + 1) : ℕ) : ℕ∞) ^ 2 * (((B + 1) ^ (m + 1) : ℕ) : ℕ∞) *
          ENat.card (MulAction.orbitRel.Quotient G V) := by rw [sq, mul_assoc, mul_assoc]

/-- standard Lean axioms `m = 0` connectivity: whenever `V` is nonempty,
`(X.boundedJoinComplex m d).Realization` is `(-1)`-connected (`IsConnBelow 0`). -/
theorem isConnBelow_zero_boundedJoinComplex (X : SimpleGraph V) [Nonempty V] (m d : ℕ) :
    TopologicalSpace.IsConnBelow 0 (X.boundedJoinComplex m d).Realization :=
  (TopologicalSpace.isConnBelow_zero _).mpr
    ⟨(X.boundedJoinComplex m d).vertex (Classical.arbitrary V, 0)⟩

/-- Straight-line path along a `1`-simplex `{p, q}` in an abstract simplicial complex `K`. -/
private lemma joined_vertex_of_pair_mem {W : Type*} (K : AbstractSimplicialComplex W) {p q : W}
    (hpq : ∀ ⦃x : W⦄, x = p ∨ x = q → ∀ ⦃y : W⦄, y = p ∨ y = q → x ≠ y →
      ∃ σ ∈ K, p ∈ σ ∧ q ∈ σ) :
    Joined (K.vertex p) (K.vertex q) := by
  classical
  have hmem : ({p, q} : Finset W) ∈ K := by
    by_cases hpq_eq : p = q
    · subst hpq_eq; rw [Finset.pair_eq_singleton]; exact K.singleton_mem p
    · obtain ⟨σ, hσ, hpσ, hqσ⟩ := hpq (Or.inl rfl) (Or.inr rfl) hpq_eq
      exact (K.isRelLowerSet_faces hσ).2
        (Finset.insert_subset_iff.mpr ⟨hpσ, Finset.singleton_subset_iff.mpr hqσ⟩)
        (Finset.insert_nonempty _ _)
  let g : unitInterval → AbstractSimplicialComplex.StandardSimplex ({p, q} : Finset W) :=
    fun t ↦ ⟨(1 - (t : ℝ)) • Finsupp.single p (1 : ℝ) + (t : ℝ) • Finsupp.single q (1 : ℝ), by
      rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
      refine ⟨fun w ↦ ?_, ?_, fun w hw ↦ ?_⟩
      · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
        split_ifs <;> linarith [t.2.1, t.2.2]
      · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.sum_smul_index' (fun _ ↦ rfl)]
        simp
      · rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
        · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul h))]
          exact Finset.mem_insert_self p {q}
        · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul h))]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)⟩
  have hg : Continuous g := by
    apply continuous_induced_rng.mpr; apply continuous_pi; intro w
    have hc : Continuous (fun t : unitInterval ↦
        (1 - (t : ℝ)) * (Finsupp.single p (1 : ℝ) w) + (t : ℝ) * (Finsupp.single q (1 : ℝ) w)) := by
      fun_prop
    exact hc.congr fun t ↦ by
      simp only [Function.comp_apply, g, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  exact ⟨⟨⟨fun t ↦ AbstractSimplicialComplex.faceInclusion K ⟨{p, q}, hmem⟩ (g t),
    (AbstractSimplicialComplex.continuous_faceInclusion _ _).comp hg⟩,
    Subtype.ext (by simp [g, AbstractSimplicialComplex.vertex_val]),
    Subtype.ext (by simp [g, AbstractSimplicialComplex.vertex_val])⟩⟩

/-- Straight-line path joining any point `x ∈ K.Realization` to a vertex in its support. -/
private lemma joined_point_vertex {W : Type*} (K : AbstractSimplicialComplex W)
    (x : K.Realization) {p : W} (hp : p ∈ x.1.support) : Joined x (K.vertex p) := by
  classical
  let σ : Face K := AbstractSimplicialComplex.carrier K x
  have hσ_val : σ.1 = x.1.support := AbstractSimplicialComplex.carrier_val K x
  let g : unitInterval → AbstractSimplicialComplex.StandardSimplex σ.1 :=
    fun t ↦ ⟨(1 - (t : ℝ)) • x.1 + (t : ℝ) • Finsupp.single p (1 : ℝ), by
      rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
      refine ⟨fun w ↦ ?_, ?_, fun w hw ↦ ?_⟩
      · have hxnn := (TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).1 w
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
        split_ifs <;> nlinarith [t.2.1, t.2.2]
      · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.sum_smul_index' (fun _ ↦ rfl)]
        simp only [smul_eq_mul, ← Finsupp.mul_sum,
          (TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).2.1, Finsupp.sum_single_index]
        ring
      · rw [hσ_val]
        rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
        · exact Finsupp.support_smul h
        · exact (Finset.mem_singleton.mp (Finsupp.support_single_subset
            (Finsupp.support_smul h))) ▸ hp⟩
  have hg : Continuous g := by
    apply continuous_induced_rng.mpr; apply continuous_pi; intro w
    have hc : Continuous (fun t : unitInterval ↦
        (1 - (t : ℝ)) * x.1 w + (t : ℝ) * (Finsupp.single p (1 : ℝ) w)) := by fun_prop
    exact hc.congr fun t ↦ by
      simp only [Function.comp_apply, g, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  exact ⟨⟨⟨fun t ↦ AbstractSimplicialComplex.faceInclusion K σ (g t),
    (AbstractSimplicialComplex.continuous_faceInclusion _ _).comp hg⟩,
    Subtype.ext (by simp [g]), Subtype.ext (by simp [g, AbstractSimplicialComplex.vertex_val])⟩⟩

/-- standard Lean axioms `m = 1` connectivity: for every connected graph `X`, `1 ≤ m`, and `1 ≤
d`,
`(X.boundedJoinComplex m d).Realization` is `0`-connected (`IsConnBelow 1`). -/
theorem isConnBelow_one_boundedJoinComplex (X : SimpleGraph V) (hconn : X.Connected) {m d : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) :
    TopologicalSpace.IsConnBelow 1 (X.boundedJoinComplex m d).Realization := by
  classical
  let Z := X.boundedJoinComplex m d
  have _ : Nonempty V := hconn.nonempty
  have hne : Nonempty Z.Realization := ⟨Z.vertex (Classical.arbitrary V, 0)⟩
  rw [TopologicalSpace.isConnBelow_one_iff]
  refine ⟨hne, ⟨hne, fun x y ↦ ?_⟩⟩
  have hpair_same : ∀ (v : V) (j : Fin (m + 1)),
      Joined (Z.vertex (v, j)) (Z.vertex (v, 0)) := fun v j ↦ by
    by_cases hj : j = 0
    · subst hj; exact Joined.refl _
    · refine joined_vertex_of_pair_mem Z fun _ _ _ _ _ ↦ ⟨{(v, j), (v, 0)}, ?_,
        Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      rw [mem_boundedJoinComplex_iff]
      refine ⟨Finset.insert_nonempty _ _, fun a ha b hb h2 ↦ ?_, fun a ha b hb ↦ ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          exact ⟨Reachable.refl _, by simp⟩
  have hadj_join : ∀ {u v : V}, X.Adj u v → Joined (Z.vertex (u, 0)) (Z.vertex (v, 0)) := by
    intro u v huv
    let j1 : Fin (m + 1) := ⟨1, by omega⟩
    have hj1 : j1 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [j1] at this
    have hmem : ({(u, (0 : Fin (m + 1))), (v, j1)} : Finset (V × Fin (m + 1))) ∈ Z := by
      rw [mem_boundedJoinComplex_iff]
      refine ⟨Finset.insert_nonempty _ _, fun a ha b hb h2 ↦ ?_, fun a ha b hb ↦ ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · exact absurd h2.symm hj1
        · exact absurd h2 hj1
        · rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact ⟨Reachable.refl _, by simp⟩
        · exact ⟨huv.reachable, by rw [dist_eq_one_iff_adj.mpr huv]; exact hd⟩
        · exact ⟨huv.symm.reachable, by rw [dist_eq_one_iff_adj.mpr huv.symm]; exact hd⟩
        · exact ⟨Reachable.refl _, by simp⟩
    exact (joined_vertex_of_pair_mem Z fun _ _ _ _ _ ↦ ⟨_, hmem,
      Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩).trans
      (hpair_same v j1)
  have hwalk_join : ∀ {u v : V}, X.Walk u v → Joined (Z.vertex (u, 0)) (Z.vertex (v, 0)) := by
    intro u v p; induction p with
    | nil => exact Joined.refl _
    | cons hadj _ ih => exact (hadj_join hadj).trans ih
  obtain ⟨px, hpx⟩ := (Z.isRelLowerSet_faces (Z.support_mem x)).1
  obtain ⟨py, hpy⟩ := (Z.isRelLowerSet_faces (Z.support_mem y)).1
  obtain ⟨p⟩ := hconn px.1 py.1
  exact ((joined_point_vertex Z x hpx).trans (hpair_same px.1 px.2)).trans
    ((hwalk_join p).trans ((joined_point_vertex Z y hpy).trans (hpair_same py.1 py.2)).symm)

/-- Asymptotic Bestvina–Mess connectivity predicate: `X.HasBoundedJoinConnectivity m` holds when
`(X.boundedJoinComplex m d).Realization` is `(m - 1)`-connected for all sufficiently large scales
`d`. -/
def HasBoundedJoinConnectivity (X : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ d₀ : ℕ, ∀ d ≥ d₀, TopologicalSpace.IsConnBelow m (X.boundedJoinComplex m d).Realization

/-- Definitional unfolding of `SimpleGraph.HasBoundedJoinConnectivity`. -/
lemma hasBoundedJoinConnectivity_def (X : SimpleGraph V) (m : ℕ) :
    X.HasBoundedJoinConnectivity m =
      (∃ d₀ : ℕ, ∀ d ≥ d₀,
        TopologicalSpace.IsConnBelow m (X.boundedJoinComplex m d).Realization) := rfl

/-- Logical characterization of `SimpleGraph.HasBoundedJoinConnectivity`. -/
@[simp, grind =]
theorem hasBoundedJoinConnectivity_iff (X : SimpleGraph V) (m : ℕ) :
    X.HasBoundedJoinConnectivity m ↔
      ∃ d₀ : ℕ, ∀ d ≥ d₀,
        TopologicalSpace.IsConnBelow m (X.boundedJoinComplex m d).Realization := Iff.rfl

/-- Under standard Lean axioms, witness: every graph on a nonempty vertex set satisfies
`HasBoundedJoinConnectivity 0`. -/
theorem hasBoundedJoinConnectivity_zero (X : SimpleGraph V) [Nonempty V] :
    X.HasBoundedJoinConnectivity 0 :=
  ⟨0, fun d _ ↦ isConnBelow_zero_boundedJoinComplex X 0 d⟩

/-- Under standard Lean axioms, witness: every connected graph satisfies
`HasBoundedJoinConnectivity 1`. -/
theorem hasBoundedJoinConnectivity_one (X : SimpleGraph V) (hconn : X.Connected) :
    X.HasBoundedJoinConnectivity 1 :=
  ⟨1, fun _ hd ↦ isConnBelow_one_boundedJoinComplex X hconn le_rfl hd⟩

/-- Explicit upper bound on `Group.simplicialComplexity i m G` from a vertex-free isometric
`G`-action on `X` with `(m - 1)`-connected bounded join `X.boundedJoinComplex m d`, uniform
`d`-ball bound `B`, and finite vertex-orbit quotient `V / G`. -/
theorem simplicialComplexity_le_of_boundedJoin {V : Type u} (X : SimpleGraph V) {G : Type u}
    [Group G] [MulAction G V] [X.IsIsometricAction G]
    (hfree : ∀ (g : G) (v : V), g • v = v → g = 1) {i m d B : ℕ}
    (hconn : TopologicalSpace.IsConnBelow m (X.boundedJoinComplex m d).Realization)
    (hball : ∀ v : V, ENat.card {w : V // X.Reachable v w ∧ X.dist v w ≤ d} ≤ (B : ℕ∞))
    (hfinQ : Finite (MulAction.orbitRel.Quotient G V)) :
    Group.simplicialComplexity i m G ≤
      ((2 ^ 2 ^ (m + 1) : ℕ) : ℕ∞) ^ 2 * (((B + 1) ^ (m + 1) : ℕ) : ℕ∞) *
        ENat.card (MulAction.orbitRel.Quotient G V) := by
  let _ : MulAction G (Face (X.boundedJoinComplex m d).barycentricSubdivision) :=
    sd2BoundedJoinMulAction X G m d
  let sd2 := (X.boundedJoinComplex m d).barycentricSubdivision.barycentricSubdivision
  have hfree_sd2 : sd2.IsFreeSimplicialAction G :=
    isFreeSimplicialAction_sd2_boundedJoinComplex X G hfree m d
  have hdim_sd2 : sd2.dimension ≤ (m : WithBot ℕ∞) :=
    AbstractSimplicialComplex.dimension_barycentricSubdivision_le
      (AbstractSimplicialComplex.dimension_barycentricSubdivision_le
        (dimension_boundedJoinComplex_le X m d))
  have hconn_sd2 : TopologicalSpace.IsConnBelow m sd2.Realization := by
    have e1 := AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph
      (X.boundedJoinComplex m d)
    have e2 := AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph
      (X.boundedJoinComplex m d).barycentricSubdivision
    exact (TopologicalSpace.IsConnBelow.homeomorph_iff (e2.trans e1) m).mpr hconn
  have hvol := simplicialVolume_quotient_sd2_boundedJoinComplex_le X G hfree (m := m) hball
  have hfin_sd2 : (sd2.quotient G).faces.Finite := by
    have hlt : (sd2.quotient G).simplicialVolume < ⊤ := by
      refine hvol.trans_lt ?_
      have hQ : ENat.card (MulAction.orbitRel.Quotient G V) < ⊤ := ENat.card_lt_top.mpr hfinQ
      have h1 : ((2 ^ 2 ^ (m + 1) : ℕ) : ℕ∞) ^ 2 * (((B + 1) ^ (m + 1) : ℕ) : ℕ∞) < ⊤ := by
        rw [← Nat.cast_pow, ← Nat.cast_mul]
        exact ENat.natCast_lt_top _
      exact WithTop.mul_lt_top h1 hQ
    rw [AbstractSimplicialComplex.simplicialVolume_def] at hlt
    exact Set.finite_coe_iff.mp (ENat.card_lt_top.mp hlt)
  exact (Group.simplicialComplexity_le_of sd2 hdim_sd2 hconn_sd2 hfree_sd2 hfin_sd2).trans
    (((sd2.quotient G).skeletonVolume_le_simplicialVolume i).trans hvol)

/-- Complexity upper bound from `SimpleGraph.HasBoundedJoinConnectivity`: under a vertex-free
isometric cocompact `G`-action on a uniformly locally finite graph `X` satisfying
`X.HasBoundedJoinConnectivity m`, there exists a constant `C : ℕ` (depending only on `X` and `m`)
such that `Group.simplicialComplexity i m G ≤ C * ENat.card (V / G)`. -/
theorem simplicialComplexity_le_of_hasBoundedJoinConnectivity {V : Type u} (X : SimpleGraph V)
    {m : ℕ} (hbm : X.HasBoundedJoinConnectivity m)
    (hloc : ∀ d : ℕ, ∃ B : ℕ, ∀ v : V,
      ENat.card {w : V // X.Reachable v w ∧ X.dist v w ≤ d} ≤ (B : ℕ∞)) :
    ∃ C : ℕ, ∀ (i : ℕ) (G : Type u) [Group G] [MulAction G V] [X.IsIsometricAction G],
      (∀ (g : G) (v : V), g • v = v → g = 1) → Finite (MulAction.orbitRel.Quotient G V) →
      Group.simplicialComplexity i m G ≤
        (C : ℕ∞) * ENat.card (MulAction.orbitRel.Quotient G V) := by
  obtain ⟨d₀, hd₀⟩ := hbm
  obtain ⟨B, hB⟩ := hloc d₀
  refine ⟨(2 ^ 2 ^ (m + 1)) ^ 2 * (B + 1) ^ (m + 1), fun i G _ _ _ hfree hfinQ ↦ ?_⟩
  have h := simplicialComplexity_le_of_boundedJoin X hfree (i := i) (hd₀ d₀ le_rfl) hB hfinQ
  simpa [Nat.cast_mul, Nat.cast_pow] using h

/-- Negative `[Nontrivial]` witness: the disconnected two-vertex graph `⊥ : SimpleGraph (Fin 2)`
does not satisfy `HasBoundedJoinConnectivity 1`. -/
theorem not_hasBoundedJoinConnectivity_bot_fin_two :
    ¬ (⊥ : SimpleGraph (Fin 2)).HasBoundedJoinConnectivity 1 := by
  classical
  rintro ⟨d₀, hd₀⟩
  have hconn := hd₀ d₀ le_rfl
  rw [TopologicalSpace.isConnBelow_one_iff] at hconn
  let Z := (⊥ : SimpleGraph (Fin 2)).boundedJoinComplex 1 d₀
  have hpc : PathConnectedSpace Z.Realization := hconn.2
  let U : Set Z.Realization := {x | ∃ j : Fin 2, ((0 : Fin 2), j) ∈ x.1.support}
  have hclopen : IsClopen U := by
    have step : ∀ σ : Face Z, AbstractSimplicialComplex.faceInclusion Z σ ⁻¹' U = ∅ ∨
        AbstractSimplicialComplex.faceInclusion Z σ ⁻¹' U = Set.univ := fun σ ↦ by
      by_cases hex : ∃ j : Fin 2, ((0 : Fin 2), j) ∈ σ.1
      · right; ext y; simp only [Set.mem_preimage, Set.mem_univ, iff_true, U]
        obtain ⟨j₀, hj₀⟩ := hex
        obtain ⟨p, hp⟩ :=
          (Z.isRelLowerSet_faces (Z.support_mem (AbstractSimplicialComplex.faceInclusion Z σ y))).1
        have hpσ : p ∈ σ.1 := AbstractSimplicialComplex.StandardSimplex.support_subset y
          (by simpa [AbstractSimplicialComplex.faceInclusion_val] using hp)
        have hreach := (σ.2.2.2 ((0 : Fin 2), j₀) hj₀ p hpσ).1
        have hp0 : p.1 = 0 := by
          obtain ⟨w⟩ := hreach
          have hbot : ∀ {a b : Fin 2}, (⊥ : SimpleGraph (Fin 2)).Walk a b → a = b := fun w ↦ by
            cases w with
            | nil => rfl
            | cons hadj _ => exact False.elim hadj
          exact (hbot w).symm
        exact ⟨p.2, by rwa [← hp0]⟩
      · left; ext y; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, U]
        rintro ⟨j, hj⟩
        exact hex ⟨j, AbstractSimplicialComplex.StandardSimplex.support_subset y
          (by simpa [AbstractSimplicialComplex.faceInclusion_val] using hj)⟩
    refine ⟨?_, ?_⟩
    · rw [AbstractSimplicialComplex.isClosed_iff_faceInclusion]; intro σ
      rcases step σ with h | h <;> rw [h]
      · exact isClosed_empty
      · exact isClosed_univ
    · rw [← isClosed_compl_iff, AbstractSimplicialComplex.isClosed_iff_faceInclusion]; intro σ
      rcases step σ with h | h <;> rw [Set.preimage_compl, h]
      · rw [compl_empty]; exact isClosed_univ
      · rw [compl_univ]; exact isClosed_empty
  obtain ⟨γ⟩ := hpc.joined (Z.vertex (0, 0)) (Z.vertex (1, 0))
  have h0U : Z.vertex (0, 0) ∈ U := ⟨0, by simp⟩
  have hsub : Set.range γ ⊆ U :=
    (isConnected_range γ.continuous).isPreconnected.subset_left_of_subset_union
      hclopen.isOpen hclopen.compl.isOpen disjoint_compl_right
      (fun x _ ↦ em (x ∈ U)) ⟨Z.vertex (0, 0), Set.mem_range.mpr ⟨0, γ.source⟩, h0U⟩
  obtain ⟨j, hj⟩ := hsub (Set.mem_range.mpr ⟨1, γ.target⟩)
  simp at hj

end BoundedJoin

end SimpleGraph
