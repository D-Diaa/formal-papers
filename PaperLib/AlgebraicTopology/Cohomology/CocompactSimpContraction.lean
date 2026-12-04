module

public import PaperLib.AlgebraicTopology.Cohomology.CompactificationSimpBridge
public import PaperLib.AlgebraicTopology.SimplicialComplex.RipsRetraction
public import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Bounded-Propagation Cochain Contractions and Local-to-Global Vanishing on Cocompact Rips Complexes

This module develops the algebraic core of Bestvina–Mess (1991), Proposition 2.2:
1. For a connected, locally finite simple graph `X` admitting a cocompact isometric action of a
   group `G` and any `d ≥ 1`, the Rips complex `R = X.ripsComplex d` has uniformly bounded
   simplex cardinality, finite vertex stars, and finitely many `G`-orbits of simplices in each
   dimension.
2. If compactly supported alternating integral simplicial cohomology `H^{k+1}_c(R; ℤ)` vanishes
   for all `k ≥ n`, then downward induction using Noetherianity of finite-rank `ℤ`-modules
   constructs an additive cocycle section
   `h : CompactSimpCochain R.faces (n + 1) →+ CompactSimpCochain R.faces n` of bounded
   combinatorial propagation `D : ℕ` (`δ (h c) = c` for every `(n + 1)`-cocycle `c`, and
   `supp(h c)` lies in the `D`-neighborhood of `supp(c)` in `R.oneSkeleton`).
3. Combining this bounded-propagation section with `simpToCompactificationEquiv` and
   Alexander–Spanier tautness yields Column 2 of the Bestvina–Mess diagram chase: if `V ⊆ U'` are
   open subsets of `Metric.GromovCompactification oR` separated by metric distance `D + 4` in
   `R.SimplicialMetric`, then the restriction map
   `H^{n+1}_AS(Y, Z_Y ∪ Vᶜ) →+ H^{n+1}_AS(Y, Z_Y ∪ U'ᶜ)` is identically zero.

## Main declarations

- `PaperLib.rips_star_finite`: every vertex of `X.ripsComplex d` lies in finitely many simplices.
- `PaperLib.exists_bounded_compactSimp_section`: bounded-propagation cocycle section on
  `CompactSimpCochain (X.ripsComplex d).faces (n + 1)` from vanishing of `H^{k+1}_c` for `k ≥ n`.
- `PaperLib.relASCohomologyIncl_eq_zero_of_combNbhd_subset`: vanishing of the inclusion map
  `H^{n+1}_AS(Y, Z_Y ∪ Vᶜ) →+ H^{n+1}_AS(Y, Z_Y ∪ U'ᶜ)` under metric separation `D`.

## References

- M. Bestvina and G. Mess, *The boundary of negatively curved groups*, *J. Amer. Math. Soc.*
  4(3) (1991), 469–481, Section 2, Proposition 2.2.
-/

public section

open Set Topology AlgebraicTopology TauCeti TauCeti.SetLike

namespace PaperLib

universe u v

section CocompactRipsGeometry

/-- In a locally finite graph `X`, the closed ball `{w | X.dist v w ≤ r}` is finite for all `r`. -/
private theorem finite_graphDist_le {V : Type u} (X : SimpleGraph V) [hconn : Fact X.Connected]
    [X.LocallyFinite] (v : V) (r : ℕ) : {w : V | X.dist v w ≤ r}.Finite := by
  induction r with
  | zero =>
    refine (Set.finite_singleton v).subset fun w hw ↦ ?_
    exact ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp
      (Nat.le_zero.mp hw)).resolve_right (not_not.mpr (hconn.out v w))).symm
  | succ r ihr =>
    have hstep : {w : V | X.dist v w ≤ r + 1} ⊆
        {w : V | X.dist v w ≤ r} ∪
        ⋃ u ∈ {w : V | X.dist v w ≤ r}, {w : V | X.Adj u w} := by
      intro w hw
      rcases Nat.lt_or_eq_of_le hw with hlt | heq
      · exact Or.inl (Nat.lt_succ_iff.mp hlt)
      · obtain ⟨p, hp⟩ := hconn.out.exists_walk_length_eq_dist v w
        cases hrev : p.reverse with
        | nil => simp at heq
        | @cons _ u _ hadj q =>
          have hq_len : q.length = r := by
            have := congrArg SimpleGraph.Walk.length hrev
            simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
            omega
          exact Or.inr (Set.mem_biUnion
            (by simpa [hq_len] using X.dist_le q.reverse) hadj.symm)
    exact (ihr.union (ihr.biUnion fun u _ ↦ Set.toFinite (X.neighborSet u))).subset hstep

/-- Every vertex of `X.ripsComplex d` belongs to only finitely many simplices. -/
theorem rips_star_finite {V : Type u} (X : SimpleGraph V)
    [Fact X.Connected] [X.LocallyFinite] (d : ℕ) (v : V) :
    {τ ∈ (X.ripsComplex d).faces | v ∈ τ}.Finite := by
  classical
  have hball : {w : V | X.dist v w ≤ d}.Finite := finite_graphDist_le X v d
  refine hball.toFinset.powerset.finite_toSet.subset fun τ ⟨hτ, hvτ⟩ ↦ ?_
  refine Finset.mem_powerset.mpr fun w hwτ ↦ hball.mem_toFinset.mpr ?_
  exact ((SimpleGraph.mem_ripsComplex_iff X d τ).mp hτ).2 v hvτ w hwτ |>.2

/-- The isometric `G`-action on `X` preserves simplices of `X.ripsComplex d`. -/
private theorem smul_mem_ripsComplex {V : Type u} [DecidableEq V] (X : SimpleGraph V)
    {G : Type v} [Group G] [MulAction G V] [X.IsIsometricAction G]
    (d : ℕ) (g : G) {σ : Finset V} (hσ : σ ∈ (X.ripsComplex d).faces) :
    σ.image (fun v ↦ g • v) ∈ (X.ripsComplex d).faces := by
  change σ ∈ X.ripsComplex d at hσ
  change σ.image (fun v ↦ g • v) ∈ X.ripsComplex d
  rw [SimpleGraph.mem_ripsComplex_iff] at hσ ⊢
  refine ⟨hσ.1.image _, ?_⟩
  intro u hu w hw
  obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
  have h := hσ.2 u' hu' w' hw'
  exact ⟨(X.reachable_smul_iff g).mpr h.1, by rw [X.dist_smul g]; exact h.2⟩

/-- The isometric `G`-action on `X` is an isometric action on `(X.ripsComplex d).oneSkeleton`. -/
private theorem rips_oneSkeleton_dist_smul {V : Type u} (X : SimpleGraph V)
    {G : Type v} [Group G] [MulAction G V] [X.IsIsometricAction G]
    (d : ℕ) (g : G) (u v : V) :
    (X.ripsComplex d).oneSkeleton.dist (g • u) (g • v) =
      (X.ripsComplex d).oneSkeleton.dist u v := by
  classical
  have hiso : (X.ripsComplex d).oneSkeleton.IsIsometricAction G :=
    ⟨fun h a b ↦ by
      simp only [AbstractSimplicialComplex.oneSkeleton_adj]
      constructor
      · rintro ⟨hne, hmem⟩
        refine ⟨fun hab ↦ hne (hab ▸ rfl), ?_⟩
        have h1 := smul_mem_ripsComplex X d h⁻¹ hmem
        have h2 : ({h • a, h • b} : Finset V).image (fun w ↦ h⁻¹ • w) = {a, b} := by
          ext x; simp [inv_smul_smul]
        rwa [h2] at h1
      · rintro ⟨hne, hmem⟩
        refine ⟨fun hab ↦ hne (MulAction.injective h hab), ?_⟩
        have h1 := smul_mem_ripsComplex X d h hmem
        have h2 : ({a, b} : Finset V).image (fun w ↦ h • w) = {h • a, h • b} := by
          ext x; simp
        rwa [h2] at h1⟩
  exact SimpleGraph.dist_smul (Γ := (X.ripsComplex d).oneSkeleton) g u v

/-- A cocompact Rips complex has finitely many `G`-orbits of simplices (and hence uniformly
bounded simplex cardinality). -/
private theorem exists_finite_simplex_orbit_reps {V : Type u} [DecidableEq V] (X : SimpleGraph V)
    [Fact X.Connected] [X.LocallyFinite]
    {G : Type v} [Group G] [MulAction G V] [X.IsIsometricAction G]
    (hcoc : Finite (MulAction.orbitRel.Quotient G V)) (d : ℕ) :
    ∃ Rep : Finset (Finset V),
      (∀ r ∈ Rep, r ∈ (X.ripsComplex d).faces) ∧
      ∀ σ ∈ (X.ripsComplex d).faces, ∃ r ∈ Rep, ∃ g : G, r.image (fun v ↦ g • v) = σ := by
  classical
  let _ : Fintype (MulAction.orbitRel.Quotient G V) := Fintype.ofFinite _
  let pickV : MulAction.orbitRel.Quotient G V → V := fun q ↦ Quotient.out q
  let verts : Finset V := Finset.univ.image pickV
  let Rep : Finset (Finset V) := verts.biUnion fun v ↦ (rips_star_finite X d v).toFinset
  refine ⟨Rep, fun r hr ↦ ?_, fun σ hσ ↦ ?_⟩
  · obtain ⟨v, _, hr'⟩ := Finset.mem_biUnion.mp hr
    exact ((rips_star_finite X d v).mem_toFinset.mp hr').1
  · obtain ⟨v, hvσ⟩ := ((SimpleGraph.mem_ripsComplex_iff X d σ).mp hσ).1
    let q : MulAction.orbitRel.Quotient G V := Quotient.mk'' v
    have hrel : MulAction.orbitRel G V (pickV q) v := Quotient.mk_out v
    obtain ⟨g, hg⟩ := hrel
    let r : Finset V := σ.image (fun w ↦ g • w)
    have hrK : r ∈ (X.ripsComplex d).faces := smul_mem_ripsComplex X d g hσ
    have hpick_mem : pickV q ∈ r := Finset.mem_image.mpr ⟨v, hvσ, hg⟩
    have hrRep : r ∈ Rep := Finset.mem_biUnion.mpr
      ⟨pickV q, Finset.mem_image_of_mem pickV (Finset.mem_univ q),
        (rips_star_finite X d (pickV q)).mem_toFinset.mpr ⟨hrK, hpick_mem⟩⟩
    refine ⟨r, hrRep, g⁻¹, ?_⟩
    ext w
    simp only [r, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨u, huσ, rfl⟩, rfl⟩; simpa using huσ
    · intro hwσ; exact ⟨g • w, ⟨w, hwσ, rfl⟩, inv_smul_smul g w⟩

/-- Every simplex of a cocompact Rips complex has uniformly bounded cardinality. -/
private theorem exists_card_le_ripsComplex {V : Type u} (X : SimpleGraph V)
    [Fact X.Connected] [X.LocallyFinite]
    {G : Type v} [Group G] [MulAction G V] [X.IsIsometricAction G]
    (hcoc : Finite (MulAction.orbitRel.Quotient G V)) (d : ℕ) :
    ∃ N : ℕ, ∀ σ ∈ (X.ripsComplex d).faces, σ.card ≤ N := by
  classical
  obtain ⟨Rep, _, hRep⟩ := exists_finite_simplex_orbit_reps X hcoc d
  refine ⟨Rep.sup Finset.card, fun σ hσ ↦ ?_⟩
  obtain ⟨r, hr, g, rfl⟩ := hRep σ hσ
  exact (Finset.card_image_le).trans (Finset.le_sup hr)

end CocompactRipsGeometry

section BoundedCochainContraction

/-- Left `G`-action on `CompactSimpCochain (X.ripsComplex d).faces k` by precomposition with
`g⁻¹ • ·`. -/
private noncomputable def smulCompactCochain {V : Type u} [DecidableEq V] (X : SimpleGraph V)
    {G : Type v} [Group G] [MulAction G V] [X.IsIsometricAction G]
    (d : ℕ) (g : G) (k : ℕ) :
    CompactSimpCochain (X.ripsComplex d).faces k →+
      CompactSimpCochain (X.ripsComplex d).faces k where
  toFun c :=
    ⟨fun s ↦ c.1 (fun i ↦ g⁻¹ • s i),
     fun s hs ↦ c.2.1 (fun i ↦ g⁻¹ • s i) fun hmem ↦ hs (by
       have h1 := smul_mem_ripsComplex X d g hmem
       have h2 : (Finset.image (fun i ↦ g⁻¹ • s i) Finset.univ).image (fun w ↦ g • w) =
           Finset.image s Finset.univ := by
         ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
         constructor
         · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (smul_inv_smul g (s i)).symm⟩
         · rintro ⟨i, rfl⟩; exact ⟨g⁻¹ • s i, ⟨i, rfl⟩, smul_inv_smul g (s i)⟩
       rwa [h2] at h1),
     fun s π ↦ c.2.2.1 (fun i ↦ g⁻¹ • s i) π,
     by
       classical
       obtain ⟨Sf, hSf⟩ := c.2.2.2
       refine ⟨Sf.image (fun σ ↦ σ.image (fun w ↦ g • w)), fun s hs ↦ ?_⟩
       refine hSf (fun i ↦ g⁻¹ • s i) fun hmem ↦ hs ?_
       refine Finset.mem_image.mpr ⟨Finset.image (fun i ↦ g⁻¹ • s i) Finset.univ, hmem, ?_⟩
       ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
       constructor
       · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (smul_inv_smul g (s i)).symm⟩
       · rintro ⟨i, rfl⟩; exact ⟨g⁻¹ • s i, ⟨i, rfl⟩, smul_inv_smul g (s i)⟩⟩
  map_zero' := by ext s; rfl
  map_add' _ _ := by ext s; rfl

private theorem smulCompactCochain_inv_smul {V : Type u} [DecidableEq V] (X : SimpleGraph V)
    {G : Type v} [Group G] [MulAction G V] [X.IsIsometricAction G]
    (d : ℕ) (g : G) (k : ℕ) (c : CompactSimpCochain (X.ripsComplex d).faces k) :
    smulCompactCochain X d g k (smulCompactCochain X d g⁻¹ k c) = c := by
  ext s
  change c.1 (fun i ↦ (g⁻¹)⁻¹ • g⁻¹ • s i) = c.1 s
  simp [inv_inv, smul_inv_smul]

private theorem compactSimpCoboundary_smul {V : Type u} [DecidableEq V] (X : SimpleGraph V)
    [Fact X.Connected] [X.LocallyFinite]
    {G : Type v} [Group G] [MulAction G V] [X.IsIsometricAction G]
    (d : ℕ) (g : G) (k : ℕ) (c : CompactSimpCochain (X.ripsComplex d).faces k) :
    compactSimpCoboundary (rips_star_finite X d) k (smulCompactCochain X d g k c) =
      smulCompactCochain X d g (k + 1) (compactSimpCoboundary (rips_star_finite X d) k c) := by
  ext s
  change rawSimpCoboundary (X.ripsComplex d).faces k (fun t ↦ c.1 (fun i ↦ g⁻¹ • t i)) s =
    rawSimpCoboundary (X.ripsComplex d).faces k c.1 (fun i ↦ g⁻¹ • s i)
  have himg_iff : Finset.image s Finset.univ ∈ (X.ripsComplex d).faces ↔
      Finset.image (fun i ↦ g⁻¹ • s i) Finset.univ ∈ (X.ripsComplex d).faces := by
    constructor
    · intro h
      have h1 := smul_mem_ripsComplex X d g⁻¹ h
      have h2 : (Finset.image s Finset.univ).image (fun w ↦ g⁻¹ • w) =
          Finset.image (fun i ↦ g⁻¹ • s i) Finset.univ := by
        ext w; simp [Finset.mem_image]
      rwa [h2] at h1
    · intro h
      have h1 := smul_mem_ripsComplex X d g h
      have h2 : (Finset.image (fun i ↦ g⁻¹ • s i) Finset.univ).image (fun w ↦ g • w) =
          Finset.image s Finset.univ := by
        ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (smul_inv_smul g (s i)).symm⟩
        · rintro ⟨i, rfl⟩; exact ⟨g⁻¹ • s i, ⟨i, rfl⟩, smul_inv_smul g (s i)⟩
      rwa [h2] at h1
  by_cases hs : Finset.image s Finset.univ ∈ (X.ripsComplex d).faces
  · rw [rawSimpCoboundary_apply_of_mem hs, rawSimpCoboundary_apply_of_mem (himg_iff.mp hs)]
    rfl
  · rw [rawSimpCoboundary_apply_of_not_mem hs,
      rawSimpCoboundary_apply_of_not_mem (fun h ↦ hs (himg_iff.mpr h))]

/-- Elementary alternating `k`-cochain supported on a single oriented `k`-simplex `σ_ord`. -/
private noncomputable def elemCompactCochain {V : Type u} [DecidableEq V]
    {K : Set (Finset V)} {k : ℕ} (s₀ : Fin (k + 1) → V)
    (hs₀_inj : Function.Injective s₀) (hs₀K : Finset.image s₀ Finset.univ ∈ K) :
    CompactSimpCochain K k := by
  classical
  let σ : Finset V := Finset.image s₀ Finset.univ
  refine ⟨fun t ↦ if h : ∃ π : Equiv.Perm (Fin (k + 1)), t = s₀ ∘ π then
        (Equiv.Perm.sign h.choose : ℤ) else 0,
      fun t ht ↦ ?_, fun t τ ↦ ?_, {σ}, fun t ht ↦ ?_⟩
  · dsimp only
    split_ifs with h
    · obtain ⟨π, rfl⟩ := h
      have himg : Finset.image (s₀ ∘ π) Finset.univ = σ := by
        ext v; simp only [σ, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨π j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨π.symm j, by simpa using hj⟩⟩
      exact (ht (himg ▸ hs₀K)).elim
    · rfl
  · dsimp only
    split_ifs with h₁ h₂ h₃
    · have hπ : h₁.choose = h₂.choose * τ := by
        apply Equiv.ext; intro i
        apply hs₀_inj
        have h1 := congrFun h₁.choose_spec i
        have h2 := congrFun h₂.choose_spec (τ i)
        exact h1.symm.trans h2
      rw [hπ, map_mul, Units.val_mul, mul_comm]
    · obtain ⟨π, hπ⟩ := h₁
      refine (h₂ ⟨π * τ⁻¹, ?_⟩).elim
      funext i
      have h := congrFun hπ (τ⁻¹ i)
      simpa using h
    · obtain ⟨π, hπ⟩ := h₃
      exact (h₁ ⟨π * τ, by funext i; exact congrFun hπ (τ i)⟩).elim
    · simp
  · dsimp only
    split_ifs with h
    · obtain ⟨π, rfl⟩ := h
      have himg : Finset.image (s₀ ∘ π) Finset.univ = σ := by
        ext v; simp only [σ, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨π j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨π.symm j, by simpa using hj⟩⟩
      exact (ht (Finset.mem_singleton.mpr himg)).elim
    · rfl

private theorem elemCompactCochain_apply_self {V : Type u} [DecidableEq V]
    {K : Set (Finset V)} {k : ℕ} (s₀ : Fin (k + 1) → V)
    (hs₀_inj : Function.Injective s₀) (hs₀K : Finset.image s₀ Finset.univ ∈ K) :
    (elemCompactCochain s₀ hs₀_inj hs₀K).1 s₀ = 1 := by
  classical
  have h : ∃ π : Equiv.Perm (Fin (k + 1)), s₀ = s₀ ∘ π := ⟨1, rfl⟩
  change (if h : ∃ π : Equiv.Perm (Fin (k + 1)), s₀ = s₀ ∘ π then
    (Equiv.Perm.sign h.choose : ℤ) else 0) = 1
  simp only [h, ↓reduceDIte]
  have h1 : h.choose = 1 := by
    apply Equiv.ext; intro i; exact hs₀_inj (congrFun h.choose_spec i).symm
  rw [h1, map_one]; rfl

private theorem elemCompactCochain_apply_of_image_ne {V : Type u} [DecidableEq V]
    {K : Set (Finset V)} {k : ℕ} (s₀ : Fin (k + 1) → V)
    (hs₀_inj : Function.Injective s₀) (hs₀K : Finset.image s₀ Finset.univ ∈ K)
    {t : Fin (k + 1) → V} (hne : Finset.image t Finset.univ ≠ Finset.image s₀ Finset.univ) :
    (elemCompactCochain s₀ hs₀_inj hs₀K).1 t = 0 := by
  classical
  change (if h : ∃ π : Equiv.Perm (Fin (k + 1)), t = s₀ ∘ π then
    (Equiv.Perm.sign h.choose : ℤ) else 0) = 0
  have hnot : ¬ ∃ π : Equiv.Perm (Fin (k + 1)), t = s₀ ∘ π := by
    rintro ⟨π, rfl⟩
    apply hne
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨π j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨π.symm j, by simpa using hj⟩⟩
  simp only [hnot, ↓reduceDIte]

/-- Canonical choice of injective ordering on any finset of cardinality `k + 1`. -/
private noncomputable def canonOrder {V : Type u} {k : ℕ}
    (σ : Finset V) (hcard : σ.card = k + 1) : Fin (k + 1) → V :=
  fun i ↦ ((Fintype.equivFinOfCardEq (α := σ) (by simpa [Fintype.card_coe] using hcard)).symm i).1

private theorem canonOrder_injective {V : Type u} {k : ℕ}
    (σ : Finset V) (hcard : σ.card = k + 1) : Function.Injective (canonOrder σ hcard) := by
  intro i j hij
  exact (Fintype.equivFinOfCardEq (α := σ)
    (by simpa [Fintype.card_coe] using hcard)).symm.injective (Subtype.ext hij)

private theorem canonOrder_image {V : Type u} [DecidableEq V] {k : ℕ}
    (σ : Finset V) (hcard : σ.card = k + 1) :
    Finset.image (canonOrder σ hcard) Finset.univ = σ := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, canonOrder]
  constructor
  · rintro ⟨i, rfl⟩
    exact ((Fintype.equivFinOfCardEq (α := σ)
      (by simpa [Fintype.card_coe] using hcard)).symm i).2
  · intro hv
    refine ⟨Fintype.equivFinOfCardEq (α := σ)
      (by simpa [Fintype.card_coe] using hcard) ⟨v, hv⟩, ?_⟩
    simp

/-- Finite support finset of simplices in `K` of cardinality `k + 1` on which `c` is nonzero. -/
private noncomputable def compactCochainSimplexSupp {V : Type u} [DecidableEq V]
    {K : Set (Finset V)} [DecidablePred (· ∈ K)] {k : ℕ} (c : CompactSimpCochain K k) :
    Finset (Finset V) :=
  c.2.2.2.choose.filter fun σ ↦
    ∃ hcard : σ.card = k + 1, σ ∈ K ∧ c.1 (canonOrder σ hcard) ≠ 0

private theorem compactCochain_eq_sum_elem {V : Type u} [DecidableEq V]
    {K : Set (Finset V)} [DecidablePred (· ∈ K)] {k : ℕ} (c : CompactSimpCochain K k)
    {S : Finset (Finset V)} (hS : compactCochainSimplexSupp c ⊆ S) :
    c = ∑ σ ∈ S,
      if h : σ ∈ K ∧ σ.card = k + 1 then
        c.1 (canonOrder σ h.2) •
          elemCompactCochain (canonOrder σ h.2) (canonOrder_injective σ h.2)
            (by rw [canonOrder_image]; exact h.1)
      else 0 := by
  classical
  ext t
  have hsum_eval : ∀ (T : Finset (Finset V)) (F : Finset V → CompactSimpCochain K k),
      (∑ σ ∈ T, F σ).1 t = ∑ σ ∈ T, (F σ).1 t := fun T F ↦ by
    induction T using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ← ih]
      rfl
  rw [hsum_eval]
  by_cases htinj : Function.Injective t
  · let τ : Finset V := Finset.image t Finset.univ
    have hτcard : τ.card = k + 1 := by
      rw [Finset.card_image_of_injective _ htinj, Finset.card_univ, Fintype.card_fin]
    by_cases hτK : τ ∈ K
    · obtain ⟨π, hπ⟩ := exists_perm_of_image_eq (canonOrder_injective τ hτcard) htinj
        (by rw [canonOrder_image])
      have hterm_ne : ∀ σ ∈ S, σ ≠ τ →
          (if h : σ ∈ K ∧ σ.card = k + 1 then
            c.1 (canonOrder σ h.2) •
              elemCompactCochain (canonOrder σ h.2) (canonOrder_injective σ h.2)
                (by rw [canonOrder_image]; exact h.1)
          else 0).1 t = 0 := fun σ _ hne ↦ by
        split_ifs with h
        · change c.1 (canonOrder σ h.2) * (elemCompactCochain _ _ _).1 t = 0
          rw [elemCompactCochain_apply_of_image_ne _ _ _ (by rw [canonOrder_image]; exact hne.symm),
            mul_zero]
        · rfl
      by_cases hc0 : c.1 (canonOrder τ hτcard) = 0
      · have hct0 : c.1 t = 0 := by
          have := c.2.2.1 (canonOrder τ hτcard) π
          rw [hπ, hc0, mul_zero] at this
          exact this
        rw [hct0, Eq.comm]
        refine Finset.sum_eq_zero fun σ hσS ↦ ?_
        by_cases heq : σ = τ
        · subst heq
          simp only [hτK, hτcard, and_self, ↓reduceDIte, hc0, zero_smul]; rfl
        · exact hterm_ne σ hσS heq
      · have hτsupp : τ ∈ compactCochainSimplexSupp c := by
          refine Finset.mem_filter.mpr ⟨?_, hτcard, hτK, hc0⟩
          by_contra hnot
          have := c.2.2.2.choose_spec (canonOrder τ hτcard) (by rw [canonOrder_image]; exact hnot)
          exact hc0 this
        have hτS : τ ∈ S := hS hτsupp
        rw [Finset.sum_eq_single τ (fun σ hσS hne ↦ hterm_ne σ hσS hne)
          (fun h ↦ (h hτS).elim)]
        simp only [hτK, hτcard, and_self, ↓reduceDIte]
        change c.1 t = c.1 (canonOrder τ hτcard) * (elemCompactCochain _ _ _).1 t
        have he1 := (elemCompactCochain (canonOrder τ hτcard) (canonOrder_injective τ hτcard)
          (by rw [canonOrder_image]; exact hτK)).2.2.1 (canonOrder τ hτcard) π
        rw [hπ, elemCompactCochain_apply_self] at he1
        have he2 := c.2.2.1 (canonOrder τ hτcard) π
        rw [hπ] at he2
        rw [he1, he2, mul_one, mul_comm]
    · rw [c.2.1 t hτK, Eq.comm]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      split_ifs with h
      · change c.1 (canonOrder σ h.2) * (elemCompactCochain _ _ _).1 t = 0
        rw [(elemCompactCochain _ _ _).2.1 t hτK, mul_zero]
      · rfl
  · rw [eq_zero_of_not_injective_of_alt c.2.2.1 htinj, Eq.comm]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    split_ifs with h
    · change c.1 (canonOrder σ h.2) * (elemCompactCochain _ _ _).1 t = 0
      rw [eq_zero_of_not_injective_of_alt (elemCompactCochain _ _ _).2.2.1 htinj, mul_zero]
    · rfl

/-- Bounded-propagation cocycle section construction by downward induction on `k` using
Noetherianity of finite-rank `ℤ`-modules and cocompactness of `G` on `X.ripsComplex d`. -/
theorem exists_bounded_compactSimp_section {V : Type u} [DecidableEq V] (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite]
    {G : Type v} [Group G] [MulAction G V] [X.IsIsometricAction G]
    (hcoc : Finite (MulAction.orbitRel.Quotient G V))
    (d : ℕ) (hd : 1 ≤ d) (n : ℕ)
    (hacyc : ∀ k : ℕ, n ≤ k →
      Subsingleton (CompactSimpCohomology (isSubcomplex_faces (X.ripsComplex d))
        (rips_star_finite X d) (k + 1))) :
    ∃ (D : ℕ) (h : CompactSimpCochain (X.ripsComplex d).faces (n + 1) →+
        CompactSimpCochain (X.ripsComplex d).faces n),
      (∀ c : CompactSimpCochain (X.ripsComplex d).faces (n + 1),
        compactSimpCoboundary (rips_star_finite X d) (n + 1) c = 0 →
        compactSimpCoboundary (rips_star_finite X d) n (h c) = c) ∧
      (∀ (c : CompactSimpCochain (X.ripsComplex d).faces (n + 1)) (s : Fin (n + 1) → V),
        (h c).1 s ≠ 0 →
        ∃ t : Fin (n + 2) → V, c.1 t ≠ 0 ∧
          ∃ v ∈ Finset.image s Finset.univ, ∃ w ∈ Finset.image t Finset.univ,
            (X.ripsComplex d).oneSkeleton.dist v w ≤ D) := by
  classical
  let R := X.ripsComplex d
  let hfin := rips_star_finite X d
  have _ : Fact R.oneSkeleton.Connected :=
    ⟨SimpleGraph.oneSkeleton_ripsComplex_connected X hconn.out hd⟩
  have hR_lf : R.oneSkeleton.LocallyFinite := fun v ↦ by
    have hsub : R.oneSkeleton.neighborSet v ⊆
        (((hfin v).toFinset.biUnion id : Finset V) : Set V) := fun w hadj ↦ by
      have hmem : ({v, w} : Finset V) ∈ R.faces :=
        (AbstractSimplicialComplex.oneSkeleton_adj.mp hadj).2
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨{v, w},
        (hfin v).mem_toFinset.mpr ⟨hmem, Finset.mem_insert_self v {w}⟩,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self w)⟩)
    exact (((hfin v).toFinset.biUnion id).finite_toSet.subset hsub).fintype
  obtain ⟨N, hN⟩ := exists_card_le_ripsComplex X hcoc d
  obtain ⟨Rep, hRep_mem, hRep_cov⟩ := exists_finite_simplex_orbit_reps X hcoc d
  -- Downward induction on `m` where `j = N - m` (if `n ≤ N`, else `n > N` directly).
  have hdown : ∀ m : ℕ, ∀ j : ℕ, n ≤ j → N ≤ j + m →
      ∃ (D : ℕ) (h : CompactSimpCochain R.faces (j + 1) →+ CompactSimpCochain R.faces j),
        (∀ c : CompactSimpCochain R.faces (j + 1),
          compactSimpCoboundary hfin (j + 1) c = 0 →
          compactSimpCoboundary hfin j (h c) = c) ∧
        (∀ (c : CompactSimpCochain R.faces (j + 1)) (s : Fin (j + 1) → V),
          (h c).1 s ≠ 0 →
          ∃ t : Fin (j + 2) → V, c.1 t ≠ 0 ∧
            ∃ v ∈ Finset.image s Finset.univ, ∃ w ∈ Finset.image t Finset.univ,
              R.oneSkeleton.dist v w ≤ D) := by
    intro m
    induction m with
    | zero =>
      intro j _ hNj
      refine ⟨0, 0, fun c _ ↦ ?_, fun _ _ hs ↦ (hs rfl).elim⟩
      rw [AddMonoidHom.zero_apply, map_zero]
      ext t
      change (0 : ℤ) = c.1 t
      rw [Eq.comm]
      by_cases htinj : Function.Injective t
      · apply c.2.1 t
        intro hmem
        have hle := hN _ hmem
        have hcard : (Finset.image t Finset.univ).card = j + 2 := by
          rw [Finset.card_image_of_injective _ htinj, Finset.card_univ, Fintype.card_fin]
        omega
      · exact eq_zero_of_not_injective_of_alt c.2.2.1 htinj
    | succ m ih =>
      intro j hnj hNj
      obtain ⟨D₁, h₁, h₁_sec, h₁_prop⟩ := ih (j + 1) (by omega) (by omega)
      -- For each `(j + 1)`-simplex `σ ∈ R.faces` with `σ.card = j + 2`, form the cocycle
      -- `z_σ := e_σ - h₁ (δ e_σ)`, supported within distance `D₁ + 2` of `σ`.
      let zOf : ∀ (σ : Finset V), σ ∈ R.faces → σ.card = j + 2 →
          CompactSimpCochain R.faces (j + 1) := fun σ hσK hcard ↦
        let eσ := elemCompactCochain (canonOrder σ hcard) (canonOrder_injective σ hcard)
          (by rw [canonOrder_image]; exact hσK)
        eσ - h₁ (compactSimpCoboundary hfin (j + 1) eσ)
      have hz_coc : ∀ (σ : Finset V) (hσK : σ ∈ R.faces) (hcard : σ.card = j + 2),
          compactSimpCoboundary hfin (j + 1) (zOf σ hσK hcard) = 0 := fun σ hσK hcard ↦ by
        dsimp only [zOf]
        rw [map_sub, h₁_sec _ (compactSimpCoboundary_comp_coboundary (isSubcomplex_faces R) hfin
          (j + 1) _), sub_self]
      have hz_supp : ∀ (σ : Finset V) (hσK : σ ∈ R.faces) (hcard : σ.card = j + 2)
          (s : Fin (j + 2) → V), (zOf σ hσK hcard).1 s ≠ 0 →
          ∀ v ∈ Finset.image s Finset.univ, ∃ w ∈ σ, R.oneSkeleton.dist w v ≤ D₁ + 2 := by
        intro σ hσK hcard s hs v hv
        have hsK : Finset.image s Finset.univ ∈ R.faces := by
          by_contra hnot; exact hs ((zOf σ hσK hcard).2.1 s hnot)
        have hpair_le : ∀ a ∈ Finset.image s Finset.univ, ∀ b ∈ Finset.image s Finset.univ,
            R.oneSkeleton.dist a b ≤ 1 := fun a ha b hb ↦ by
          by_cases hab : a = b
          · subst hab; simp
          · have hface : ({a, b} : Finset V) ∈ R.faces :=
              R.isRelLowerSet_faces.mem_of_le hsK
                (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
                (Finset.insert_nonempty a {b})
            rw [SimpleGraph.dist_eq_one_iff_adj.mpr
              (AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hab, hface⟩)]
        let eσ := elemCompactCochain (canonOrder σ hcard) (canonOrder_injective σ hcard)
          (by rw [canonOrder_image]; exact hσK)
        by_cases he : eσ.1 s ≠ 0
        · have himg : Finset.image s Finset.univ = σ := by
            by_contra hne
            exact he (elemCompactCochain_apply_of_image_ne _ _ _
              (by rw [canonOrder_image]; exact hne))
          exact ⟨v, himg ▸ hv, by simp⟩
        · push Not at he
          have hh1_ne : (h₁ (compactSimpCoboundary hfin (j + 1) eσ)).1 s ≠ 0 := by
            intro h0
            apply hs
            change eσ.1 s - (h₁ (compactSimpCoboundary hfin (j + 1) eσ)).1 s = 0
            rw [he, h0, sub_self]
          obtain ⟨t, ht_ne, v', hv's, w', hw't, hdist_vw⟩ := h₁_prop _ s hh1_ne
          have htK : Finset.image t Finset.univ ∈ R.faces := by
            by_contra hnot
            exact ht_ne ((compactSimpCoboundary hfin (j + 1) eσ).2.1 t hnot)
          -- Since `(δ eσ).1 t ≠ 0`, some face `t ∘ i.succAbove` has image `σ`.
          have hσ_sub_t : σ ⊆ Finset.image t Finset.univ := by
            change rawSimpCoboundary R.faces (j + 1) eσ.1 t ≠ 0 at ht_ne
            rw [rawSimpCoboundary_apply_of_mem htK,
              AlgebraicTopology.rawASCoboundary_def] at ht_ne
            obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht_ne
            have he_face : eσ.1 (t ∘ i.succAbove) ≠ 0 := right_ne_zero_of_mul hi
            have himg_face : Finset.image (t ∘ i.succAbove) Finset.univ = σ := by
              by_contra hne
              exact he_face (elemCompactCochain_apply_of_image_ne _ _ _
                (by rw [canonOrder_image]; exact hne))
            rw [← himg_face]
            exact image_succAbove_subset t i
          obtain ⟨w, hwσ⟩ := (R.isRelLowerSet_faces hσK).1
          have hww' : R.oneSkeleton.dist w w' ≤ 1 := by
            by_cases heq : w = w'
            · subst heq; simp
            · have hface : ({w, w'} : Finset V) ∈ R.faces :=
                R.isRelLowerSet_faces.mem_of_le htK
                  (Finset.insert_subset (hσ_sub_t hwσ) (Finset.singleton_subset_iff.mpr hw't))
                  (Finset.insert_nonempty w {w'})
              rw [SimpleGraph.dist_eq_one_iff_adj.mpr
                (AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨heq, hface⟩)]
          have hv'v : R.oneSkeleton.dist v' v ≤ 1 := hpair_le v' hv's v hv
          refine ⟨w, hwσ, ?_⟩
          have h1 := ‹Fact R.oneSkeleton.Connected›.out.dist_triangle (u := w) (v := w') (w := v')
          have h2 := ‹Fact R.oneSkeleton.Connected›.out.dist_triangle (u := w) (v := v') (w := v)
          rw [R.oneSkeleton.dist_comm (u := w') (v := v')] at h1
          omega
      -- For each `r ∈ Rep`, the `ℤ`-submodule `M_r` of cocycles supported in the `(D₁ + 2)`-ball
      -- around `r` is finitely generated, and every generator is a coboundary (`H^{j+1}_c = 0`).
      have hrep_bound : ∀ r ∈ Rep, ∃ (Dr : ℕ) (genU : Finset (CompactSimpCochain R.faces j)),
          (∀ u ∈ genU, ∀ s : Fin (j + 1) → V, u.1 s ≠ 0 →
            ∃ v ∈ Finset.image s Finset.univ, ∃ w ∈ r, R.oneSkeleton.dist w v ≤ Dr) ∧
          (∀ z : CompactSimpCochain R.faces (j + 1),
            compactSimpCoboundary hfin (j + 1) z = 0 →
            (∀ s : Fin (j + 2) → V, z.1 s ≠ 0 →
              ∀ v ∈ Finset.image s Finset.univ, ∃ w ∈ r, R.oneSkeleton.dist w v ≤ D₁ + 2) →
            ∃ a : CompactSimpCochain R.faces j → ℤ,
              compactSimpCoboundary hfin j (∑ u ∈ genU, a u • u) = z) := by
        intro r hrRep
        let Vr : Set V := ⋃ w ∈ (r : Set V), {v : V | R.oneSkeleton.dist w v ≤ D₁ + 2}
        have hVr_fin : Vr.Finite :=
          r.finite_toSet.biUnion fun w _ ↦ finite_graphDist_le R.oneSkeleton w (D₁ + 2)
        let _ : Fintype hVr_fin.toFinset := Finset.fintypeCoeSort _
        let ι := Fin (j + 2) → hVr_fin.toFinset
        let _ : Fintype ι := Pi.instFintype
        let Mr : Submodule ℤ (CompactSimpCochain R.faces (j + 1)) :=
          { carrier := {z | compactSimpCoboundary hfin (j + 1) z = 0 ∧
              ∀ s : Fin (j + 2) → V, z.1 s ≠ 0 →
                ∀ v ∈ Finset.image s Finset.univ, v ∈ Vr}
            zero_mem' := ⟨map_zero _, fun _ h ↦ (h rfl).elim⟩
            add_mem' := fun {x y} hx hy ↦ ⟨by rw [map_add, hx.1, hy.1, add_zero],
              fun s hs v hv ↦ by
                by_cases hxs : x.1 s ≠ 0
                · exact hx.2 s hxs v hv
                · push Not at hxs
                  have hys : y.1 s ≠ 0 := fun h0 ↦
                    hs (by change x.1 s + y.1 s = 0; rw [hxs, h0, add_zero])
                  exact hy.2 s hys v hv⟩
            smul_mem' := fun a {x} hx ↦ ⟨by rw [map_zsmul, hx.1, smul_zero],
              fun s hs v hv ↦ hx.2 s (fun h0 ↦ hs (by change a * x.1 s = 0; rw [h0, mul_zero]))
                v hv⟩ }
        let φ : CompactSimpCochain R.faces (j + 1) →ₗ[ℤ] (ι → ℤ) :=
          { toFun := fun z t ↦ z.1 (fun i ↦ (t i).1)
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        have hφ_inj : ∀ x ∈ Mr, ∀ y ∈ Mr, φ x = φ y → x = y := fun x hx y hy hxy ↦ by
          ext s
          by_cases hsVr : ∀ i : Fin (j + 2), s i ∈ Vr
          · let t : ι := fun i ↦ ⟨s i, hVr_fin.mem_toFinset.mpr (hsVr i)⟩
            exact congrFun hxy t
          · push Not at hsVr
            obtain ⟨i, hi⟩ := hsVr
            have hx0 : x.1 s = 0 := by
              by_contra hne
              exact hi (hx.2 s hne (s i) (Finset.mem_image_of_mem s (Finset.mem_univ i)))
            have hy0 : y.1 s = 0 := by
              by_contra hne
              exact hi (hy.2 s hne (s i) (Finset.mem_image_of_mem s (Finset.mem_univ i)))
            rw [hx0, hy0]
        have hfg : (Mr.map φ).FG := IsNoetherian.noetherian (Mr.map φ)
        obtain ⟨T, hT⟩ := hfg
        -- For each `t ∈ T`, pick `w_t ∈ Mr` with `φ w_t = t` and `u_t` with `δ u_t = w_t`.
        have ht_mem : ∀ t ∈ T, t ∈ Mr.map φ := fun t ht ↦
          hT ▸ Submodule.subset_span (Finset.mem_coe.mpr ht)
        have hex_u : ∀ t : ι → ℤ, ∃ u : CompactSimpCochain R.faces j,
            (ht : t ∈ T) → compactSimpCoboundary hfin j u ∈ Mr ∧
              φ (compactSimpCoboundary hfin j u) = t := fun t ↦ by
          by_cases ht : t ∈ T
          · obtain ⟨w, hwMr, hφw⟩ := ht_mem t ht
            have _ := hacyc j hnj
            have hq : QuotientAddGroup.mk'
                (compactSimpCoboundarySubgroup (isSubcomplex_faces R) hfin (j + 1))
                ⟨w, hwMr.1⟩ = 0 := Subsingleton.elim _ _
            rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hq
            obtain ⟨u, hu⟩ := hq
            exact ⟨u, fun _ ↦ ⟨hu ▸ hwMr, hu ▸ hφw⟩⟩
          · exact ⟨0, fun h ↦ (ht h).elim⟩
        let uOf : (ι → ℤ) → CompactSimpCochain R.faces j := fun t ↦ (hex_u t).choose
        let genU : Finset (CompactSimpCochain R.faces j) := T.image uOf
        -- Compute a finite radius `Dr` covering the supports of all `u ∈ genU`.
        have hr_ne : r.Nonempty := (R.isRelLowerSet_faces (hRep_mem r hrRep)).1
        obtain ⟨w₀, hw₀r⟩ := hr_ne
        let allVerts : Finset V :=
          genU.biUnion fun u ↦ u.2.2.2.choose.biUnion id
        let Dr : ℕ := allVerts.sup fun v ↦ R.oneSkeleton.dist w₀ v
        refine ⟨Dr, genU, fun u hu s hs ↦ ?_, fun z hzcoc hzsupp ↦ ?_⟩
        · have hsSf : Finset.image s Finset.univ ∈ u.2.2.2.choose := by
            by_contra hnot; exact hs (u.2.2.2.choose_spec s hnot)
          have hv_mem : s 0 ∈ allVerts :=
            Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_biUnion.mpr
              ⟨Finset.image s Finset.univ, hsSf, Finset.mem_image_of_mem s (Finset.mem_univ 0)⟩⟩
          exact ⟨s 0, Finset.mem_image_of_mem s (Finset.mem_univ 0), w₀, hw₀r,
            Finset.le_sup (f := fun v ↦ R.oneSkeleton.dist w₀ v) hv_mem⟩
        · have hzMr : z ∈ Mr := ⟨hzcoc, fun s hs v hv ↦ by
            obtain ⟨w, hwr, hdwv⟩ := hzsupp s hs v hv
            exact Set.mem_biUnion hwr hdwv⟩
          have hφz : φ z ∈ Submodule.span ℤ (T : Set (ι → ℤ)) := hT.symm ▸ ⟨z, hzMr, rfl⟩
          rw [Submodule.mem_span_finset] at hφz
          obtain ⟨coeff, hcoeff⟩ := hφz
          let a : CompactSimpCochain R.faces j → ℤ := fun u ↦
            ∑ t ∈ T.filter (fun t ↦ uOf t = u), coeff t
          refine ⟨a, ?_⟩
          have hsum_eq : ∑ u ∈ genU, a u • u = ∑ t ∈ T, coeff t • uOf t := by
            simp only [a, Finset.sum_smul]
            have : ∀ u ∈ genU, ∑ t ∈ T.filter (fun t ↦ uOf t = u), coeff t • u =
                ∑ t ∈ T.filter (fun t ↦ uOf t = u), coeff t • uOf t := fun u _ ↦
              Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
            calc ∑ u ∈ genU, ∑ t ∈ T.filter (fun t ↦ uOf t = u), coeff t • u
                = ∑ u ∈ genU, ∑ t ∈ T.filter (fun t ↦ uOf t = u), coeff t • uOf t :=
                  Finset.sum_congr rfl this
              _ = ∑ t ∈ T, coeff t • uOf t :=
                  Finset.sum_fiberwise_of_maps_to (fun t ht ↦ Finset.mem_image_of_mem uOf ht) _
          rw [hsum_eq, map_sum]
          have hδ_in_Mr : ∑ t ∈ T, compactSimpCoboundary hfin j (coeff t • uOf t) ∈ Mr := by
            refine Mr.sum_mem fun t ht ↦ ?_
            rw [map_zsmul]
            exact Mr.smul_mem _ ((hex_u t).choose_spec ht).1
          apply hφ_inj _ hδ_in_Mr z hzMr
          rw [map_sum]
          calc ∑ t ∈ T, φ (compactSimpCoboundary hfin j (coeff t • uOf t))
              = ∑ t ∈ T, coeff t • t := Finset.sum_congr rfl fun t ht ↦ by
                rw [map_zsmul, map_zsmul, ((hex_u t).choose_spec ht).2]
            _ = φ z := hcoeff.2
      -- Uniform radius `D` across all finitely many representatives `r ∈ Rep`.
      let DrOf : Finset V → ℕ := fun r ↦ if h : r ∈ Rep then (hrep_bound r h).choose else 0
      let D : ℕ := Rep.sup DrOf
      -- For every `(j + 1)`-simplex `σ ∈ R.faces` with `σ.card = j + 2`, choose `b_σ` with
      -- `δ b_σ = z_σ` and `supp(b_σ) ⊆ B(σ, D)`.
      have hex_b : ∀ (σ : Finset V) (hσK : σ ∈ R.faces) (hcard : σ.card = j + 2),
          ∃ b : CompactSimpCochain R.faces j,
            compactSimpCoboundary hfin j b = zOf σ hσK hcard ∧
            ∀ s : Fin (j + 1) → V, b.1 s ≠ 0 →
              ∃ v ∈ Finset.image s Finset.univ, ∃ w ∈ σ, R.oneSkeleton.dist v w ≤ D := by
        intro σ hσK hcard
        obtain ⟨r, hrRep, g, hg⟩ := hRep_cov σ hσK
        let Dr := (hrep_bound r hrRep).choose
        have hDr_le : Dr ≤ D := by
          have h1 : Dr = DrOf r := by simp [DrOf, hrRep, Dr]
          rw [h1]; exact Finset.le_sup hrRep
        obtain ⟨genU, hgenU_supp, hgenU_span⟩ := (hrep_bound r hrRep).choose_spec
        let z' : CompactSimpCochain R.faces (j + 1) :=
          smulCompactCochain X d g⁻¹ (j + 1) (zOf σ hσK hcard)
        have hz'_coc : compactSimpCoboundary hfin (j + 1) z' = 0 := by
          rw [compactSimpCoboundary_smul, hz_coc σ hσK hcard, map_zero]
        have hz'_supp : ∀ s : Fin (j + 2) → V, z'.1 s ≠ 0 →
            ∀ v ∈ Finset.image s Finset.univ, ∃ w ∈ r, R.oneSkeleton.dist w v ≤ D₁ + 2 := by
          intro s hs v hv
          have hgs : (zOf σ hσK hcard).1 (fun i ↦ g • s i) ≠ 0 := by
            simpa [z', smulCompactCochain, inv_inv] using hs
          obtain ⟨i, rfl⟩ : ∃ i, s i = v := by simpa [Finset.mem_image] using hv
          obtain ⟨wσ, hwσ, hdw⟩ := hz_supp σ hσK hcard (fun i ↦ g • s i) hgs (g • s i)
            (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          rw [← hg] at hwσ
          obtain ⟨w, hwr, rfl⟩ := Finset.mem_image.mp hwσ
          rw [rips_oneSkeleton_dist_smul X d g w (s i)] at hdw
          exact ⟨w, hwr, hdw⟩
        obtain ⟨a, ha⟩ := hgenU_span z' hz'_coc hz'_supp
        let b : CompactSimpCochain R.faces j :=
          smulCompactCochain X d g j (∑ u ∈ genU, a u • u)
        refine ⟨b, ?_, fun s hs ↦ ?_⟩
        · rw [compactSimpCoboundary_smul, ha, smulCompactCochain_inv_smul]
        · have hne : (∑ u ∈ genU, a u • u).1 (fun i ↦ g⁻¹ • s i) ≠ 0 := hs
          have hsum_eval : ∀ (T : Finset (CompactSimpCochain R.faces j))
              (F : CompactSimpCochain R.faces j → CompactSimpCochain R.faces j)
              (t : Fin (j + 1) → V), (∑ u ∈ T, F u).1 t = ∑ u ∈ T, (F u).1 t := fun T F t ↦ by
            induction T using Finset.cons_induction with
            | empty => rfl
            | cons x s' hx ih =>
              rw [Finset.sum_cons, Finset.sum_cons, ← ih]
              rfl
          rw [hsum_eval] at hne
          obtain ⟨u, hu, hu_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          have hu_s : u.1 (fun i ↦ g⁻¹ • s i) ≠ 0 := fun h0 ↦
            hu_ne (by change a u * u.1 (fun i ↦ g⁻¹ • s i) = 0; rw [h0, mul_zero])
          obtain ⟨v', hv', w', hw'r, hdist⟩ := hgenU_supp u hu (fun i ↦ g⁻¹ • s i) hu_s
          obtain ⟨i, hi⟩ : ∃ i, g⁻¹ • s i = v' := by simpa [Finset.mem_image] using hv'
          have hsi : s i = g • v' := by rw [← hi, smul_inv_smul]
          refine ⟨s i, Finset.mem_image_of_mem s (Finset.mem_univ i), g • w',
            hg ▸ Finset.mem_image_of_mem _ hw'r, ?_⟩
          rw [hsi, rips_oneSkeleton_dist_smul X d g v' w', SimpleGraph.dist_comm]
          exact hdist.trans hDr_le
      let bOf : Finset V → CompactSimpCochain R.faces j := fun σ ↦
        if h : σ ∈ R.faces ∧ σ.card = j + 2 then (hex_b σ h.1 h.2).choose else 0
      -- Define `h c := ∑ σ ∈ supp(c), c(ord σ) • b_σ`.
      let hFun : CompactSimpCochain R.faces (j + 1) → CompactSimpCochain R.faces j := fun c ↦
        ∑ σ ∈ compactCochainSimplexSupp c,
          if h : σ ∈ R.faces ∧ σ.card = j + 2 then c.1 (canonOrder σ h.2) • bOf σ else 0
      have hFun_eq_sum : ∀ (c : CompactSimpCochain R.faces (j + 1)) (S : Finset (Finset V)),
          compactCochainSimplexSupp c ⊆ S →
          hFun c = ∑ σ ∈ S,
            if h : σ ∈ R.faces ∧ σ.card = j + 2 then c.1 (canonOrder σ h.2) • bOf σ else 0 := by
        intro c S hS
        refine Finset.sum_subset hS fun σ _ hnot ↦ ?_
        split_ifs with h
        · have hc0 : c.1 (canonOrder σ h.2) = 0 := by
            by_contra hne
            have hmem : σ ∈ c.2.2.2.choose := by
              by_contra hnotSf
              exact hne (c.2.2.2.choose_spec (canonOrder σ h.2)
                (by rw [canonOrder_image]; exact hnotSf))
            exact hnot (Finset.mem_filter.mpr ⟨hmem, h.2, h.1, hne⟩)
          rw [hc0, zero_smul]
        · rfl
      let h : CompactSimpCochain R.faces (j + 1) →+ CompactSimpCochain R.faces j :=
        { toFun := hFun
          map_zero' := by
            rw [hFun_eq_sum 0 ∅ (fun σ hσ ↦ by
              obtain ⟨_, _, _, hne⟩ := Finset.mem_filter.mp hσ; exact (hne rfl).elim)]
            simp
          map_add' := fun c₁ c₂ ↦ by
            let S := compactCochainSimplexSupp c₁ ∪ compactCochainSimplexSupp c₂ ∪
              compactCochainSimplexSupp (c₁ + c₂)
            rw [hFun_eq_sum (c₁ + c₂) S Finset.subset_union_right,
              hFun_eq_sum c₁ S (Finset.subset_union_left.trans Finset.subset_union_left),
              hFun_eq_sum c₂ S (Finset.subset_union_right.trans Finset.subset_union_left),
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            split_ifs with h
            · exact add_smul _ _ _
            · rw [add_zero] }
      refine ⟨D, h, fun c hc_coc ↦ ?_, fun c s hs ↦ ?_⟩
      · change compactSimpCoboundary hfin j (hFun c) = c
        dsimp only [hFun]
        rw [map_sum]
        have hterm : ∀ σ ∈ compactCochainSimplexSupp c,
            compactSimpCoboundary hfin j
              (if h : σ ∈ R.faces ∧ σ.card = j + 2 then c.1 (canonOrder σ h.2) • bOf σ else 0) =
            if h : σ ∈ R.faces ∧ σ.card = j + 2 then
              c.1 (canonOrder σ h.2) • zOf σ h.1 h.2 else 0 := fun σ _ ↦ by
          split_ifs with h
          · rw [map_zsmul]
            congr 1
            simp only [bOf, h, and_self, ↓reduceDIte]
            exact (hex_b σ h.1 h.2).choose_spec.1
          · exact map_zero _
        rw [Finset.sum_congr rfl hterm]
        have hsplit : ∑ σ ∈ compactCochainSimplexSupp c,
            (if h : σ ∈ R.faces ∧ σ.card = j + 2 then c.1 (canonOrder σ h.2) • zOf σ h.1 h.2
              else 0) =
            (∑ σ ∈ compactCochainSimplexSupp c,
              if h : σ ∈ R.faces ∧ σ.card = j + 2 then
                c.1 (canonOrder σ h.2) • elemCompactCochain (canonOrder σ h.2)
                  (canonOrder_injective σ h.2) (by rw [canonOrder_image]; exact h.1)
              else 0) -
            h₁ (compactSimpCoboundary hfin (j + 1)
              (∑ σ ∈ compactCochainSimplexSupp c,
                if h : σ ∈ R.faces ∧ σ.card = j + 2 then
                  c.1 (canonOrder σ h.2) • elemCompactCochain (canonOrder σ h.2)
                    (canonOrder_injective σ h.2) (by rw [canonOrder_image]; exact h.1)
                else 0)) := by
          rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          split_ifs with h
          · rw [map_zsmul, map_zsmul, ← smul_sub]
          · rw [map_zero, map_zero, sub_self]
        rw [hsplit, ← compactCochain_eq_sum_elem c (Finset.Subset.refl _), hc_coc, map_zero,
          sub_zero]
      · have hsum_eval : ∀ (T : Finset (Finset V))
            (F : Finset V → CompactSimpCochain R.faces j),
            (∑ σ ∈ T, F σ).1 s = ∑ σ ∈ T, (F σ).1 s := fun T F ↦ by
          induction T using Finset.cons_induction with
          | empty => rfl
          | cons a s' ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons, ← ih]
            rfl
        change (hFun c).1 s ≠ 0 at hs
        dsimp only [hFun] at hs
        rw [hsum_eval] at hs
        obtain ⟨σ, hσsupp, hσne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
        obtain ⟨_, hcard, hσK, hcσne⟩ := Finset.mem_filter.mp hσsupp
        simp only [hσK, hcard, and_self, ↓reduceDIte] at hσne
        have hbne : (bOf σ).1 s ≠ 0 := fun h0 ↦
          hσne (by change c.1 (canonOrder σ hcard) * (bOf σ).1 s = 0; rw [h0, mul_zero])
        simp only [bOf, hσK, hcard, and_self, ↓reduceDIte] at hbne
        obtain ⟨v, hvs, w, hwσ, hdist⟩ := (hex_b σ hσK hcard).choose_spec.2 s hbne
        exact ⟨canonOrder σ hcard, hcσne, v, hvs, w, by rw [canonOrder_image]; exact hwσ, hdist⟩
  exact hdown N n le_rfl (by omega)

end BoundedCochainContraction

section ColumnTwoVanishing

/-- Helper showing vertex neighborhoods in `(X.ripsComplex d).oneSkeleton` are finite. -/
private lemma finite_neighborSet_rips {V : Type u}
    (X : SimpleGraph V) [Fact X.Connected] [X.LocallyFinite] (d : ℕ) (v : V) :
    ((X.ripsComplex d).oneSkeleton.neighborSet v).Finite := by
  classical
  have hfin := rips_star_finite X d v
  have hsub : (X.ripsComplex d).oneSkeleton.neighborSet v ⊆
      ((hfin.toFinset.biUnion id : Finset V) : Set V) := fun w hadj ↦ by
    have hmem : ({v, w} : Finset V) ∈ (X.ripsComplex d).faces :=
      (AbstractSimplicialComplex.oneSkeleton_adj.mp hadj).2
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨{v, w},
      hfin.mem_toFinset.mpr ⟨hmem, Finset.mem_insert_self v {w}⟩,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self w)⟩)
  exact ((hfin.toFinset.biUnion id).finite_toSet.subset hsub)

/-- Helper producing `Metric.IsRoughlyGeodesicFrom oR` on any connected Rips complex metric. -/
private theorem isRoughlyGeodesicFrom_rips {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] {d : ℕ} (hd : 1 ≤ d)
    (oR : (X.ripsComplex d).SimplicialMetric) :
    have _ : Fact (X.ripsComplex d).oneSkeleton.Connected :=
      ⟨SimpleGraph.oneSkeleton_ripsComplex_connected X hconn.out hd⟩
    Metric.IsRoughlyGeodesicFrom oR := by
  have _ : Fact (X.ripsComplex d).oneSkeleton.Connected :=
    ⟨SimpleGraph.oneSkeleton_ripsComplex_connected X hconn.out hd⟩
  have hrg := AbstractSimplicialComplex.isRoughlyGeodesicWith_four_simplicialMetric
    (X.ripsComplex d)
  refine ⟨2 * (3 * 4 + 1), Metric.IsRoughlyGeodesicFromWith.of_rough_between (by norm_num)
    fun x r hr hrx ↦ ?_⟩
  obtain ⟨N, γ, hγ0, hγN, hγ⟩ := hrg.2 oR x
  let m : ℕ := min ⌊r⌋₊ N; have hm_le : m ≤ N := min_le_right _ _
  have h0N := abs_sub_le_iff.mp (hγ (Nat.zero_le N) le_rfl)
  rw [hγ0, hγN, Nat.cast_zero, sub_zero] at h0N
  have h0m := abs_sub_le_iff.mp (hγ (Nat.zero_le m) hm_le)
  rw [hγ0, Nat.cast_zero, sub_zero] at h0m
  have hmN := abs_sub_le_iff.mp (hγ hm_le le_rfl); rw [hγN] at hmN
  have hm_hi : (m : ℝ) ≤ r := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hr)
  have hm_lo : r - 5 ≤ (m : ℝ) := by
    rcases le_total ⌊r⌋₊ N with hle | hle
    · rw [show m = ⌊r⌋₊ from min_eq_left hle]; linarith [Nat.lt_floor_add_one r]
    · rw [show m = N from min_eq_right hle]; linarith
  exact ⟨γ m, by linarith, by linarith, by linarith⟩

/-- **Column 2 of Bestvina–Mess Proposition 2.2**: if compactly supported simplicial cohomology
`H^{k+1}_c(X.ripsComplex d; ℤ)` vanishes for all `k ≥ n`, then there exists a uniform separation
radius `D : ℕ` such that for any open subsets `V ⊆ U'` of `Y = Metric.GromovCompactification oR`
satisfying `inl oR x ∈ V ∧ dist x y ≤ D → inl oR y ∈ U'`, the restriction homomorphism
`H^{n+1}_AS(Y, Z_Y ∪ Vᶜ) →+ H^{n+1}_AS(Y, Z_Y ∪ U'ᶜ)` is identically zero. -/
theorem relASCohomologyIncl_eq_zero_of_combNbhd_subset {V : Type u} [DecidableEq V]
    (X : SimpleGraph V) [hconn : Fact X.Connected] [X.LocallyFinite]
    [Metric.IsGromovHyperbolic X.WithGraphDist]
    {G : Type v} [Group G] [MulAction G V] [X.IsIsometricAction G]
    (hcoc : Finite (MulAction.orbitRel.Quotient G V))
    (d : ℕ) (hd : 1 ≤ d)
    (oR : (X.ripsComplex d).SimplicialMetric) (n : ℕ)
    (hacyc : ∀ k : ℕ, n ≤ k →
      Subsingleton (CompactSimpCohomology (isSubcomplex_faces (X.ripsComplex d))
        (rips_star_finite X d) (k + 1))) :
    have _ : Fact (X.ripsComplex d).oneSkeleton.Connected :=
      ⟨SimpleGraph.oneSkeleton_ripsComplex_connected X hconn.out hd⟩
    have _ : Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist :=
      SimpleGraph.isGromovHyperbolic_oneSkeleton_ripsComplex X hd
    ∃ D : ℕ, ∀ (U' Vset : Set (Metric.GromovCompactification oR)),
      IsOpen U' → IsOpen Vset → (hVU' : Vset ⊆ U') →
      (∀ x y : (X.ripsComplex d).SimplicialMetric,
        Metric.GromovCompactification.inl oR x ∈ Vset → dist x y ≤ (D : ℝ) →
        Metric.GromovCompactification.inl oR y ∈ U') →
      ∀ α : RelASCohomology (Metric.GromovCompactification oR)
          (Set.range (Metric.GromovCompactification.inr oR) ∪ Vsetᶜ) (n + 1),
        relASCohomologyIncl
          (Set.union_subset_union_right _ (Set.compl_subset_compl.mpr hVU')) (n + 1) α = 0 := by
  classical
  let R := X.ripsComplex d
  let hfin := rips_star_finite X d
  have _ : Fact R.oneSkeleton.Connected :=
    ⟨SimpleGraph.oneSkeleton_ripsComplex_connected X hconn.out hd⟩
  have _ : Metric.IsGromovHyperbolic R.oneSkeleton.WithGraphDist :=
    SimpleGraph.isGromovHyperbolic_oneSkeleton_ripsComplex X hd
  let _ : R.oneSkeleton.LocallyFinite := fun v ↦ (finite_neighborSet_rips X d v).fintype
  have _ : ProperSpace R.SimplicialMetric :=
    AbstractSimplicialComplex.properSpace_simplicialMetric_of_locallyFinite R
  have _ : Metric.IsRoughlyGeodesicFrom oR := isRoughlyGeodesicFrom_rips X hd oR
  obtain ⟨Dsec, hsec, hsec_cob, hsec_prop⟩ :=
    exists_bounded_compactSimp_section X hcoc d hd n hacyc
  refine ⟨Dsec + 4, fun U' Vset hU'open hVopen hVU' hsep α ↦ ?_⟩
  let Y := Metric.GromovCompactification oR
  let ZY : Set Y := Set.range (Metric.GromovCompactification.inr oR)
  have hClosedV : IsClosed (ZY ∪ Vsetᶜ) :=
    (Metric.isClosedEmbedding_inr oR).isClosed_range.union hVopen.isClosed_compl
  obtain ⟨W, φ, hφ_rel, hφ_coc, hWopen, hsubW, hφW, hα_eq⟩ :=
    relASCohomology_tautness hClosedV (n + 1) α
  -- `Wᶜ ⊆ range (inl oR) ∩ Vset` is compact, so `inl⁻¹ Wᶜ` is bounded in `R.SimplicialMetric`.
  have hWc_sub_V : Wᶜ ⊆ Vset := fun z hz ↦ by
    by_contra hnotV; exact hz (hsubW (Or.inr hnotV))
  have hWc_sub_inl : Wᶜ ⊆ Set.range (Metric.GromovCompactification.inl oR) := fun z hz ↦ by
    rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
    · exact ⟨x, rfl⟩
    · exact (hz (hsubW (Or.inl ⟨ξ, rfl⟩))).elim
  have hK0_compact : IsCompact (Metric.GromovCompactification.inl oR ⁻¹' Wᶜ) := by
    have hcompW : IsCompact Wᶜ := hWopen.isClosed_compl.isCompact
    have hemb := (Metric.isOpenEmbedding_inl oR).isEmbedding
    have himg : Metric.GromovCompactification.inl oR ''
        (Metric.GromovCompactification.inl oR ⁻¹' Wᶜ) = Wᶜ :=
      Set.image_preimage_eq_iff.mpr hWc_sub_inl
    exact hemb.isCompact_iff.mpr (himg.symm ▸ hcompW)
  obtain ⟨r0, hr0⟩ := hK0_compact.isBounded.subset_closedBall oR
  obtain ⟨u₀, _, hoR_u₀⟩ := AbstractSimplicialComplex.exists_vertex_dist_le_one R oR
  let S_W : Set (Finset V) :=
    {σ | ∃ x ∈ Metric.GromovCompactification.inl oR ⁻¹' Wᶜ, x.toRealization.1.support = σ}
  have hSW_fin : S_W.Finite := by
    let M : ℕ := ⌈max r0 0 + 3⌉₊
    let Bv : Set V := {v : V | R.oneSkeleton.dist u₀ v ≤ M}
    have hBv_fin : Bv.Finite := finite_graphDist_le R.oneSkeleton u₀ M
    refine hBv_fin.toFinset.powerset.finite_toSet.subset ?_
    rintro σ ⟨x, hx, rfl⟩
    refine Finset.mem_powerset.mpr fun v hv ↦ hBv_fin.mem_toFinset.mpr ?_
    have h1 := AbstractSimplicialComplex.dist_vertex_le_of_mem_support R x hv
    have h2 : dist x oR ≤ r0 := Metric.mem_closedBall.mp (hr0 hx)
    have htri := dist_triangle4
      (AbstractSimplicialComplex.SimplicialMetric.vertex R u₀) oR x
      (AbstractSimplicialComplex.SimplicialMetric.vertex R v)
    rw [dist_comm (AbstractSimplicialComplex.SimplicialMetric.vertex R u₀) oR,
      dist_comm oR x, AbstractSimplicialComplex.dist_vertex] at htri
    have hM : max r0 0 + 3 ≤ (M : ℝ) := Nat.le_ceil _
    have hr0_le : r0 ≤ max r0 0 := le_max_left _ _
    have hcast : ((R.oneSkeleton.dist u₀ v : ℕ) : ℝ) ≤ (M : ℝ) := by linarith
    exact Nat.cast_le.mp hcast
  have hSW_ne : ∀ σ ∈ S_W, σ.Nonempty := by
    rintro σ ⟨x, _, rfl⟩
    exact (R.isRelLowerSet_faces (AbstractSimplicialComplex.support_mem R x.toRealization)).1
  let L_W : Set (Finset V) := closedStarSubcomplex R S_W
  have hLW : IsSubcomplex L_W := isSubcomplex_closedStarSubcomplex R S_W
  have hLWK : L_W ⊆ R.faces := closedStarSubcomplex_subset_faces R S_W
  have hLWfin : L_W.Finite := finite_closedStarSubcomplex R hfin hSW_fin hSW_ne
  have hExtLW_W : combExterior R oR L_W ⊆ W := by
    intro z hz
    by_contra hzW
    obtain ⟨x, hx⟩ := hWc_sub_inl hzW
    have hxK0 : x ∈ Metric.GromovCompactification.inl oR ⁻¹' Wᶜ := by rwa [Set.mem_preimage, hx]
    have hxInt : x ∈ combInterior R L_W :=
      mem_combInterior_closedStarSubcomplex R ⟨x, hxK0, rfl⟩
    exact hz ⟨x, hxInt, hx⟩
  -- Lift `α` to `K_W := combExterior L_W ∪ (ZY ∪ Vsetᶜ) ⊆ W`.
  let K_W : Set Y := combExterior R oR L_W ∪ (ZY ∪ Vsetᶜ)
  have hKW_W : K_W ⊆ W := Set.union_subset hExtLW_W hsubW
  have hφ_relKW : asCochainMk φ ∈ relASCochainSubgroup Y K_W (n + 1) := by
    rw [← asRestrict_eq_zero_iff_mem, asRestrict_asCochainMk, asCochainMk_eq_zero_iff]
    refine ⟨{univ}, by simp, by simp, fun _ _ t _ ↦ ?_⟩
    exact hφW (Subtype.val ∘ t) (by rintro _ ⟨i, rfl⟩; exact hKW_W (t i).2)
  have hφ_cocKW : (⟨asCochainMk φ, hφ_relKW⟩ : RelASCochain Y K_W (n + 1)) ∈
      relASCocycleSubgroup Y K_W (n + 1) := by
    rw [mem_relASCocycleSubgroup_iff]; ext1
    exact show asCoboundary Y (n + 1) (asCochainMk φ) = 0 from congrArg Subtype.val hφ_coc
  let α_KW : RelASCohomology Y K_W (n + 1) :=
    QuotientAddGroup.mk' (relASCoboundarySubgroup Y K_W (n + 1))
      ⟨⟨asCochainMk φ, hφ_relKW⟩, hφ_cocKW⟩
  have hα_from_KW : relASCohomologyIncl Set.subset_union_right (n + 1) α_KW = α := by
    rw [← hα_eq, relASCohomologyIncl_mk]
    congr 1
  let α_LW : RelASCohomology Y (combExterior R oR L_W) (n + 1) :=
    relASCohomologyIncl Set.subset_union_left (n + 1) α_KW
  -- Pull `α_LW` to `RelSimpCohomology hLW (∂L_W) (n + 1)` and apply `hsec`.
  let eLW := simpToCompactificationEquiv R hfin oR hLW hLWK hLWfin (n + 1)
  let β_LW := eLW.symm α_LW
  obtain ⟨f, hf_eq⟩ := QuotientAddGroup.mk'_surjective
    (relSimpCoboundarySubgroup hLW (isSubcomplex_combBoundary (K := R.faces) hLW) (n + 1)) β_LW
  let f_c : CompactSimpCochain R.faces (n + 1) := relSimpToCompact hLWK hLWfin (n + 1) f.1
  have hfc_coc : compactSimpCoboundary hfin (n + 1) f_c = 0 := by
    rw [compactSimpCoboundary_relSimpToCompact hLW hLWK hLWfin hfin (n + 1) f.1,
      show relSimpCoboundary (isSubcomplex_combBoundary (K := R.faces) hLW) (n + 1) f.1 = 0
        from f.2, map_zero]
  let g : CompactSimpCochain R.faces n := hsec f_c
  have hg_cob : compactSimpCoboundary hfin n g = f_c := hsec_cob f_c hfc_coc
  -- Build the enlarged finite subcomplex `L_g := L_W ∪ closedStarSubcomplex R S_g`.
  let S_g : Set (Finset V) :=
    {σ ∈ R.faces | ∃ s : Fin (n + 1) → V, g.1 s ≠ 0 ∧ Finset.image s Finset.univ = σ}
  have hSg_fin : S_g.Finite := by
    obtain ⟨Sf, hSf⟩ := g.2.2.2
    refine Sf.finite_toSet.subset ?_
    rintro σ ⟨_, s, hs, rfl⟩
    by_contra hnot; exact hs (hSf s hnot)
  have hSg_ne : ∀ σ ∈ S_g, σ.Nonempty := fun _ h ↦ (R.isRelLowerSet_faces h.1).1
  let L_g : Set (Finset V) := L_W ∪ closedStarSubcomplex R S_g
  have hLg : IsSubcomplex L_g := isSubcomplex_union hLW (isSubcomplex_closedStarSubcomplex R S_g)
  have hLW_sub_Lg : L_W ⊆ L_g := Set.subset_union_left
  have hLgK : L_g ⊆ R.faces := Set.union_subset hLWK (closedStarSubcomplex_subset_faces R S_g)
  have hLgfin : L_g.Finite := hLWfin.union (finite_closedStarSubcomplex R hfin hSg_fin hSg_ne)
  -- `g` gives a bounding cochain in `RelSimpCochain L_g (∂L_g) n` for zero-extended `f`.
  let g_rel : RelSimpCochain L_g (combBoundary R.faces L_g) n :=
    ⟨g.1,
     fun s hs ↦ by
       by_cases hsK : Finset.image s Finset.univ ∈ R.faces
       · by_contra hne
         have hmem : Finset.image s Finset.univ ∈ S_g := ⟨hsK, s, hne, rfl⟩
         exact hs (Or.inr ⟨hsK, _, hsK, ⟨_, hmem, Finset.Subset.refl _⟩, Finset.Subset.refl _⟩)
       · exact g.2.1 s hsK,
     fun s hs ↦ by
       by_contra hne
       obtain ⟨hs1, τ, hτK, hτnot, hsub⟩ := hs
       have hmem : Finset.image s Finset.univ ∈ S_g := ⟨hLgK hs1, s, hne, rfl⟩
       exact hτnot (Or.inr ⟨hτK, τ, hτK, ⟨_, hmem, hsub⟩, Finset.Subset.refl _⟩),
     g.2.2.1⟩
  have hβ_ext_zero :
      relSimpZeroExtendCohomology (K := R.faces) hLW hLg hLW_sub_Lg hLgK (n + 1) β_LW = 0 := by
    rw [← hf_eq, relSimpZeroExtendCohomology_mk_succ_eq_zero_iff]
    refine ⟨g_rel, fun s ↦ ?_⟩
    have h1 := compactSimpCoboundary_relSimpToCompact hLg hLgK hLgfin hfin n g_rel
    have h2 : relSimpToCompact hLgK hLgfin n g_rel = g := by ext t; rfl
    rw [h2, hg_cob] at h1
    exact congrArg (fun u : CompactSimpCochain R.faces (n + 1) ↦ u.1 s) h1.symm
  have hα_Lg_zero :
      relASCohomologyIncl (combExterior_anti R oR hLW_sub_Lg) (n + 1) α_LW = 0 := by
    have hnat := simpToCompactificationEquiv_natural R hfin oR hLW hLg hLW_sub_Lg hLgK hLgfin
      (n + 1) β_LW
    have heq : eLW β_LW = α_LW := AddEquiv.apply_symm_apply eLW α_LW
    change relASCohomologyIncl (combExterior_anti R oR hLW_sub_Lg) (n + 1) (eLW β_LW) = _ at hnat
    rw [heq, hβ_ext_zero, map_zero] at hnat
    exact hnat
  -- Show `ZY ∪ U'ᶜ ⊆ combExterior R oR L_g` using `hsep` and `D = Dsec + 4`.
  have hU'c_sub_Lg : ZY ∪ U'ᶜ ⊆ combExterior R oR L_g := by
    refine Set.union_subset (range_inr_subset_combExterior R oR L_g) fun z hz ↦ ?_
    rcases z.eq_inl_or_eq_inr with ⟨y, rfl⟩ | ⟨ξ, rfl⟩
    · intro ⟨y', hy'Int, hyEq⟩
      have hy'eq : y' = y := (Metric.isOpenEmbedding_inl oR).injective hyEq
      rw [hy'eq] at hy'Int
      have hyLg : y.toRealization.1.support ∈ L_g := hy'Int.1
      have hface_dist : ∀ {τ : Finset V}, τ ∈ R.faces → ∀ a ∈ τ, ∀ b ∈ τ,
          dist (AbstractSimplicialComplex.SimplicialMetric.vertex R a)
            (AbstractSimplicialComplex.SimplicialMetric.vertex R b) ≤ 1 := fun {τ} hτ a ha b hb ↦ by
        rw [AbstractSimplicialComplex.dist_vertex]
        by_cases hab : a = b
        · subst hab; simp
        · have hpair : ({a, b} : Finset V) ∈ R.faces :=
            R.isRelLowerSet_faces.mem_of_le hτ
              (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
              (Finset.insert_nonempty a {b})
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr
            (AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hab, hpair⟩)]
          norm_num
      obtain ⟨u, huy⟩ := (R.isRelLowerSet_faces
        (AbstractSimplicialComplex.support_mem R y.toRealization)).1
      have huy_dist : dist (AbstractSimplicialComplex.SimplicialMetric.vertex R u) y ≤ 1 := by
        rw [dist_comm]
        exact AbstractSimplicialComplex.dist_vertex_le_of_mem_support R y huy
      rcases hyLg with ⟨_, τ, hτK, ⟨σW, ⟨x, hxK0, hxsupp⟩, hσWτ⟩, hyτ⟩ |
        ⟨_, τ, hτK, ⟨σg, ⟨_, s, hgs, rfl⟩, hσgτ⟩, hyτ⟩
      · obtain ⟨v₀, hv₀⟩ := (R.isRelLowerSet_faces
          (AbstractSimplicialComplex.support_mem R x.toRealization)).1
        have hxv₀ := AbstractSimplicialComplex.dist_vertex_le_of_mem_support R x hv₀
        have hv₀u := hface_dist hτK v₀ (hσWτ (hxsupp ▸ hv₀)) u (hyτ huy)
        have hxy : dist x y ≤ ((Dsec + 4 : ℕ) : ℝ) := by
          have htri := dist_triangle4 x
            (AbstractSimplicialComplex.SimplicialMetric.vertex R v₀)
            (AbstractSimplicialComplex.SimplicialMetric.vertex R u) y
          push_cast; linarith
        exact hz (hsep x y (hWc_sub_V hxK0) hxy)
      · obtain ⟨t, htfc, vg, hvg, w₁, hw₁, hdist_gw⟩ := hsec_prop f_c s hgs
        have htLW : Finset.image t Finset.univ ∈ L_W := by
          by_contra hnot; exact htfc (f.1.eq_zero_of_not_mem hnot)
        obtain ⟨_, τW, hτWK, ⟨σW, ⟨x, hxK0, hxsupp⟩, hσWτW⟩, htτW⟩ := htLW
        obtain ⟨v₀, hv₀⟩ := (R.isRelLowerSet_faces
          (AbstractSimplicialComplex.support_mem R x.toRealization)).1
        have hxv₀ := AbstractSimplicialComplex.dist_vertex_le_of_mem_support R x hv₀
        have hv₀w₁ := hface_dist hτWK v₀ (hσWτW (hxsupp ▸ hv₀)) w₁ (htτW hw₁)
        have hw₁vg : dist (AbstractSimplicialComplex.SimplicialMetric.vertex R w₁)
            (AbstractSimplicialComplex.SimplicialMetric.vertex R vg) ≤ (Dsec : ℝ) := by
          rw [AbstractSimplicialComplex.dist_vertex, SimpleGraph.dist_comm]
          exact_mod_cast hdist_gw
        have hvgu := hface_dist hτK vg (hσgτ hvg) u (hyτ huy)
        have hxy : dist x y ≤ ((Dsec + 4 : ℕ) : ℝ) := by
          have h1 := dist_triangle4 x
            (AbstractSimplicialComplex.SimplicialMetric.vertex R v₀)
            (AbstractSimplicialComplex.SimplicialMetric.vertex R w₁)
            (AbstractSimplicialComplex.SimplicialMetric.vertex R vg)
          have h2 := dist_triangle x
            (AbstractSimplicialComplex.SimplicialMetric.vertex R vg)
            (AbstractSimplicialComplex.SimplicialMetric.vertex R u)
          have h3 := dist_triangle x
            (AbstractSimplicialComplex.SimplicialMetric.vertex R u) y
          push_cast; linarith
        exact hz (hsep x y (hWc_sub_V hxK0) hxy)
    · exact range_inr_subset_combExterior R oR L_g ⟨ξ, rfl⟩
  -- Complete the commutative diamond: `ZY ∪ U'ᶜ ⊆ ZY ∪ Vᶜ ⊆ K_W` and
  -- `ZY ∪ U'ᶜ ⊆ combExterior L_g ⊆ combExterior L_W ⊆ K_W`.
  rw [← hα_from_KW, relASCohomologyIncl_comp]
  have hpath : relASCohomologyIncl
      ((Set.union_subset_union_right ZY (Set.compl_subset_compl.mpr hVU')).trans
        Set.subset_union_right) (n + 1) α_KW =
      relASCohomologyIncl hU'c_sub_Lg (n + 1)
        (relASCohomologyIncl (combExterior_anti R oR hLW_sub_Lg) (n + 1) α_LW) := by
    dsimp only [α_LW]
    rw [relASCohomologyIncl_comp, relASCohomologyIncl_comp]
  rw [hpath, hα_Lg_zero, map_zero]

end ColumnTwoVanishing

end PaperLib
