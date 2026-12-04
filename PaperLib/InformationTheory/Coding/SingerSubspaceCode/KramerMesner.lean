/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.Coding.SingerSubspaceCode.SubspaceDesign
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Kramer–Mesner Orbit Incidence Matrices for Automorphism-Invariant Subspace Codes

This module develops the general Kramer–Mesner / Braun–Kerber–Laue / Kohnert–Kurz orbit-reduction
theory for subspace codes and subspace designs invariant under a group $G$ acting $F$-linearly on a
module $V$:

1. **Linear group actions on `Grassmannian` and $G$-invariant subspace codes
   (`PaperLib.Grassmannian.instMulAction`, `PaperLib.SubspaceDesign.IsGroupInvariant`)**:
   pushforward action of any group $G$ with `[DistribMulAction G V] [SMulCommClass G F V]` on
   $\mathrm{Gr}_F(k, V)$, exact preservation of subspace containment
   ($W \le U \leftrightarrow g \cdot W \le g \cdot U$) and subspace distance, and $G$-invariance of
   subspace codes.
2. **Orbit space and Kramer–Mesner orbit incidence matrix (`PaperLib.SubspaceDesign.SubspaceOrbit`,
   `PaperLib.SubspaceDesign.orbitSize`, `PaperLib.SubspaceDesign.kramerMesnerMatrix`)**: orbit
   decomposition of $G$-invariant constant-dimension codes, well-definedness of
   $M^G_{\Omega, \omega} = \#\{U \in \omega \mid W \le U\}$ independent of the representative
   $W \in \Omega$, column-sum identity connecting $M^G$ to
   `PaperLib.SubspaceDesign.subspaceIncidenceMatrix`, and exact $(0/1)$-Diophantine
   characterizations for $G$-invariant constant-dimension codes ($= m$ and $\ge m$ formulations)
   and $G$-invariant $q$-Steiner systems ($M^G x = \mathbf{1}$).
3. **Admissible column pruning, compatibility `SimpleGraph`, weighted cliques, and subgroup
   monotonicity (`PaperLib.SubspaceDesign.IsAdmissibleOrbit`,
   `PaperLib.SubspaceDesign.orbitCompatibilityGraph`)**: forced vanishing $x_\omega = 0$ on orbits
   with entries $M^G_{\Omega, \omega} \ge 2$, equivalence of `IsAdmissibleOrbit` with internal
   orbit minimum distance $\ge 2d$, exact correspondence between $G$-invariant codes and weighted
   cliques in `orbitCompatibilityGraph`, valid linear inequalities $\sum_{\omega \in I} x_\omega
   \le 1$ on independent sets, and subgroup monotonicity.

## Main declarations

* `PaperLib.Grassmannian.instMulAction`, `PaperLib.Grassmannian.smul_def`,
  `PaperLib.Grassmannian.smul_submodule`,
  `PaperLib.Grassmannian.smul_submodule_le_smul_submodule_iff`,
  `PaperLib.Grassmannian.subspaceDist_smul`.
* `PaperLib.SubspaceDesign.IsGroupInvariant`,
  `PaperLib.SubspaceDesign.isGroupInvariant_iff_image_eq`,
  `PaperLib.SubspaceDesign.IsGroupInvariant.subgroup`,
  `PaperLib.SubspaceDesign.IsGroupInvariant.mono`.
* `PaperLib.SubspaceDesign.SubspaceOrbit`, `PaperLib.SubspaceDesign.orbitMk`,
  `PaperLib.SubspaceDesign.orbitSize`, `PaperLib.SubspaceDesign.orbitUnion`,
  `PaperLib.SubspaceDesign.kramerMesnerMatrix`,
  `PaperLib.SubspaceDesign.kramerMesnerMatrix_mk_eq_sum_subspaceIncidenceMatrix`.
* `PaperLib.SubspaceDesign.exists_groupInvariant_constantDimCode_iff_mulVec_kramerMesnerMatrix`,
  `PaperLib.SubspaceDesign.exists_groupInvariant_constantDimCode_ge_iff_mulVec_kramerMesnerMatrix`,
  `PaperLib.SubspaceDesign.exists_groupInvariant_steinerSystem_iff_mulVec_kramerMesnerMatrix`.
* `PaperLib.SubspaceDesign.IsAdmissibleOrbit`, `PaperLib.SubspaceDesign.AdmissibleOrbit`,
  `PaperLib.SubspaceDesign.eq_zero_of_not_isAdmissibleOrbit`,
  `PaperLib.SubspaceDesign.isAdmissibleOrbit_iff_hasMinSubspaceDist`,
  `PaperLib.SubspaceDesign.orbitCompatibilityGraph`,
  `PaperLib.SubspaceDesign.isIndepSet_rowSupport`,
  `PaperLib.SubspaceDesign.exists_groupInvariant_constantDimCode_iff_isClique`,
  `PaperLib.SubspaceDesign.sum_le_one_of_isIndepSet`.
* `PaperLib.SubspaceDesign.instNontrivialSubspaceOrbitBot`,
  `PaperLib.SubspaceDesign.exists_groupInvariant_code_gl_fin_two`: concrete witnesses.

## References

* E. S. Kramer and D. M. Mesner, *$t$-designs on hypergraphs*, Discrete Math. 15 (1976), 263–296,
  `doi:10.1016/0012-365x(76)90030-3`.
* M. Braun, T. Etzion, P. R. J. Östergård, A. Vardy, and A. Wassermann, *Existence of q-analogs of
  Steiner systems*, Forum Math. Pi 4 (2016), `doi:10.1017/fmp.2016.5`.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, `doi:10.1016/s0924-6509(08)x7030-8`, ISBN `0-444-85193-3`.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  2003, ISBN `978-0-521-78280-7`.
-/

public section

open scoped BigOperators Matrix

/-! ### 1. Linear group actions on `Grassmannian` -/

namespace PaperLib.Grassmannian

section Action

variable {G F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] {k s : ℕ}
  [Group G] [DistribMulAction G V] [SMulCommClass G F V]

/-- Any group $G$ acting $F$-linearly on $V$ acts on $\mathrm{Gr}_F(k, V)$ by pushing subspaces
forward along `DistribMulAction.toLinearEquiv F V g`. -/
instance instMulAction : MulAction G (Grassmannian F k V) where
  smul g U := _root_.Grassmannian.mapEquiv (DistribMulAction.toLinearEquiv F V g) U
  one_smul U := by
    apply _root_.Grassmannian.ext
    change U.submodule.map (DistribMulAction.toLinearEquiv F V (1 : G)).toLinearMap = U.submodule
    ext x; simp
  mul_smul g₁ g₂ U := by
    apply _root_.Grassmannian.ext
    change U.submodule.map (DistribMulAction.toLinearEquiv F V (g₁ * g₂)).toLinearMap =
      (U.submodule.map (DistribMulAction.toLinearEquiv F V g₂).toLinearMap).map
        (DistribMulAction.toLinearEquiv F V g₁).toLinearMap
    ext x; simp [mul_smul]

theorem smul_def (g : G) (U : Grassmannian F k V) :
    g • U = _root_.Grassmannian.mapEquiv (DistribMulAction.toLinearEquiv F V g) U := rfl

@[simp, grind =]
theorem smul_submodule (g : G) (U : Grassmannian F k V) :
    (g • U).submodule = U.submodule.map (DistribMulAction.toLinearEquiv F V g).toLinearMap := rfl

@[simp]
theorem mem_smul_iff (g : G) (U : Grassmannian F k V) (v : V) :
    v ∈ g • U ↔ g⁻¹ • v ∈ U := by
  rw [← _root_.Grassmannian.mem_submodule_iff, smul_submodule, Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    change g⁻¹ • (g • u) ∈ U
    simpa [inv_smul_smul] using hu
  · intro hv
    exact ⟨g⁻¹ • v, hv, smul_inv_smul g v⟩

/-- Linear group actions preserve subspace containment in both directions:
$g \cdot W \le g \cdot U \iff W \le U$. -/
theorem smul_submodule_le_smul_submodule_iff (g : G)
    (W : Grassmannian F s V) (U : Grassmannian F k V) :
    (g • W).submodule ≤ (g • U).submodule ↔ W.submodule ≤ U.submodule := by
  constructor
  · intro h v hv
    have hgv : g • v ∈ (g • W).submodule := by
      rw [smul_submodule, Submodule.mem_map]
      exact ⟨v, hv, rfl⟩
    have hgu := h hgv
    rw [_root_.Grassmannian.mem_submodule_iff, mem_smul_iff, inv_smul_smul] at hgu
    exact hgu
  · intro h
    rw [smul_submodule, smul_submodule]
    exact Submodule.map_mono h

/-- Linear group actions act by isometries for `SubspaceCode.subspaceDist`. -/
theorem subspaceDist_smul (g : G) (U : Grassmannian F k V) (W : Grassmannian F s V) :
    SubspaceCode.subspaceDist (g • U).submodule (g • W).submodule =
      SubspaceCode.subspaceDist U.submodule W.submodule := by
  rw [smul_submodule, smul_submodule]
  exact SubspaceCode.subspaceDist_map (DistribMulAction.toLinearEquiv F V g)
    U.submodule W.submodule

end Action

end PaperLib.Grassmannian

namespace PaperLib.SubspaceDesign

/-! ### 2. $G$-invariant subspace codes and Grassmannian orbits -/

section GroupInvariance

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- A subspace code $C \subseteq \mathcal{L}(V)$ is *$G$-invariant* if every $g \in G$ maps every
codeword $U \in C$ back into $C$. -/
@[expose]
def IsGroupInvariant (G : Type*) [Group G] [DistribMulAction G V] [SMulCommClass G F V]
    (C : Set (Submodule F V)) : Prop :=
  ∀ g : G, ∀ U ∈ C, U.map (DistribMulAction.toLinearEquiv F V g).toLinearMap ∈ C

/-- Definitional unfolding of `PaperLib.SubspaceDesign.IsGroupInvariant`. -/
theorem isGroupInvariant_def (G : Type*) [Group G] [DistribMulAction G V] [SMulCommClass G F V]
    (C : Set (Submodule F V)) :
    IsGroupInvariant G C =
      ∀ g : G, ∀ U ∈ C, U.map (DistribMulAction.toLinearEquiv F V g).toLinearMap ∈ C := rfl

/-- Equivalent set-equality characterization: $C$ is $G$-invariant iff
$\{g(U) \mid U \in C\} = C$ for every $g \in G$. -/
theorem isGroupInvariant_iff_image_eq (G : Type*) [Group G] [DistribMulAction G V]
    [SMulCommClass G F V] {C : Set (Submodule F V)} :
    IsGroupInvariant G C ↔
      ∀ g : G, (Submodule.map (DistribMulAction.toLinearEquiv F V g).toLinearMap) '' C = C := by
  constructor
  · intro hinv g
    ext U
    constructor
    · rintro ⟨W, hW, rfl⟩
      exact hinv g W hW
    · intro hU
      refine ⟨U.map (DistribMulAction.toLinearEquiv F V g⁻¹).toLinearMap, hinv g⁻¹ U hU, ?_⟩
      ext x
      simp [smul_inv_smul]
  · intro heq g U hU
    rw [← heq g]
    exact ⟨U, hU, rfl⟩

/-- Restriction of $G$-invariance to any subgroup $H \le G$. -/
theorem IsGroupInvariant.subgroup {G : Type*} [Group G] [DistribMulAction G V]
    [SMulCommClass G F V] {C : Set (Submodule F V)} (hC : IsGroupInvariant G C) (H : Subgroup G) :
    IsGroupInvariant H C :=
  fun g U hU ↦ hC g.1 U hU

/-- Monotonicity of subgroup invariance: if $H_1 \le H_2 \le G$, every $H_2$-invariant code is
$H_1$-invariant. -/
theorem IsGroupInvariant.mono {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G F V]
    {H₁ H₂ : Subgroup G} (hle : H₁ ≤ H₂) {C : Set (Submodule F V)} (hC : IsGroupInvariant H₂ C) :
    IsGroupInvariant H₁ C :=
  fun g U hU ↦ hC ⟨g.1, hle g.2⟩ U hU

/-- For a Grassmannian point $U \in \mathrm{Gr}_F(k, V)$ and a $G$-invariant code $C$,
membership in $C$ is constant along the $G$-orbit of $U$. -/
theorem IsGroupInvariant.mem_smul_iff {G : Type*} [Group G] [DistribMulAction G V]
    [SMulCommClass G F V] {C : Set (Submodule F V)} (hC : IsGroupInvariant G C) {k : ℕ}
    (g : G) (U : Grassmannian F k V) :
    (g • U).submodule ∈ C ↔ U.submodule ∈ C := by
  constructor
  · intro h
    have h' := hC g⁻¹ (g • U).submodule h
    have heq : ((g⁻¹ : G) • (g • U)).submodule = U.submodule := by rw [inv_smul_smul]
    exact heq ▸ h'
  · intro h
    exact hC g U.submodule h

end GroupInvariance

/-- The quotient space $\mathrm{Gr}_F(k, V) / G$ of $G$-orbits on $k$-dimensional subspaces of
$V$. -/
abbrev SubspaceOrbit (G : Type*) (F : Type*) [DivisionRing F] (k : ℕ) (V : Type*)
    [AddCommGroup V] [Module F V] [Group G] [DistribMulAction G V] [SMulCommClass G F V] :
    Type _ :=
  MulAction.orbitRel.Quotient G (Grassmannian F k V)

section SubspaceOrbits

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- Canonical projection sending $U \in \mathrm{Gr}_F(k, V)$ to its $G$-orbit in
`SubspaceOrbit G F k V`. -/
@[expose]
def orbitMk (G : Type*) {k : ℕ} [Group G] [DistribMulAction G V] [SMulCommClass G F V]
    (U : Grassmannian F k V) : SubspaceOrbit G F k V :=
  Quotient.mk'' U

theorem orbitMk_def (G : Type*) {k : ℕ} [Group G] [DistribMulAction G V] [SMulCommClass G F V]
    (U : Grassmannian F k V) :
    orbitMk G U = Quotient.mk'' U := rfl

/-- The quotient projection `orbitMk G` onto Grassmannian $G$-orbits is surjective. -/
theorem orbitMk_surjective (G : Type*) {k : ℕ} [Group G] [DistribMulAction G V]
    [SMulCommClass G F V] :
    Function.Surjective (orbitMk G : Grassmannian F k V → SubspaceOrbit G F k V) :=
  fun Ω ↦ Quotient.inductionOn' Ω fun U ↦ ⟨U, rfl⟩

@[simp]
theorem orbitMk_smul {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G F V] {k : ℕ}
    (g : G) (U : Grassmannian F k V) :
    orbitMk G (g • U) = orbitMk G U :=
  Quotient.sound' ⟨g, rfl⟩

/-- A subspace $U \in \mathrm{Gr}_F(k, V)$ belongs to `ω.orbit` if and only if `orbitMk G U = ω`. -/
theorem mem_orbit_iff_orbitMk_eq {G : Type*} [Group G] [DistribMulAction G V]
    [SMulCommClass G F V] {k : ℕ} {U : Grassmannian F k V} {ω : SubspaceOrbit G F k V} :
    U ∈ ω.orbit ↔ orbitMk G U = ω :=
  MulAction.orbitRel.Quotient.mem_orbit

/-- Over a finite division ring $F$, the orbit quotient `SubspaceOrbit G F k V` of a
finite-dimensional space $V$ is finite. -/
instance instFiniteSubspaceOrbit {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G F V]
    [Finite F] [FiniteDimensional F V] (k : ℕ) :
    Finite (SubspaceOrbit G F k V) :=
  Quot.finite _

/-- The cardinality $|\omega|$ of a Grassmannian $G$-orbit $\omega \in \mathrm{Gr}_F(k, V) / G$. -/
noncomputable def orbitSize {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G F V]
    {k : ℕ} (ω : SubspaceOrbit G F k V) : ℕ :=
  Nat.card ω.orbit

theorem orbitSize_def {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G F V] {k : ℕ}
    (ω : SubspaceOrbit G F k V) :
    orbitSize ω = Nat.card ω.orbit := by rfl

/-- Every Grassmannian $G$-orbit of a finite-dimensional space over a finite division ring has
positive cardinality. -/
theorem orbitSize_pos {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G F V]
    [Finite F] [FiniteDimensional F V] {k : ℕ} (ω : SubspaceOrbit G F k V) :
    0 < orbitSize ω := by
  have : Nonempty ω.orbit := ω.nonempty_orbit.to_subtype; exact Nat.card_pos

/-- Over a finite division ring $F$, the orbit sizes partition $\mathrm{Gr}_F(k, V)$:
$\sum_\omega |\omega| = \binom{\dim_F V}{k}_{|F|}$. -/
theorem sum_orbitSize_eq_qBinom {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G F V]
    [Finite F] [FiniteDimensional F V] {k : ℕ} [Fintype (SubspaceOrbit G F k V)] :
    ∑ ω : SubspaceOrbit G F k V, orbitSize ω =
      qBinom (Nat.card F) (Module.finrank F V) k := by
  classical
  have : Fintype (Grassmannian F k V) := Fintype.ofFinite _
  have hpart : ∀ ω : SubspaceOrbit G F k V,
      orbitSize ω = (Finset.univ.filter fun U : Grassmannian F k V ↦ orbitMk G U = ω).card := by
    intro ω
    have heq : ω.orbit ≃ {U : Grassmannian F k V // orbitMk G U = ω} :=
      Equiv.subtypeEquivRight fun _ ↦ mem_orbit_iff_orbitMk_eq
    rw [orbitSize_def, Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [hpart]
  rw [Finset.card_eq_sum_card_fiberwise
    (f := (orbitMk G : Grassmannian F k V → SubspaceOrbit G F k V))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _) |>.symm,
    Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_grassmannian]

/-- The subspace code formed by taking the union of a set $S$ of Grassmannian $G$-orbits. -/
@[expose]
def orbitUnion {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G F V] {k : ℕ}
    (S : Set (SubspaceOrbit G F k V)) : Set (Submodule F V) :=
  {U | ∃ Ug : Grassmannian F k V, orbitMk G Ug ∈ S ∧ Ug.submodule = U}

theorem orbitUnion_def {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G F V] {k : ℕ}
    (S : Set (SubspaceOrbit G F k V)) :
    orbitUnion S = {U | ∃ Ug : Grassmannian F k V, orbitMk G Ug ∈ S ∧ Ug.submodule = U} := rfl

@[simp]
theorem submodule_mem_orbitUnion_iff {G : Type*} [Group G] [DistribMulAction G V]
    [SMulCommClass G F V] {k : ℕ} {S : Set (SubspaceOrbit G F k V)} (U : Grassmannian F k V) :
    U.submodule ∈ orbitUnion S ↔ orbitMk G U ∈ S := by
  constructor
  · rintro ⟨Ug, hUg, heq⟩
    exact _root_.Grassmannian.ext heq ▸ hUg
  · intro hU
    exact ⟨U, hU, rfl⟩

/-- For any set $S$ of $k$-subspace $G$-orbits, `orbitUnion S` is a constant-dimension-$k$ code. -/
theorem isConstantDimCode_orbitUnion {G : Type*} [Group G] [DistribMulAction G V]
    [SMulCommClass G F V] {k : ℕ} (S : Set (SubspaceOrbit G F k V)) :
    SubspaceCode.IsConstantDimCode k (orbitUnion S) := by
  rintro _ ⟨Ug, _, rfl⟩; exact Ug.finrank_submodule

/-- For any set $S$ of $k$-subspace $G$-orbits, `orbitUnion S` is $G$-invariant. -/
theorem isGroupInvariant_orbitUnion {G : Type*} [Group G] [DistribMulAction G V]
    [SMulCommClass G F V] {k : ℕ} (S : Set (SubspaceOrbit G F k V)) :
    IsGroupInvariant G (orbitUnion S) := by
  rintro g _ ⟨Ug, hUg, rfl⟩; exact ⟨g • Ug, by simpa using hUg, rfl⟩

/-- Every $G$-invariant constant-dimension-$k$ code $C$ equals `orbitUnion S` for
$S = \{\omega \mid \forall U \in \omega,\; U \in C\}$. -/
theorem eq_orbitUnion_of_isConstantDimCode_of_isGroupInvariant {G : Type*} [Group G]
    [DistribMulAction G V] [SMulCommClass G F V] [FiniteDimensional F V] {k : ℕ}
    {C : Set (Submodule F V)}
    (hdim : SubspaceCode.IsConstantDimCode k C) (hinv : IsGroupInvariant G C) :
    C = orbitUnion {ω : SubspaceOrbit G F k V | ∀ U ∈ ω.orbit, U.submodule ∈ C} := by
  ext U
  constructor
  · intro hU
    let Ug : Grassmannian F k V := ⟨U, inferInstance, hdim U hU⟩
    refine ⟨Ug, ?_, rfl⟩
    intro W hW
    rw [mem_orbit_iff_orbitMk_eq] at hW
    obtain ⟨g, rfl⟩ := Quotient.exact' hW
    exact (hinv.mem_smul_iff g Ug).mpr hU
  · rintro ⟨Ug, hUg, rfl⟩
    exact hUg Ug (mem_orbit_iff_orbitMk_eq.mpr rfl)

end SubspaceOrbits

/-! ### 3. The Kramer–Mesner orbit incidence matrix and $0/1$ Diophantine systems -/

section OrbitRepresentativeIndependence

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- Orbit-representative independence: if $W_1, W_2 \in \mathrm{Gr}_F(s, V)$
lie in the same $G$-orbit, then for any $k$-subspace orbit $\omega$, the number of $U \in \omega$
containing $W_1$ equals the number of $U \in \omega$ containing $W_2$. -/
theorem card_orbit_le_eq_of_orbitRel {G : Type*} [Group G] [DistribMulAction G V]
    [SMulCommClass G F V] {s k : ℕ} (ω : SubspaceOrbit G F k V)
    {W₁ W₂ : Grassmannian F s V} (h : MulAction.orbitRel G (Grassmannian F s V) W₁ W₂) :
    Nat.card {U : Grassmannian F k V // U ∈ ω.orbit ∧ W₁.submodule ≤ U.submodule} =
      Nat.card {U : Grassmannian F k V // U ∈ ω.orbit ∧ W₂.submodule ≤ U.submodule} := by
  obtain ⟨g, rfl⟩ := h
  refine Nat.card_congr
    { toFun := fun ⟨U, hU, hle⟩ ↦
        ⟨g⁻¹ • U, ω.mapsTo_smul_orbit g⁻¹ hU, ?_⟩
      invFun := fun ⟨U, hU, hle⟩ ↦
        ⟨g • U, ω.mapsTo_smul_orbit g hU,
          (PaperLib.Grassmannian.smul_submodule_le_smul_submodule_iff g W₂ U).mpr hle⟩
      left_inv := fun ⟨U, _, _⟩ ↦ Subtype.ext (smul_inv_smul g U)
      right_inv := fun ⟨U, _, _⟩ ↦ Subtype.ext (inv_smul_smul g U) }
  have h1 : (g⁻¹ • (g • W₂)).submodule ≤ (g⁻¹ • U).submodule :=
    (PaperLib.Grassmannian.smul_submodule_le_smul_submodule_iff g⁻¹ (g • W₂) U).mpr hle
  simpa [inv_smul_smul] using h1

end OrbitRepresentativeIndependence

/-- The Kramer–Mesner orbit incidence matrix
$M^G : (\mathrm{Gr}_F(s, V) / G) \times (\mathrm{Gr}_F(k, V) / G) \to \mathbb{N}$ with entry
$M^G_{\Omega, \omega} = \#\{U \in \omega \mid W \le U\}$ for any representative $W \in \Omega$. -/
noncomputable def kramerMesnerMatrix (G : Type*) (F : Type*) [DivisionRing F] (V : Type*)
    [AddCommGroup V] [Module F V] [Group G] [DistribMulAction G V] [SMulCommClass G F V]
    (s k : ℕ) :
    Matrix (SubspaceOrbit G F s V) (SubspaceOrbit G F k V) ℕ :=
  Matrix.of fun Ω ω ↦
    Quotient.liftOn' Ω
      (fun W ↦ Nat.card {U : Grassmannian F k V // U ∈ ω.orbit ∧ W.submodule ≤ U.submodule})
      (fun _ _ h ↦ card_orbit_le_eq_of_orbitRel ω h)

section KramerMesnerMatrix

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- Definitional evaluation of `PaperLib.SubspaceDesign.kramerMesnerMatrix` on a row representative
`orbitMk G W`. -/
@[simp, grind =]
theorem kramerMesnerMatrix_orbitMk_apply {G : Type*} [Group G] [DistribMulAction G V]
    [SMulCommClass G F V] {s k : ℕ} (W : Grassmannian F s V) (ω : SubspaceOrbit G F k V) :
    kramerMesnerMatrix G F V s k (orbitMk G W) ω =
      Nat.card {U : Grassmannian F k V // U ∈ ω.orbit ∧ W.submodule ≤ U.submodule} := by rfl

/-- Column-addition identity: each entry $M^G_{[W], \omega}$ equals the sum of the columns of
`subspaceIncidenceMatrix` belonging to the $G$-orbit $\omega$. -/
theorem kramerMesnerMatrix_mk_eq_sum_subspaceIncidenceMatrix {G : Type*} [Group G]
    [DistribMulAction G V] [SMulCommClass G F V]
    {s k : ℕ} [Fintype (Grassmannian F k V)] [DecidableEq (SubspaceOrbit G F k V)]
    (W : Grassmannian F s V) (ω : SubspaceOrbit G F k V) :
    kramerMesnerMatrix G F V s k (orbitMk G W) ω =
      ∑ U ∈ Finset.univ.filter (fun U : Grassmannian F k V ↦ orbitMk G U = ω),
        subspaceIncidenceMatrix F V s k W U := by
  classical
  have heq : {U : Grassmannian F k V // U ∈ ω.orbit ∧ W.submodule ≤ U.submodule} ≃
      {U : Grassmannian F k V // orbitMk G U = ω ∧ W.submodule ≤ U.submodule} :=
    Equiv.subtypeEquivRight fun _ ↦ and_congr_left' mem_orbit_iff_orbitMk_eq
  rw [kramerMesnerMatrix_orbitMk_apply, Nat.card_congr heq, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  have hterm : ∀ U ∈ Finset.univ.filter (fun U : Grassmannian F k V ↦ orbitMk G U = ω),
      subspaceIncidenceMatrix F V s k W U =
        if W.submodule ≤ U.submodule then 1 else 0 := by
    intro U _
    by_cases hWU : W.submodule ≤ U.submodule <;> simp [hWU]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id, Finset.filter_filter]

/-- Lifting identity between an orbit indicator $x : \mathrm{SubspaceOrbit} \to \mathbb{N}$
and its lifted subspace indicator $\tilde{x}(U) = x(\mathrm{orbitMk}\;G\;U)$:
$(M \tilde{x})_W = (M^G x)_{[W]}$ and $\sum_U \tilde{x}(U) = \sum_\omega |\omega| x_\omega$. -/
theorem mulVec_subspaceIncidenceMatrix_comp_orbitMk {G : Type*} [Group G]
    [DistribMulAction G V] [SMulCommClass G F V]
    {s k : ℕ} [Fintype (Grassmannian F k V)] [Fintype (SubspaceOrbit G F k V)]
    (x : SubspaceOrbit G F k V → ℕ) :
    (∑ U : Grassmannian F k V, x (orbitMk G U) =
      ∑ ω : SubspaceOrbit G F k V, orbitSize ω * x ω) ∧
    ∀ W : Grassmannian F s V,
      (subspaceIncidenceMatrix F V s k *ᵥ (x ∘ orbitMk G)) W =
        (kramerMesnerMatrix G F V s k *ᵥ x) (orbitMk G W) := by
  classical
  have hpart : ∀ ω : SubspaceOrbit G F k V,
      orbitSize ω = (Finset.univ.filter fun U : Grassmannian F k V ↦ orbitMk G U = ω).card := by
    intro ω
    have heq : ω.orbit ≃ {U : Grassmannian F k V // orbitMk G U = ω} :=
      Equiv.subtypeEquivRight fun _ ↦ mem_orbit_iff_orbitMk_eq
    rw [orbitSize_def, Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨?_, fun W ↦ ?_⟩
  · rw [← Finset.sum_fiberwise_of_maps_to (g := orbitMk G) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hconst : ∀ U ∈ Finset.univ.filter (fun U : Grassmannian F k V ↦ orbitMk G U = ω),
        x (orbitMk G U) = x ω := fun U hU ↦ congrArg x (Finset.mem_filter.mp hU).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hpart ω, smul_eq_mul]
  · simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
    rw [← Finset.sum_fiberwise_of_maps_to (g := orbitMk G) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [kramerMesnerMatrix_mk_eq_sum_subspaceIncidenceMatrix, Finset.sum_mul]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    rw [(Finset.mem_filter.mp hU).2]

/-- **Kramer–Mesner Orbit Reduction for Constant-Dimension Codes (`= m` form)**:
for $1 \le d \le k$, there exists
a $G$-invariant constant-dimension-$k$ code $C \subseteq \mathcal{L}(V)$ of cardinality $m$ and
minimum subspace distance at least $2d$ if and only if there exists a $(0/1)$-vector $x$ on
$k$-subspace $G$-orbits satisfying $\sum_\omega |\omega| x_\omega = m$ and
$M^G x \le \mathbf{1}$. -/
theorem exists_groupInvariant_constantDimCode_iff_mulVec_kramerMesnerMatrix
    {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G F V]
    [Finite F] [FiniteDimensional F V] {k d m : ℕ}
    [Fintype (SubspaceOrbit G F k V)] (hd1 : 1 ≤ d) (hdk : d ≤ k) :
    (∃ C : Set (Submodule F V),
      SubspaceCode.IsConstantDimCode k C ∧ IsGroupInvariant G C ∧
        C.ncard = m ∧ HasMinSubspaceDist (2 * d) C) ↔
    (∃ x : SubspaceOrbit G F k V → ℕ,
      IsZeroOneVec x ∧ ∑ ω, orbitSize ω * x ω = m ∧
        kramerMesnerMatrix G F V (k - d + 1) k *ᵥ x ≤ 1) := by
  classical
  have : Fintype (Grassmannian F k V) := Fintype.ofFinite _
  constructor
  · rintro ⟨C, hdim, hinv, hcard, hmin⟩
    let x : SubspaceOrbit G F k V → ℕ :=
      fun ω ↦ if ∀ U ∈ ω.orbit, U.submodule ∈ C then 1 else 0
    have hx01 : IsZeroOneVec x := fun ω ↦ by dsimp [x]; split_ifs <;> simp
    have hx_comp : ∀ U : Grassmannian F k V,
        x (orbitMk G U) = if U.submodule ∈ C then 1 else 0 := by
      intro U
      dsimp [x]
      have heqv : (∀ W ∈ (orbitMk G U).orbit, W.submodule ∈ C) ↔ U.submodule ∈ C := by
        constructor
        · intro hall
          exact hall U (mem_orbit_iff_orbitMk_eq.mpr rfl)
        · intro hUC W hW
          rw [mem_orbit_iff_orbitMk_eq] at hW
          obtain ⟨g, rfl⟩ := Quotient.exact' hW
          exact (hinv.mem_smul_iff g U).mpr hUC
      by_cases hUC : U.submodule ∈ C <;> simp [heqv, hUC]
    obtain ⟨hsum_lift, hrow_lift⟩ :=
      mulVec_subspaceIncidenceMatrix_comp_orbitMk (s := k - d + 1) x
    have hC_eq : C = Grassmannian.submodule ''
        ((Finset.univ.filter fun U : Grassmannian F k V ↦ U.submodule ∈ C) :
          Set (Grassmannian F k V)) := by
      ext U
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hU ↦ ⟨⟨U, inferInstance, hdim U hU⟩, hU, rfl⟩,
        fun ⟨_, hUg, hEq⟩ ↦ hEq ▸ hUg⟩
    have hsum_m : ∑ ω, orbitSize ω * x ω = m := by
      rw [← hsum_lift, ← hcard, hC_eq,
        Set.ncard_image_of_injective _ Grassmannian.submodule_injective, Set.ncard_coe_finset]
      simp [hx_comp]
    refine ⟨x, hx01, hsum_m, fun Ω ↦ ?_⟩
    obtain ⟨W, rfl⟩ := orbitMk_surjective G Ω
    rw [← hrow_lift W]
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Pi.one_apply]
    have hno := (hasMinSubspaceDist_two_mul_iff_no_common_subspace hd1 hdk hdim).mp hmin W
    have hle1 : (Finset.univ.filter fun U : Grassmannian F k V ↦
        W.submodule ≤ U.submodule ∧ U.submodule ∈ C).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro U₁ h₁ U₂ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      by_contra hne
      exact hno U₁.submodule h₁.2 U₂.submodule h₂.2
        (Grassmannian.submodule_injective.ne hne) ⟨h₁.1, h₂.1⟩
    have hterm : ∀ U : Grassmannian F k V,
        subspaceIncidenceMatrix F V (k - d + 1) k W U * x (orbitMk G U) =
          if W.submodule ≤ U.submodule ∧ U.submodule ∈ C then 1 else 0 := by
      intro U
      rw [hx_comp U]
      by_cases hWU : W.submodule ≤ U.submodule <;> by_cases hUC : U.submodule ∈ C <;>
        simp [hWU, hUC]
    simpa [hterm] using hle1
  · rintro ⟨x, hx01, hsum_m, hMx⟩
    obtain ⟨hsum_lift, hrow_lift⟩ :=
      mulVec_subspaceIncidenceMatrix_comp_orbitMk (s := k - d + 1) x
    let S : Set (SubspaceOrbit G F k V) := {ω | x ω = 1}
    let C : Set (Submodule F V) := orbitUnion S
    have hdim : SubspaceCode.IsConstantDimCode k C := isConstantDimCode_orbitUnion S
    have hinv : IsGroupInvariant G C := isGroupInvariant_orbitUnion S
    have hx_ite : ∀ U : Grassmannian F k V,
        x (orbitMk G U) = if U.submodule ∈ C then 1 else 0 := by
      intro U
      dsimp [C, S]
      rw [submodule_mem_orbitUnion_iff]
      rcases hx01 (orbitMk G U) with h | h <;> simp [h]
    have hC_eq : C = Grassmannian.submodule ''
        ((Finset.univ.filter fun U : Grassmannian F k V ↦ U.submodule ∈ C) :
          Set (Grassmannian F k V)) := by
      ext U
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hU ↦ ⟨⟨U, inferInstance, hdim U hU⟩, hU, rfl⟩,
        fun ⟨_, hUg, hEq⟩ ↦ hEq ▸ hUg⟩
    have hcard : C.ncard = m := by
      rw [hC_eq, Set.ncard_image_of_injective _ Grassmannian.submodule_injective,
        Set.ncard_coe_finset, ← hsum_m, ← hsum_lift]
      conv_rhs => arg 2; ext U; rw [hx_ite U]
      simp
    refine ⟨C, hdim, hinv, hcard,
      (hasMinSubspaceDist_two_mul_iff_no_common_subspace hd1 hdk hdim).mpr ?_⟩
    rintro W _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩ hne ⟨hW1, hW2⟩
    have hU₁_ne_U₂ : U₁ ≠ U₂ := fun h ↦ hne (congrArg _ h)
    have hrow : (subspaceIncidenceMatrix F V (k - d + 1) k *ᵥ (x ∘ orbitMk G)) W ≤ 1 := by
      rw [hrow_lift W]; exact hMx (orbitMk G W)
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply] at hrow
    have h2 : 2 ≤ ∑ U : Grassmannian F k V,
        subspaceIncidenceMatrix F V (k - d + 1) k W U * x (orbitMk G U) := by
      calc 2 = ({U₁, U₂} : Finset (Grassmannian F k V)).sum
            (fun U ↦ subspaceIncidenceMatrix F V (k - d + 1) k W U * x (orbitMk G U)) := by
            rw [Finset.sum_pair hU₁_ne_U₂, subspaceIncidenceMatrix_apply_of_le hW1,
              subspaceIncidenceMatrix_apply_of_le hW2, hU₁, hU₂]
        _ ≤ ∑ U : Grassmannian F k V,
            subspaceIncidenceMatrix F V (k - d + 1) k W U * x (orbitMk G U) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega

/-- **Inequality relaxation (`≥ m` formulation)**: for $1 \le d \le k$, a $G$-invariant
constant-dimension-$k$ code of size at least $m$ and minimum subspace distance at least $2d$ exists
iff `∃ x, IsZeroOneVec x ∧ m ≤ ∑ ω, orbitSize ω * x ω ∧ M^G *ᵥ x ≤ 1`. -/
theorem exists_groupInvariant_constantDimCode_ge_iff_mulVec_kramerMesnerMatrix
    {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G F V]
    [Finite F] [FiniteDimensional F V] {k d m : ℕ}
    [Fintype (SubspaceOrbit G F k V)] (hd1 : 1 ≤ d) (hdk : d ≤ k) :
    (∃ C : Set (Submodule F V),
      SubspaceCode.IsConstantDimCode k C ∧ IsGroupInvariant G C ∧
        m ≤ C.ncard ∧ HasMinSubspaceDist (2 * d) C) ↔
    (∃ x : SubspaceOrbit G F k V → ℕ,
      IsZeroOneVec x ∧ m ≤ ∑ ω, orbitSize ω * x ω ∧
        kramerMesnerMatrix G F V (k - d + 1) k *ᵥ x ≤ 1) := by
  constructor
  · rintro ⟨C, hdim, hinv, hm, hmin⟩
    obtain ⟨x, hx01, hsum, hMx⟩ :=
      (exists_groupInvariant_constantDimCode_iff_mulVec_kramerMesnerMatrix hd1 hdk).mp
        ⟨C, hdim, hinv, rfl, hmin⟩
    exact ⟨x, hx01, hsum.symm ▸ hm, hMx⟩
  · rintro ⟨x, hx01, hm, hMx⟩
    obtain ⟨C, hdim, hinv, hcard, hmin⟩ :=
      (exists_groupInvariant_constantDimCode_iff_mulVec_kramerMesnerMatrix hd1 hdk).mpr
        ⟨x, hx01, rfl, hMx⟩
    exact ⟨C, hdim, hinv, hcard.symm ▸ hm, hmin⟩

/-- **Kramer–Mesner Orbit Characterization of $q$-Steiner Systems**: for
$1 \le d \le k \le \dim_F V$,
there exists a $G$-invariant subspace $(k - d + 1)$-$(v, k, 1)$ Steiner system with $b$ blocks if
and only if there exists a $(0/1)$-vector $x$ on $k$-subspace $G$-orbits satisfying
$\sum_\omega |\omega| x_\omega = b$ and $M^G x = \mathbf{1}$. -/
theorem exists_groupInvariant_steinerSystem_iff_mulVec_kramerMesnerMatrix
    {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G F V]
    [Finite F] [FiniteDimensional F V] {k d b : ℕ}
    [Fintype (SubspaceOrbit G F k V)] (hd1 : 1 ≤ d) (hdk : d ≤ k)
    (hkv : k ≤ Module.finrank F V) :
    (∃ B : Multiset (Submodule F V),
      IsSubspaceSteinerSystem (k - d + 1) (Module.finrank F V) k B ∧
        IsGroupInvariant G {U | U ∈ B} ∧ B.card = b) ↔
    (∃ x : SubspaceOrbit G F k V → ℕ,
      IsZeroOneVec x ∧ ∑ ω, orbitSize ω * x ω = b ∧
        kramerMesnerMatrix G F V (k - d + 1) k *ᵥ x = 1) := by
  classical
  have : Fintype (Grassmannian F k V) := Fintype.ofFinite _
  constructor
  · rintro ⟨B, hSt, hinv, hcard⟩
    have hnodup := hSt.nodup
    have ⟨_, _, _, hdim, _⟩ := hSt
    let x : SubspaceOrbit G F k V → ℕ :=
      fun ω ↦ if ∀ U ∈ ω.orbit, U.submodule ∈ B then 1 else 0
    have hx01 : IsZeroOneVec x := fun ω ↦ by dsimp [x]; split_ifs <;> simp
    have hx_comp : ∀ U : Grassmannian F k V,
        x (orbitMk G U) = if U.submodule ∈ B then 1 else 0 := by
      intro U
      dsimp [x]
      have heqv : (∀ W ∈ (orbitMk G U).orbit, W.submodule ∈ B) ↔ U.submodule ∈ B := by
        refine ⟨fun hall ↦ hall U (mem_orbit_iff_orbitMk_eq.mpr rfl), fun hUB W hW ↦ ?_⟩
        rw [mem_orbit_iff_orbitMk_eq] at hW
        obtain ⟨g, rfl⟩ := Quotient.exact' hW
        exact (hinv.mem_smul_iff g U).mpr hUB
      by_cases hUB : U.submodule ∈ B <;> simp [heqv, hUB]
    obtain ⟨hsum_lift, hrow_lift⟩ :=
      mulVec_subspaceIncidenceMatrix_comp_orbitMk (s := k - d + 1) x
    have hbij : B.toFinset = Finset.image Grassmannian.submodule
        (Finset.univ.filter fun U : Grassmannian F k V ↦ U.submodule ∈ B) := by
      ext U
      simp only [Multiset.mem_toFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨fun hU ↦ ⟨⟨U, inferInstance, hdim U hU⟩, hU, rfl⟩,
        fun ⟨_, hUg, hEq⟩ ↦ hEq ▸ hUg⟩
    have hsum_b : ∑ ω, orbitSize ω * x ω = b := by
      rw [← hsum_lift, ← hcard, ← Multiset.toFinset_card_of_nodup hnodup, hbij,
        Finset.card_image_of_injective _ Grassmannian.submodule_injective]
      simp [hx_comp]
    refine ⟨x, hx01, hsum_b, funext fun Ω ↦ ?_⟩
    obtain ⟨W, rfl⟩ := orbitMk_surjective G Ω
    rw [← hrow_lift W]
    have hcov := hSt.2.2.2.2 W
    have hfilt_eq : (B.filter fun U ↦ W.submodule ≤ U).toFinset =
        Finset.image Grassmannian.submodule
          (Finset.univ.filter fun U : Grassmannian F k V ↦
            W.submodule ≤ U.submodule ∧ U.submodule ∈ B) := by
      ext U
      simp only [Multiset.mem_toFinset, Multiset.mem_filter, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨hUB, hWU⟩ ↦ ⟨⟨U, inferInstance, hdim U hUB⟩, ⟨hWU, hUB⟩, rfl⟩,
        fun ⟨Ug, ⟨hWUg, hUgB⟩, hEq⟩ ↦ hEq ▸ ⟨hUgB, hWUg⟩⟩
    have hcard_f : (Finset.univ.filter fun U : Grassmannian F k V ↦
        W.submodule ≤ U.submodule ∧ U.submodule ∈ B).card = 1 := by
      rw [← Finset.card_image_of_injective _ Grassmannian.submodule_injective, ← hfilt_eq,
        Multiset.toFinset_card_of_nodup (hnodup.filter _), hcov]
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Pi.one_apply]
    have hterm : ∀ U : Grassmannian F k V,
        subspaceIncidenceMatrix F V (k - d + 1) k W U * x (orbitMk G U) =
          if W.submodule ≤ U.submodule ∧ U.submodule ∈ B then 1 else 0 := by
      intro U; rw [hx_comp U]
      by_cases hWU : W.submodule ≤ U.submodule <;> by_cases hUB : U.submodule ∈ B <;>
        simp [hWU, hUB]
    simp [hterm, hcard_f]
  · rintro ⟨x, hx01, hsum_b, hMx⟩
    obtain ⟨hsum_lift, hrow_lift⟩ :=
      mulVec_subspaceIncidenceMatrix_comp_orbitMk (s := k - d + 1) x
    have hMx_lift : subspaceIncidenceMatrix F V (k - d + 1) k *ᵥ (x ∘ orbitMk G) = 1 := by
      ext W; rw [hrow_lift W, hMx]; rfl
    let S : Finset (Grassmannian F k V) := Finset.univ.filter fun U ↦ x (orbitMk G U) = 1
    let B : Multiset (Submodule F V) := S.val.map Grassmannian.submodule
    have hmem_B : ∀ U : Grassmannian F k V, U.submodule ∈ B ↔ x (orbitMk G U) = 1 := by
      intro U
      simp only [B, S, Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨fun ⟨Ug, hUg, hEq⟩ ↦ Grassmannian.ext hEq ▸ hUg, fun h ↦ ⟨U, h, rfl⟩⟩
    have hinv : IsGroupInvariant G {U | U ∈ B} := by
      intro g U hU
      obtain ⟨Ug, hUg, rfl⟩ := Multiset.mem_map.mp hU
      have hUg1 : x (orbitMk G Ug) = 1 := (Finset.mem_filter.mp hUg).2
      exact (hmem_B (g • Ug)).mpr (by simpa using hUg1)
    have hx_ite : ∀ U : Grassmannian F k V, x (orbitMk G U) = if U ∈ S then 1 else 0 := by
      intro U
      rcases hx01 (orbitMk G U) with h | h <;> simp [S, h]
    have hcard : B.card = b := by
      dsimp [B]
      rw [Multiset.card_map, ← Finset.card_def, ← hsum_b, ← hsum_lift]
      conv_rhs => arg 2; ext U; rw [hx_ite U]
      simp
    refine ⟨B, ⟨rfl, by omega, hkv, ?_, fun W ↦ ?_⟩, hinv, hcard⟩
    · intro U hU
      obtain ⟨Ug, _, rfl⟩ := Multiset.mem_map.mp hU
      exact Ug.finrank_submodule
    · have hrow := congrFun hMx_lift W
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Pi.one_apply] at hrow
      have hterm : ∀ U : Grassmannian F k V,
          subspaceIncidenceMatrix F V (k - d + 1) k W U * x (orbitMk G U) =
            if U ∈ S ∧ W.submodule ≤ U.submodule then 1 else 0 := by
        intro U; rw [hx_ite U]
        by_cases hUS : U ∈ S <;> by_cases hWU : W.submodule ≤ U.submodule <;> simp [hUS, hWU]
      simp only [hterm, Finset.sum_boole, Nat.cast_id] at hrow
      have hfilt_map : B.filter (fun U ↦ W.submodule ≤ U) =
          (S.val.filter fun U ↦ W.submodule ≤ U.submodule).map Grassmannian.submodule := by
        dsimp [B]; rw [Multiset.filter_map]; rfl
      rw [hfilt_map, Multiset.card_map, ← Finset.filter_val, ← Finset.card_def]
      have hfeq : (S.filter fun U ↦ W.submodule ≤ U.submodule) =
          (Finset.univ.filter fun U : Grassmannian F k V ↦
            U ∈ S ∧ W.submodule ≤ U.submodule) := by
        ext U; simp [Finset.mem_filter]
      exact (congrArg Finset.card hfeq).trans hrow

end KramerMesnerMatrix

/-! ### 4. Column pruning, compatibility graphs, weighted cliques, and independent-set cuts -/

section CompatibilityGraphDefs

variable (G F : Type*) [DivisionRing F] (V : Type*) [AddCommGroup V] [Module F V]
  [Group G] [DistribMulAction G V] [SMulCommClass G F V]

/-- A $k$-subspace orbit $\omega$ is *admissible* for $(s, k)$ if every entry in its column of
`kramerMesnerMatrix G F V s k` is at most $1$ ($M^G_{\Omega, \omega} \le 1$ for all $\Omega$). -/
@[expose]
def IsAdmissibleOrbit (s k : ℕ) (ω : SubspaceOrbit G F k V) : Prop :=
  ∀ Ω : SubspaceOrbit G F s V, kramerMesnerMatrix G F V s k Ω ω ≤ 1

theorem isAdmissibleOrbit_def (s k : ℕ) (ω : SubspaceOrbit G F k V) :
    IsAdmissibleOrbit G F V s k ω =
      ∀ Ω : SubspaceOrbit G F s V, kramerMesnerMatrix G F V s k Ω ω ≤ 1 := rfl

/-- The subtype of admissible $k$-subspace orbits (`∀ Ω, M^G Ω ω ≤ 1`). -/
abbrev AdmissibleOrbit (s k : ℕ) : Type _ :=
  {ω : SubspaceOrbit G F k V // IsAdmissibleOrbit G F V s k ω}

/-- The compatibility graph $\mathcal{G}$ on admissible $k$-subspace orbits: two distinct admissible
orbits $\omega_1 \ne \omega_2$ are adjacent if and only if no
row $\Omega$ has $M^G_{\Omega, \omega_1} = 1$ and $M^G_{\Omega, \omega_2} = 1$. -/
@[expose]
def orbitCompatibilityGraph (s k : ℕ) : SimpleGraph (AdmissibleOrbit G F V s k) where
  Adj ω₁ ω₂ := ω₁ ≠ ω₂ ∧
    ∀ Ω : SubspaceOrbit G F s V,
      ¬ (kramerMesnerMatrix G F V s k Ω ω₁.1 = 1 ∧ kramerMesnerMatrix G F V s k Ω ω₂.1 = 1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun Ω ⟨h1, h2⟩ ↦ h.2 Ω ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

end CompatibilityGraphDefs

section CompatibilityGraph

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- Column-pruning theorem: in any $(0/1)$-solution $x$ of $M^G x \le \mathbf{1}$, every
non-admissible column $\omega$ necessarily has $x_\omega = 0$. -/
theorem eq_zero_of_not_isAdmissibleOrbit {G : Type*} [Group G] [DistribMulAction G V]
    [SMulCommClass G F V] {s k : ℕ}
    [Fintype (SubspaceOrbit G F k V)] {x : SubspaceOrbit G F k V → ℕ}
    (hx01 : IsZeroOneVec x) (hMx : kramerMesnerMatrix G F V s k *ᵥ x ≤ 1)
    {ω : SubspaceOrbit G F k V} (hnot : ¬ IsAdmissibleOrbit G F V s k ω) :
    x ω = 0 := by
  classical
  rcases hx01 ω with h0 | h1
  · exact h0
  · exfalso
    apply hnot
    intro Ω
    have hrow := hMx Ω
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply] at hrow
    have hle : kramerMesnerMatrix G F V s k Ω ω * x ω ≤
        ∑ ω', kramerMesnerMatrix G F V s k Ω ω' * x ω' :=
      Finset.single_le_sum (f := fun ω' ↦ kramerMesnerMatrix G F V s k Ω ω' * x ω')
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ω)
    rw [h1, mul_one] at hle
    exact hle.trans hrow

/-- Geometric characterization of column admissibility: for $1 \le d \le k$, a $k$-subspace orbit
$\omega$ satisfies `IsAdmissibleOrbit G F V (k - d + 1) k ω` iff the single-orbit code
`orbitUnion {ω}` has internal minimum subspace distance at least $2d$. -/
theorem isAdmissibleOrbit_iff_hasMinSubspaceDist {G : Type*} [Group G] [DistribMulAction G V]
    [SMulCommClass G F V] [Finite F] [FiniteDimensional F V] {k d : ℕ}
    (hd1 : 1 ≤ d) (hdk : d ≤ k) (ω : SubspaceOrbit G F k V) :
    IsAdmissibleOrbit G F V (k - d + 1) k ω ↔
      HasMinSubspaceDist (2 * d) (orbitUnion ({ω} : Set (SubspaceOrbit G F k V))) := by
  classical
  have : Fintype (SubspaceOrbit G F k V) := Fintype.ofFinite _
  rw [hasMinSubspaceDist_two_mul_iff_no_common_subspace hd1 hdk
    (isConstantDimCode_orbitUnion ({ω} : Set _))]
  constructor
  · rintro hadm W _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩ hne ⟨hW1, hW2⟩
    have hle1 := hadm (orbitMk G W)
    rw [kramerMesnerMatrix_orbitMk_apply] at hle1
    have hsub : Subsingleton
        {U : Grassmannian F k V // U ∈ ω.orbit ∧ W.submodule ≤ U.submodule} :=
      Finite.card_le_one_iff_subsingleton.mp hle1
    have hm1 : U₁ ∈ ω.orbit := mem_orbit_iff_orbitMk_eq.mpr hU₁
    have hm2 : U₂ ∈ ω.orbit := mem_orbit_iff_orbitMk_eq.mpr hU₂
    have heq := congrArg Subtype.val (hsub.elim ⟨U₁, hm1, hW1⟩ ⟨U₂, hm2, hW2⟩)
    exact hne (congrArg Grassmannian.submodule heq)
  · intro hno Ω
    obtain ⟨W, rfl⟩ := orbitMk_surjective G Ω
    rw [kramerMesnerMatrix_orbitMk_apply]
    refine Finite.card_le_one_iff_subsingleton.mpr ⟨fun ⟨U₁, hU₁, hW1⟩ ⟨U₂, hU₂, hW2⟩ ↦ ?_⟩
    apply Subtype.ext
    by_contra hne
    exact hno W U₁.submodule ⟨U₁, Set.mem_singleton_iff.mpr (mem_orbit_iff_orbitMk_eq.mp hU₁), rfl⟩
      U₂.submodule ⟨U₂, Set.mem_singleton_iff.mpr (mem_orbit_iff_orbitMk_eq.mp hU₂), rfl⟩
      (Grassmannian.submodule_injective.ne hne) ⟨hW1, hW2⟩

/-- For every row $\Omega$, the row-support set
$\mathcal{C}_\Omega = \{\omega \mid M^G_{\Omega, \omega} = 1\}$ is an independent set in
`orbitCompatibilityGraph`. -/
theorem isIndepSet_rowSupport {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G F V]
    {s k : ℕ} (Ω : SubspaceOrbit G F s V) :
    (orbitCompatibilityGraph G F V s k).IsIndepSet
      {ω : AdmissibleOrbit G F V s k | kramerMesnerMatrix G F V s k Ω ω.1 = 1} := by
  intro ω₁ h₁ ω₂ h₂ _ hadj
  exact hadj.2 Ω ⟨h₁, h₂⟩

/-- **Weighted-Clique Equivalence**: for $1 \le d \le k$, a $G$-invariant constant-dimension-$k$
code of cardinality $m$ and minimum subspace distance at least $2d$ exists if and only if
`orbitCompatibilityGraph G F V (k - d + 1) k` contains a clique $K$ of total orbit weight
$\sum_{\omega \in K} |\omega| = m$. -/
theorem exists_groupInvariant_constantDimCode_iff_isClique
    {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G F V]
    [Finite F] [FiniteDimensional F V] {k d m : ℕ} (hd1 : 1 ≤ d) (hdk : d ≤ k) :
    (∃ C : Set (Submodule F V),
      SubspaceCode.IsConstantDimCode k C ∧ IsGroupInvariant G C ∧
        C.ncard = m ∧ HasMinSubspaceDist (2 * d) C) ↔
    (∃ K : Finset (AdmissibleOrbit G F V (k - d + 1) k),
      (orbitCompatibilityGraph G F V (k - d + 1) k).IsClique (K : Set _) ∧
        ∑ ω ∈ K, orbitSize ω.1 = m) := by
  classical
  have : Fintype (SubspaceOrbit G F k V) := Fintype.ofFinite _
  have : Fintype (AdmissibleOrbit G F V (k - d + 1) k) := Fintype.ofFinite _
  rw [exists_groupInvariant_constantDimCode_iff_mulVec_kramerMesnerMatrix hd1 hdk]
  constructor
  · rintro ⟨x, hx01, hsum_m, hMx⟩
    let K : Finset (AdmissibleOrbit G F V (k - d + 1) k) :=
      Finset.univ.filter fun ω ↦ x ω.1 = 1
    have hclq : (orbitCompatibilityGraph G F V (k - d + 1) k).IsClique (K : Set _) := by
      intro ω₁ h₁ ω₂ h₂ hne
      refine ⟨hne, fun Ω ⟨he1, he2⟩ ↦ ?_⟩
      have hx1 : x ω₁.1 = 1 := (Finset.mem_filter.mp h₁).2
      have hx2 : x ω₂.1 = 1 := (Finset.mem_filter.mp h₂).2
      have hne_val : ω₁.1 ≠ ω₂.1 := Subtype.coe_injective.ne hne
      have hrow := hMx Ω
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply] at hrow
      have h2 : 2 ≤ ∑ ω, kramerMesnerMatrix G F V (k - d + 1) k Ω ω * x ω := by
        calc 2 = ({ω₁.1, ω₂.1} : Finset (SubspaceOrbit G F k V)).sum
              (fun ω ↦ kramerMesnerMatrix G F V (k - d + 1) k Ω ω * x ω) := by
              rw [Finset.sum_pair hne_val, he1, he2, hx1, hx2]
          _ ≤ ∑ ω, kramerMesnerMatrix G F V (k - d + 1) k Ω ω * x ω :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
    have hwt : ∑ ω ∈ K, orbitSize ω.1 = m := by
      rw [← hsum_m]
      have hsub_zero : ∀ ω : SubspaceOrbit G F k V,
          ¬ IsAdmissibleOrbit G F V (k - d + 1) k ω → orbitSize ω * x ω = 0 := by
        intro ω hna
        rw [eq_zero_of_not_isAdmissibleOrbit hx01 hMx hna, mul_zero]
      let emb : AdmissibleOrbit G F V (k - d + 1) k ↪ SubspaceOrbit G F k V :=
        ⟨Subtype.val, Subtype.coe_injective⟩
      have hsum_adm : ∑ ω : SubspaceOrbit G F k V, orbitSize ω * x ω =
          ∑ ω : AdmissibleOrbit G F V (k - d + 1) k, orbitSize ω.1 * x ω.1 := by
        have hmap : ∑ ω ∈ Finset.univ.map emb, orbitSize ω * x ω =
            ∑ ω : AdmissibleOrbit G F V (k - d + 1) k, orbitSize ω.1 * x ω.1 :=
          Finset.sum_map Finset.univ emb (fun ω ↦ orbitSize ω * x ω)
        rw [← hmap]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun ω _ hnot ↦ hsub_zero ω fun ha ↦ ?_
        exact hnot (Finset.mem_map.mpr ⟨⟨ω, ha⟩, Finset.mem_univ _, rfl⟩)
      rw [hsum_adm]
      have hterm : ∀ ω : AdmissibleOrbit G F V (k - d + 1) k,
          orbitSize ω.1 * x ω.1 = if ω ∈ K then orbitSize ω.1 else 0 := by
        intro ω
        rcases hx01 ω.1 with h | h <;> simp [K, h]
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact ⟨K, hclq, hwt⟩
  · rintro ⟨K, hclq, hwt⟩
    let S_val : Finset (SubspaceOrbit G F k V) := K.map ⟨Subtype.val, Subtype.coe_injective⟩
    let x : SubspaceOrbit G F k V → ℕ := fun ω ↦ if ω ∈ S_val then 1 else 0
    have hx01 : IsZeroOneVec x := fun ω ↦ by dsimp [x]; split_ifs <;> simp
    have hsum_m : ∑ ω, orbitSize ω * x ω = m := by
      have hterm : ∀ ω : SubspaceOrbit G F k V,
          orbitSize ω * x ω = if ω ∈ S_val then orbitSize ω else 0 := by
        intro ω; dsimp [x]; split_ifs <;> simp
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_map]
      exact hwt
    refine ⟨x, hx01, hsum_m, fun Ω ↦ ?_⟩
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply]
    have hterm : ∀ ω : SubspaceOrbit G F k V,
        kramerMesnerMatrix G F V (k - d + 1) k Ω ω * x ω =
          if ω ∈ S_val ∧ kramerMesnerMatrix G F V (k - d + 1) k Ω ω = 1 then 1 else 0 := by
      intro ω
      by_cases hS : ω ∈ S_val
      · obtain ⟨ωa, _, rfl⟩ := Finset.mem_map.mp hS
        change ωa.1 ∈ S_val at hS
        have hle1 := ωa.2 Ω
        have hx1 : x ωa.1 = 1 := by simp [x, hS]
        interval_cases kramerMesnerMatrix G F V (k - d + 1) k Ω ωa.1 <;> simp [hS, hx1]
      · simp [x, hS]
    simp only [hterm, Finset.sum_boole, Nat.cast_id]
    rw [Finset.card_le_one]
    intro ω₁ h₁ ω₂ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp h₁.1
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_map.mp h₂.1
    by_contra hne
    have hadj := hclq ha₁ ha₂ (fun h ↦ hne (congrArg Subtype.val h))
    exact hadj.2 Ω ⟨h₁.2, h₂.2⟩

/-- **Independent-Set Cutting-Plane Inequality**: for any independent set $I$ in
`orbitCompatibilityGraph G F V s k` and any $(0/1)$-solution $x$ of $M^G x \le \mathbf{1}$,
$\sum_{\omega \in I} x_{\omega} \le 1$. -/
theorem sum_le_one_of_isIndepSet {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G F V]
    {s k : ℕ}
    [Fintype (SubspaceOrbit G F k V)]
    {I : Finset (AdmissibleOrbit G F V s k)}
    (hind : (orbitCompatibilityGraph G F V s k).IsIndepSet (I : Set _))
    {x : SubspaceOrbit G F k V → ℕ} (hx01 : IsZeroOneVec x)
    (hMx : kramerMesnerMatrix G F V s k *ᵥ x ≤ 1) :
    ∑ ω ∈ I, x ω.1 ≤ 1 := by
  classical
  have hterm : ∀ ω ∈ I, x ω.1 = if x ω.1 = 1 then 1 else 0 := by
    intro ω _
    rcases hx01 ω.1 with h | h <;> simp [h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id, Finset.card_le_one]
  intro ω₁ h₁ ω₂ h₂
  simp only [Finset.mem_filter] at h₁ h₂
  by_contra hne
  have hnot_adj := hind h₁.1 h₂.1 hne
  simp only [orbitCompatibilityGraph, ne_eq, hne, not_false_eq_true, true_and, not_forall,
    Classical.not_not] at hnot_adj
  obtain ⟨Ω, he1, he2⟩ := hnot_adj
  have hne_val : ω₁.1 ≠ ω₂.1 := Subtype.coe_injective.ne hne
  have hrow := hMx Ω
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply] at hrow
  have h2 : 2 ≤ ∑ ω, kramerMesnerMatrix G F V s k Ω ω * x ω := by
    calc 2 = ({ω₁.1, ω₂.1} : Finset (SubspaceOrbit G F k V)).sum
          (fun ω ↦ kramerMesnerMatrix G F V s k Ω ω * x ω) := by
          rw [Finset.sum_pair hne_val, he1, he2, h₁.2, h₂.2]
      _ ≤ ∑ ω, kramerMesnerMatrix G F V s k Ω ω * x ω :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

end CompatibilityGraph

/-! ### 5. Concrete carrier nontriviality and non-vacuity witnesses -/

section ConcreteWitnesses

/-- Carrier nontriviality witness: under the trivial subgroup $\bot \le (F^2 \simeq_F F^2)$,
`SubspaceOrbit` on $\mathrm{Gr}_F(1, F^2)$ is nontrivial over any division ring $F$. -/
instance instNontrivialSubspaceOrbitBot (F : Type*) [DivisionRing F] :
    Nontrivial (SubspaceOrbit (⊥ : Subgroup ((Fin 2 → F) ≃ₗ[F] (Fin 2 → F))) F 1 (Fin 2 → F)) := by
  obtain ⟨U₁, U₂, hne⟩ := exists_pair_ne (Grassmannian F 1 (Fin 2 → F))
  refine ⟨orbitMk _ U₁, orbitMk _ U₂, fun heq ↦ hne ?_⟩
  obtain ⟨g, hsmul⟩ := Quotient.exact' heq
  have hg1 : g = 1 := Subtype.ext (Subgroup.mem_bot.mp g.2)
  change g • U₂ = U₁ at hsmul
  rw [hg1, one_smul] at hsmul
  exact hsmul.symm

/-- Concrete positive witness: over $\mathbb{F}_2^2$, the full $\mathrm{GL}_2(\mathbb{F}_2)$-orbit
of $1$-dimensional subspaces yields a $\mathrm{GL}_2(\mathbb{F}_2)$-invariant constant-dimension-$1$
code of size $3$ and minimum subspace distance $2$. -/
theorem exists_groupInvariant_code_gl_fin_two :
    ∃ C : Set (Submodule (ZMod 2) (Fin 2 → ZMod 2)),
      SubspaceCode.IsConstantDimCode 1 C ∧
        IsGroupInvariant (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) C ∧
        C.ncard = 3 ∧ HasMinSubspaceDist 2 C := by
  classical
  let C : Set (Submodule (ZMod 2) (Fin 2 → ZMod 2)) :=
    orbitUnion (Set.univ : Set (SubspaceOrbit
      (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) (ZMod 2) 1 (Fin 2 → ZMod 2)))
  have hdim : SubspaceCode.IsConstantDimCode 1 C := isConstantDimCode_orbitUnion _
  have hinv : IsGroupInvariant (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) C :=
    isGroupInvariant_orbitUnion _
  have hC_eq : C = Set.range
      (Grassmannian.submodule : Grassmannian (ZMod 2) 1 (Fin 2 → ZMod 2) → _) := by
    ext U
    simp [C, orbitUnion]
  have hcard : C.ncard = 3 := by
    rw [hC_eq, Set.ncard_range_of_injective Grassmannian.submodule_injective,
      natCard_grassmannian, Module.finrank_fin_fun, Nat.card_zmod]
    rfl
  have hmin : HasMinSubspaceDist 2 C := by
    change HasMinSubspaceDist (2 * 1) C
    rw [hasMinSubspaceDist_two_mul_iff_no_common_subspace le_rfl le_rfl hdim]
    intro W U₁ hU₁ U₂ hU₂ hne ⟨hW1, hW2⟩
    exact hne ((Submodule.eq_of_le_of_finrank_eq hW1
      (W.finrank_submodule.trans (hdim U₁ hU₁).symm)).symm.trans
      (Submodule.eq_of_le_of_finrank_eq hW2 (W.finrank_submodule.trans (hdim U₂ hU₂).symm)))
  exact ⟨C, hdim, hinv, hcard, hmin⟩

end ConcreteWitnesses

end PaperLib.SubspaceDesign
