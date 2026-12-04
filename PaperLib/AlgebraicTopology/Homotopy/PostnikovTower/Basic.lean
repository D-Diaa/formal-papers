module

public import PaperLib.AlgebraicTopology.Homotopy.PostnikovTower.CondTriv
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map

/-!
# Stagewise Graded Bijectivity, Pointed Homotopy Pushforwards, and Intertwining Morphisms

This module establishes the structural theorems on bounded-degree graded bijectivity, $2$-out-of-$3$
closure of degreewise bijective graded homomorphisms, functorial pushforward of reduced abelianized
homotopy groups of pointed topological spaces, and intertwining morphisms of graded homomorphisms:
1. Stagewise connectivity transfer, threshold nontriviality invariance, the first non-vanishing
   degree criterion (`IsGradedBijectiveUpTo.isGradedConnected_succ_iff`), functoriality of
   `IsGradedBijectiveUpTo.addEquivOfLe`, and $2$-out-of-$3$ cancellation for
   `IsGradedBijectiveUpTo`.
2. Closure of degreewise graded bijectivity (`IsGradedBijective`) under $2$-out-of-$3$
   (`IsGradedBijective.comp`, `IsGradedBijective.of_comp_left`, `IsGradedBijective.of_comp_right`),
   functoriality of `IsGradedBijective.addEquiv`, and degreewise nontriviality invariance.
3. Functorial pushforward on canonical reduced abelianized homotopy groups
   (`ReducedAbelianizedHomotopyGroup.map`) built on `HomotopyGroup.mapHom` along
   basepoint-preserving continuous maps, together with graded bijectivity under pointed
   homeomorphisms (`Homeomorph.isGradedBijective_reducedAbelianizedHomotopyGroup`,
   `Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv`).
4. Intertwining pairs of graded homomorphisms (`IsGradedHurewiczHom`), category closure laws,
   naturality of `IsGradedBijectiveUpTo.addEquivOfLe`, and bounded and global bijectivity transfer
   (`IsGradedHurewiczHom.bijective_iff_of_le`, `IsGradedHurewiczHom.isGradedBijectiveUpTo_iff`,
   `IsGradedHurewiczHom.isGradedBijective_iff`).
5. Sharp degree-$n$ graded-bijectivity threshold models on
   $W_n(\mathbb{Z}) \to P_n(W_n(\mathbb{Z}))$, zero-map necessity counterexamples, and non-identity
   algebraic and topological equivalence and intertwining witnesses on $\mathbb{Z}$ and
   $\mathbb{R}$.

## Main declarations

- `PaperLib.AlgebraicTopology.IsGradedBijectiveUpTo.isGradedConnected_codomain`,
  `PaperLib.AlgebraicTopology.IsGradedBijectiveUpTo.isGradedConnected_domain`,
  `PaperLib.AlgebraicTopology.IsGradedBijectiveUpTo.isGradedConnected_succ_iff`,
  `PaperLib.AlgebraicTopology.IsGradedBijectiveUpTo.of_comp_left`,
  `PaperLib.AlgebraicTopology.IsGradedBijectiveUpTo.of_comp_right`: connectivity transfer,
  threshold vanishing equivalence, and stagewise $2$-out-of-$3$ cancellation for
  `IsGradedBijectiveUpTo`.
- `PaperLib.AlgebraicTopology.IsGradedBijective.comp`,
  `PaperLib.AlgebraicTopology.IsGradedBijective.of_comp_left`,
  `PaperLib.AlgebraicTopology.IsGradedBijective.of_comp_right`: $2$-out-of-$3$ closure of
  degreewise graded bijectivity (`IsGradedBijective`).
- `PaperLib.AlgebraicTopology.ReducedAbelianizedHomotopyGroup.map`,
  `PaperLib.AlgebraicTopology.Homeomorph.isGradedBijective_reducedAbelianizedHomotopyGroup`,
  `PaperLib.AlgebraicTopology.Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv`: functorial
  topological pushforwards on `ReducedAbelianizedHomotopyGroup` via `HomotopyGroup.mapHom`, and
  graded bijectivity induced by pointed homeomorphisms.
- `PaperLib.AlgebraicTopology.IsGradedHurewiczHom`,
  `PaperLib.AlgebraicTopology.IsGradedHurewiczHom.addEquivOfLe_naturality`,
  `PaperLib.AlgebraicTopology.IsGradedHurewiczHom.bijective_iff_of_le`,
  `PaperLib.AlgebraicTopology.IsGradedHurewiczHom.isGradedBijectiveUpTo_iff`,
  `PaperLib.AlgebraicTopology.IsGradedHurewiczHom.isGradedBijective_iff`: intertwining morphisms of
  graded homomorphisms, naturality, and bounded and global bijectivity transfer.
-/

public section

namespace PaperLib.AlgebraicTopology

section GradedBijectiveUpToConnectivity

variable {π H K : ℕ → Type*} [∀ k : ℕ, AddZeroClass (π k)] [∀ k : ℕ, AddZeroClass (H k)]
  [∀ k : ℕ, AddZeroClass (K k)]

/-- Let $h : \pi \to H$ be a graded additive homomorphism satisfying `IsGradedBijectiveUpTo` up to
degree $n$. If $\pi$ satisfies `IsGradedConnected` at bound $n$, then $H$ does. -/
theorem IsGradedBijectiveUpTo.isGradedConnected_codomain {h : ∀ k : ℕ, π k →+ H k} {n : ℕ}
    (hh : IsGradedBijectiveUpTo h n) (hπ : IsGradedConnected π n) :
    IsGradedConnected H n :=
  hh.isGradedConnected_iff.mp hπ

/-- Let $h : \pi \to H$ be a graded additive homomorphism satisfying `IsGradedBijectiveUpTo` up to
degree $n$. If $H$ satisfies `IsGradedConnected` at bound $n$, then $\pi$ does. -/
theorem IsGradedBijectiveUpTo.isGradedConnected_domain {h : ∀ k : ℕ, π k →+ H k} {n : ℕ}
    (hh : IsGradedBijectiveUpTo h n) (hH : IsGradedConnected H n) :
    IsGradedConnected π n :=
  hh.isGradedConnected_iff.mpr hH

/-- Under `IsGradedBijectiveUpTo` up to degree $n$, for every degree $k \le n$, $\pi_k$ is
`Nontrivial` if and only if $H_k$ is `Nontrivial`. -/
theorem IsGradedBijectiveUpTo.nontrivial_iff_of_le {h : ∀ k : ℕ, π k →+ H k} {n k : ℕ}
    (hh : IsGradedBijectiveUpTo h n) (hk : k ≤ n) :
    Nontrivial (π k) ↔ Nontrivial (H k) :=
  (hh.addEquivOfLe hk).toEquiv.nontrivial_congr

/-- Under `IsGradedBijectiveUpTo` up to degree $n$, the threshold domain group $\pi_n$ is
`Nontrivial` if and only if $H_n$ is `Nontrivial`. -/
theorem IsGradedBijectiveUpTo.nontrivial_self_iff {h : ∀ k : ℕ, π k →+ H k} {n : ℕ}
    (hh : IsGradedBijectiveUpTo h n) :
    Nontrivial (π n) ↔ Nontrivial (H n) :=
  hh.nontrivial_iff_of_le (Nat.le_refl n)

/-- First non-vanishing degree criterion: if $h : \pi \to H$ satisfies `IsGradedBijectiveUpTo` up
to degree $n$ and $\pi$ satisfies `IsGradedConnected` at bound $n$, then $\pi$ satisfies
`IsGradedConnected` at bound $n + 1$ if and only if every element of the threshold codomain group
$H_n$ vanishes. -/
theorem IsGradedBijectiveUpTo.isGradedConnected_succ_iff {h : ∀ k : ℕ, π k →+ H k} {n : ℕ}
    (hh : IsGradedBijectiveUpTo h n) (hπ : IsGradedConnected π n) :
    IsGradedConnected π (n + 1) ↔ ∀ y : H n, y = 0 := by
  rw [PaperLib.AlgebraicTopology.isGradedConnected_succ_iff]
  refine ⟨fun hsucc y ↦ ?_, fun hHn ↦ ⟨hπ, fun x ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hh.bijective_self.surjective y
    rw [hsucc.2 x, map_zero]
  · apply hh.bijective_self.injective
    rw [map_zero]
    exact hHn (h n x)

/-- In every degree $k \le n$, the underlying `AddMonoidHom` of
`IsGradedBijectiveUpTo.addEquivOfLe` equals $h_k$. -/
@[simp, grind =]
lemma IsGradedBijectiveUpTo.toAddMonoidHom_addEquivOfLe {h : ∀ k : ℕ, π k →+ H k} {n k : ℕ}
    (hh : IsGradedBijectiveUpTo h n) (hk : k ≤ n) :
    (hh.addEquivOfLe hk : π k →+ H k) = h k :=
  AddMonoidHom.ext (hh.addEquivOfLe_apply hk)

/-- In every degree $k \le n$, `IsGradedBijectiveUpTo.addEquivOfLe` applied to the identity
morphism `IsGradedBijectiveUpTo.id` equals `AddEquiv.refl`. -/
@[simp, grind =]
theorem IsGradedBijectiveUpTo.addEquivOfLe_id (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    (IsGradedBijectiveUpTo.id π n).addEquivOfLe hk = AddEquiv.refl (π k) :=
  AddEquiv.ext ((IsGradedBijectiveUpTo.id π n).addEquivOfLe_apply hk)

/-- In every degree $k \le n$, `IsGradedBijectiveUpTo.addEquivOfLe` preserves degreewise
composition of graded homomorphisms satisfying `IsGradedBijectiveUpTo`. -/
theorem IsGradedBijectiveUpTo.addEquivOfLe_comp {f : ∀ k : ℕ, π k →+ H k}
    {g : ∀ k : ℕ, H k →+ K k} {n k : ℕ}
    (hg : IsGradedBijectiveUpTo g n) (hf : IsGradedBijectiveUpTo f n) (hk : k ≤ n) :
    (hg.comp hf).addEquivOfLe hk = (hf.addEquivOfLe hk).trans (hg.addEquivOfLe hk) := by
  ext x
  rw [(hg.comp hf).addEquivOfLe_apply hk, AddEquiv.trans_apply,
    hf.addEquivOfLe_apply hk, hg.addEquivOfLe_apply hk, AddMonoidHom.comp_apply]

/-- Every graded family of additive equivalences $e_k : \pi_k \simeq H_k$ satisfies
`IsGradedBijectiveUpTo` at every stage $n \in \mathbb{N}$. -/
theorem IsGradedBijectiveUpTo.of_addEquiv (e : ∀ k : ℕ, π k ≃+ H k) (n : ℕ) :
    IsGradedBijectiveUpTo (fun k : ℕ ↦ (e k).toAddMonoidHom) n :=
  (isGradedBijectiveUpTo_iff _ n).mpr fun k _ ↦ (e k).bijective

/-- Left $2$-out-of-$3$ cancellation for `IsGradedBijectiveUpTo`: if $g$ and $g \circ f$ satisfy
`IsGradedBijectiveUpTo` up to degree $n$, then $f$ satisfies `IsGradedBijectiveUpTo` up to degree
$n$. -/
theorem IsGradedBijectiveUpTo.of_comp_left {f : ∀ k : ℕ, π k →+ H k} {g : ∀ k : ℕ, H k →+ K k}
    {n : ℕ} (hg : IsGradedBijectiveUpTo g n)
    (hcomp : IsGradedBijectiveUpTo (fun k : ℕ ↦ (g k).comp (f k)) n) :
    IsGradedBijectiveUpTo f n :=
  (isGradedBijectiveUpTo_iff f n).mpr fun k hk ↦
    (Function.Bijective.of_comp_iff' (hg.bijective_of_le hk) (f k)).mp (hcomp.bijective_of_le hk)

/-- Right $2$-out-of-$3$ cancellation for `IsGradedBijectiveUpTo`: if $f$ and $g \circ f$ satisfy
`IsGradedBijectiveUpTo` up to degree $n$, then $g$ satisfies `IsGradedBijectiveUpTo` up to degree
$n$. -/
theorem IsGradedBijectiveUpTo.of_comp_right {f : ∀ k : ℕ, π k →+ H k} {g : ∀ k : ℕ, H k →+ K k}
    {n : ℕ} (hf : IsGradedBijectiveUpTo f n)
    (hcomp : IsGradedBijectiveUpTo (fun k : ℕ ↦ (g k).comp (f k)) n) :
    IsGradedBijectiveUpTo g n :=
  (isGradedBijectiveUpTo_iff g n).mpr fun k hk ↦
    (Function.Bijective.of_comp_iff (g k) (hf.bijective_of_le hk)).mp (hcomp.bijective_of_le hk)

/-- When $f$ satisfies `IsGradedBijectiveUpTo` up to degree $n$, the composite $g \circ f$
satisfies `IsGradedBijectiveUpTo` up to degree $n$ if and only if $g$ does. -/
theorem IsGradedBijectiveUpTo.comp_iff_right {f : ∀ k : ℕ, π k →+ H k} {g : ∀ k : ℕ, H k →+ K k}
    {n : ℕ} (hf : IsGradedBijectiveUpTo f n) :
    IsGradedBijectiveUpTo (fun k : ℕ ↦ (g k).comp (f k)) n ↔ IsGradedBijectiveUpTo g n :=
  ⟨hf.of_comp_right, fun hg ↦ hg.comp hf⟩

/-- When $g$ satisfies `IsGradedBijectiveUpTo` up to degree $n$, the composite $g \circ f$
satisfies `IsGradedBijectiveUpTo` up to degree $n$ if and only if $f$ does. -/
theorem IsGradedBijectiveUpTo.comp_iff_left {f : ∀ k : ℕ, π k →+ H k} {g : ∀ k : ℕ, H k →+ K k}
    {n : ℕ} (hg : IsGradedBijectiveUpTo g n) :
    IsGradedBijectiveUpTo (fun k : ℕ ↦ (g k).comp (f k)) n ↔ IsGradedBijectiveUpTo f n :=
  ⟨hg.of_comp_left, fun hf ↦ hg.comp hf⟩

/-- When the composite $g \circ f$ satisfies `IsGradedBijectiveUpTo` up to degree $n$, $f$
satisfies `IsGradedBijectiveUpTo` up to degree $n$ if and only if $g$ does. -/
theorem IsGradedBijectiveUpTo.iff_of_comp {f : ∀ k : ℕ, π k →+ H k} {g : ∀ k : ℕ, H k →+ K k}
    {n : ℕ} (hcomp : IsGradedBijectiveUpTo (fun k : ℕ ↦ (g k).comp (f k)) n) :
    IsGradedBijectiveUpTo f n ↔ IsGradedBijectiveUpTo g n :=
  ⟨fun hf ↦ hf.of_comp_right hcomp, fun hg ↦ hg.of_comp_left hcomp⟩

end GradedBijectiveUpToConnectivity

section GradedBijectiveTwoOfThree

variable {πX πY πZ : ℕ → Type*} [∀ k : ℕ, AddZeroClass (πX k)] [∀ k : ℕ, AddZeroClass (πY k)]
  [∀ k : ℕ, AddZeroClass (πZ k)]

/-- Let $f : \pi^X \to \pi^Y$ and $g : \pi^Y \to \pi^Z$ be graded bijective families
(`IsGradedBijective`). Then their degreewise composition $g \circ f$ is graded bijective. -/
theorem IsGradedBijective.comp {f : ∀ k : ℕ, πX k →+ πY k} {g : ∀ k : ℕ, πY k →+ πZ k}
    (hg : IsGradedBijective g) (hf : IsGradedBijective f) :
    IsGradedBijective (fun k : ℕ ↦ (g k).comp (f k)) :=
  (isGradedBijective_iff _).mpr fun k ↦
    ((isGradedBijective_iff g).mp hg k).comp ((isGradedBijective_iff f).mp hf k)

/-- Let $f : \pi^X \to \pi^Y$ and $g : \pi^Y \to \pi^Z$ be graded additive homomorphisms. If $g$
and $g \circ f$ are graded bijective (`IsGradedBijective`), then $f$ is graded bijective. -/
theorem IsGradedBijective.of_comp_left {f : ∀ k : ℕ, πX k →+ πY k}
    {g : ∀ k : ℕ, πY k →+ πZ k} (hg : IsGradedBijective g)
    (hcomp : IsGradedBijective (fun k : ℕ ↦ (g k).comp (f k))) :
    IsGradedBijective f :=
  (isGradedBijective_iff f).mpr fun k ↦
    (Function.Bijective.of_comp_iff' ((isGradedBijective_iff g).mp hg k) (f k)).mp
      ((isGradedBijective_iff _).mp hcomp k)

/-- Let $f : \pi^X \to \pi^Y$ and $g : \pi^Y \to \pi^Z$ be graded additive homomorphisms. If $f$
and $g \circ f$ are graded bijective (`IsGradedBijective`), then $g$ is graded bijective. -/
theorem IsGradedBijective.of_comp_right {f : ∀ k : ℕ, πX k →+ πY k}
    {g : ∀ k : ℕ, πY k →+ πZ k} (hf : IsGradedBijective f)
    (hcomp : IsGradedBijective (fun k : ℕ ↦ (g k).comp (f k))) :
    IsGradedBijective g :=
  (isGradedBijective_iff g).mpr fun k ↦
    (Function.Bijective.of_comp_iff (g k) ((isGradedBijective_iff f).mp hf k)).mp
      ((isGradedBijective_iff _).mp hcomp k)

/-- Let $f : \pi^X \to \pi^Y$ be graded bijective (`IsGradedBijective`) and $g : \pi^Y \to \pi^Z$
a graded additive homomorphism. Then $g \circ f$ is graded bijective if and only if $g$ is graded
bijective. -/
theorem IsGradedBijective.comp_iff_right {f : ∀ k : ℕ, πX k →+ πY k}
    {g : ∀ k : ℕ, πY k →+ πZ k} (hf : IsGradedBijective f) :
    IsGradedBijective (fun k : ℕ ↦ (g k).comp (f k)) ↔ IsGradedBijective g :=
  ⟨hf.of_comp_right, fun hg ↦ hg.comp hf⟩

/-- Let $f : \pi^X \to \pi^Y$ be a graded additive homomorphism and $g : \pi^Y \to \pi^Z$ be graded
bijective (`IsGradedBijective`). Then $g \circ f$ is graded bijective if and only if $f$ is graded
bijective. -/
theorem IsGradedBijective.comp_iff_left {f : ∀ k : ℕ, πX k →+ πY k}
    {g : ∀ k : ℕ, πY k →+ πZ k} (hg : IsGradedBijective g) :
    IsGradedBijective (fun k : ℕ ↦ (g k).comp (f k)) ↔ IsGradedBijective f :=
  ⟨hg.of_comp_left, fun hf ↦ hg.comp hf⟩

/-- Let $f : \pi^X \to \pi^Y$ and $g : \pi^Y \to \pi^Z$ be graded additive homomorphisms whose
composition $g \circ f$ is graded bijective (`IsGradedBijective`). Then $f$ is graded bijective
if and only if $g$ is graded bijective. -/
theorem IsGradedBijective.iff_of_comp {f : ∀ k : ℕ, πX k →+ πY k}
    {g : ∀ k : ℕ, πY k →+ πZ k}
    (hcomp : IsGradedBijective (fun k : ℕ ↦ (g k).comp (f k))) :
    IsGradedBijective f ↔ IsGradedBijective g :=
  ⟨fun hf ↦ hf.of_comp_right hcomp, fun hg ↦ hg.of_comp_left hcomp⟩

/-- In every degree $k \in \mathbb{N}$, the underlying `AddMonoidHom` of
`IsGradedBijective.addEquiv` equals $f_k$. -/
@[simp, grind =]
lemma IsGradedBijective.toAddMonoidHom_addEquiv {f : ∀ k : ℕ, πX k →+ πY k}
    (hf : IsGradedBijective f) (k : ℕ) :
    (hf.addEquiv k : πX k →+ πY k) = f k :=
  AddMonoidHom.ext (hf.addEquiv_apply k)

/-- In every degree $k \in \mathbb{N}$, the additive isomorphism associated to the identity family
`IsGradedBijective.id` is `AddEquiv.refl`. -/
@[simp, grind =]
theorem IsGradedBijective.addEquiv_id (k : ℕ) :
    (IsGradedBijective.id (πX := πX)).addEquiv k = AddEquiv.refl (πX k) :=
  AddEquiv.ext ((IsGradedBijective.id (πX := πX)).addEquiv_apply k)

/-- In every degree $k \in \mathbb{N}$, the additive isomorphism associated to `hf.symm` equals
`(hf.addEquiv k).symm`. -/
theorem IsGradedBijective.addEquiv_symm {f : ∀ k : ℕ, πX k →+ πY k}
    (hf : IsGradedBijective f) (k : ℕ) :
    hf.symm.addEquiv k = (hf.addEquiv k).symm :=
  AddEquiv.ext (hf.symm.addEquiv_apply k)

/-- In every degree $k \in \mathbb{N}$, the additive isomorphism associated to the composite of two
graded bijective families equals the composite of their induced additive isomorphisms. -/
theorem IsGradedBijective.addEquiv_comp {f : ∀ k : ℕ, πX k →+ πY k}
    {g : ∀ k : ℕ, πY k →+ πZ k} (hg : IsGradedBijective g) (hf : IsGradedBijective f)
    (k : ℕ) :
    (hg.comp hf).addEquiv k = (hf.addEquiv k).trans (hg.addEquiv k) := by
  ext x
  rw [(hg.comp hf).addEquiv_apply k, AddEquiv.trans_apply,
    hf.addEquiv_apply k, hg.addEquiv_apply k, AddMonoidHom.comp_apply]

/-- Every graded family of additive equivalences $e_k : \pi^X_k \simeq \pi^Y_k$ is graded
bijective (`IsGradedBijective`) via its forward homomorphisms. -/
theorem IsGradedBijective.of_addEquiv (e : ∀ k : ℕ, πX k ≃+ πY k) :
    IsGradedBijective (fun k : ℕ ↦ (e k).toAddMonoidHom) :=
  (isGradedBijective_iff _).mpr fun k ↦ (e k).bijective

/-- Every graded bijective family (`IsGradedBijective`) preserves and reflects `Nontrivial` in
each degree $k \in \mathbb{N}$. -/
theorem IsGradedBijective.nontrivial_iff {f : ∀ k : ℕ, πX k →+ πY k}
    (hf : IsGradedBijective f) (k : ℕ) :
    Nontrivial (πX k) ↔ Nontrivial (πY k) :=
  (hf.addEquiv k).toEquiv.nontrivial_congr

end GradedBijectiveTwoOfThree

section ReducedAbelianizedHomotopyGroupFunctoriality

/- Explicit universe parameters `u, v, w` match `ReducedAbelianizedHomotopyGroup` in `Defs.lean`,
where each degree of `ReducedAbelianizedHomotopyGroup X x₀` inhabits `Type u` for `X : Type u`. -/
universe u v w

open scoped Topology

/-- Functorial pushforward on canonical reduced abelianized homotopy groups
(`ReducedAbelianizedHomotopyGroup`) induced by a continuous map $f : C(X, Y)$ sending
$x_0 \mapsto y_0$: equal to $0$ in degree $0$, to `Abelianization.map` of `HomotopyGroup.mapHom`
on $\pi_1$ in degree $1$, and to `HomotopyGroup.mapHom` on $\pi_{m+2}$ in degrees $m + 2 \ge 2$. -/
@[expose]
noncomputable def ReducedAbelianizedHomotopyGroup.map {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hx : f x₀ = y₀) :
    ∀ k : ℕ, ReducedAbelianizedHomotopyGroup X x₀ k →+ ReducedAbelianizedHomotopyGroup Y y₀ k
  | 0 => 0
  | 1 =>
    (reducedAbelianizedHomotopyGroupOneMulEquiv Y y₀).toAdditiveRight.symm.toAddMonoidHom.comp
      ((MonoidHom.toAdditive (Group.Abelianization.map (HomotopyGroup.mapHom (N :=
        Fin 1) f hx))).comp
        (reducedAbelianizedHomotopyGroupOneMulEquiv X x₀).toAdditiveRight.toAddMonoidHom)
  | m + 2 =>
    (reducedAbelianizedHomotopyGroupAddTwoMulEquiv Y y₀ m).toAdditiveRight.symm.toAddMonoidHom.comp
      ((MonoidHom.toAdditive (HomotopyGroup.mapHom (N := Fin (m + 2)) f hx)).comp
        (reducedAbelianizedHomotopyGroupAddTwoMulEquiv X x₀ m).toAdditiveRight.toAddMonoidHom)

/-- In degree $0$, the pushforward `ReducedAbelianizedHomotopyGroup.map` is the zero
homomorphism. -/
@[simp, grind =]
lemma ReducedAbelianizedHomotopyGroup.map_zero {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hx : f x₀ = y₀) :
    ReducedAbelianizedHomotopyGroup.map f hx 0 = 0 :=
  rfl

/-- In degree $1$, `ReducedAbelianizedHomotopyGroup.map` unfolds via `Abelianization.map` on
$\pi_1(X, x_0)$. -/
lemma ReducedAbelianizedHomotopyGroup.map_one {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hx : f x₀ = y₀) :
    ReducedAbelianizedHomotopyGroup.map f hx 1 =
      (reducedAbelianizedHomotopyGroupOneMulEquiv Y y₀).toAdditiveRight.symm.toAddMonoidHom.comp
        ((MonoidHom.toAdditive (Group.Abelianization.map (HomotopyGroup.mapHom (N :=
          Fin 1) f hx))).comp
          (reducedAbelianizedHomotopyGroupOneMulEquiv X x₀).toAdditiveRight.toAddMonoidHom) :=
  rfl

/-- In degree $m + 2$, `ReducedAbelianizedHomotopyGroup.map` unfolds via `HomotopyGroup.mapHom` on
$\pi_{m+2}(X, x_0)$. -/
lemma ReducedAbelianizedHomotopyGroup.map_add_two {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hx : f x₀ = y₀) (m : ℕ) :
    ReducedAbelianizedHomotopyGroup.map f hx (m + 2) =
      (reducedAbelianizedHomotopyGroupAddTwoMulEquiv Y
        y₀ m).toAdditiveRight.symm.toAddMonoidHom.comp
        ((MonoidHom.toAdditive (HomotopyGroup.mapHom (N := Fin (m + 2)) f hx)).comp
          (reducedAbelianizedHomotopyGroupAddTwoMulEquiv X
            x₀ m).toAdditiveRight.toAddMonoidHom) :=
  rfl

/-- Equal pointed continuous maps induce the same pushforward on
`ReducedAbelianizedHomotopyGroup`. -/
lemma ReducedAbelianizedHomotopyGroup.map_congr {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    {f₁ f₂ : C(X, Y)} (h : f₁ = f₂) (hx₁ : f₁ x₀ = y₀) (hx₂ : f₂ x₀ = y₀) :
    ReducedAbelianizedHomotopyGroup.map f₁ hx₁ = ReducedAbelianizedHomotopyGroup.map f₂ hx₂ := by
  subst h
  rfl

private lemma homotopyGroup_mapHom_id_of_eq {N : Type*} [DecidableEq N] [Nonempty N]
    {X : Type u} [TopologicalSpace X] {x₀ : X} (hx : ContinuousMap.id X x₀ = x₀) :
    HomotopyGroup.mapHom (N := N) (ContinuousMap.id X) hx =
      MonoidHom.id (HomotopyGroup N X x₀) := by
  ext a
  rw [HomotopyGroup.mapHom_apply, MonoidHom.id_apply]
  exact (HomotopyGroup.map_congr rfl hx _ a).trans (HomotopyGroup.map_id_apply a)

/-- Pushing forward `ReducedAbelianizedHomotopyGroup` along `ContinuousMap.id` yields
`AddMonoidHom.id` in every degree $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem ReducedAbelianizedHomotopyGroup.map_id (X : Type u) [TopologicalSpace X] (x₀ : X)
    {hx : ContinuousMap.id X x₀ = x₀} (k : ℕ) :
    ReducedAbelianizedHomotopyGroup.map (ContinuousMap.id X) hx k =
      AddMonoidHom.id (ReducedAbelianizedHomotopyGroup X x₀ k) := by
  match k with
  | 0 =>
    ext x
    exact Subsingleton.elim _ _
  | 1 =>
    rw [ReducedAbelianizedHomotopyGroup.map_one, homotopyGroup_mapHom_id_of_eq hx,
      Group.Abelianization.map_id]
    ext x
    exact (reducedAbelianizedHomotopyGroupOneMulEquiv X x₀).toAdditiveRight.symm_apply_apply x
  | m + 2 =>
    rw [ReducedAbelianizedHomotopyGroup.map_add_two, homotopyGroup_mapHom_id_of_eq hx]
    ext x
    exact
      (reducedAbelianizedHomotopyGroupAddTwoMulEquiv X x₀ m).toAdditiveRight.symm_apply_apply x

/-- Functorial composition law for `ReducedAbelianizedHomotopyGroup.map` across composable
basepoint-preserving continuous maps. -/
theorem ReducedAbelianizedHomotopyGroup.map_comp {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {x₀ : X} {y₀ : Y} {z₀ : Z} (g : C(Y, Z)) (hy : g y₀ = z₀) (f : C(X, Y)) (hx : f x₀ = y₀)
    (hxz : (g.comp f) x₀ = z₀) (k : ℕ) :
    ReducedAbelianizedHomotopyGroup.map (g.comp f) hxz k =
      (ReducedAbelianizedHomotopyGroup.map g hy k).comp
        (ReducedAbelianizedHomotopyGroup.map f hx k) := by
  match k with
  | 0 => rfl
  | 1 =>
    have hhom : HomotopyGroup.mapHom (N := Fin 1) (g.comp f) hxz =
        (HomotopyGroup.mapHom g hy).comp (HomotopyGroup.mapHom f hx) :=
      (HomotopyGroup.mapHom_comp g hy f hx).symm
    have hab : ∀ z, Group.Abelianization.map ((HomotopyGroup.mapHom (N := Fin 1) g hy).comp
        (HomotopyGroup.mapHom f hx)) z =
        Group.Abelianization.map (HomotopyGroup.mapHom g hy)
          (Group.Abelianization.map (HomotopyGroup.mapHom f hx) z) :=
      fun z ↦ Quotient.inductionOn z fun _ ↦ rfl
    rw [ReducedAbelianizedHomotopyGroup.map_one, ReducedAbelianizedHomotopyGroup.map_one,
      ReducedAbelianizedHomotopyGroup.map_one, hhom]
    ext x
    simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
      AddEquiv.apply_symm_apply, MonoidHom.toAdditive_apply_apply, toMul_ofMul]
    exact congrArg _ (congrArg Additive.ofMul (hab _))
  | m + 2 =>
    have hhom : HomotopyGroup.mapHom (N := Fin (m + 2)) (g.comp f) hxz =
        (HomotopyGroup.mapHom g hy).comp (HomotopyGroup.mapHom f hx) :=
      (HomotopyGroup.mapHom_comp g hy f hx).symm
    rw [ReducedAbelianizedHomotopyGroup.map_add_two, ReducedAbelianizedHomotopyGroup.map_add_two,
      ReducedAbelianizedHomotopyGroup.map_add_two, hhom]
    ext x
    simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
      AddEquiv.apply_symm_apply, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
      MonoidHom.comp_apply]

/-- If two basepoint-preserving continuous maps compose to `ContinuousMap.id`, their pushforwards
on `ReducedAbelianizedHomotopyGroup` compose to `AddMonoidHom.id` in every degree
$k \in \mathbb{N}$. -/
lemma reducedAbelianizedHomotopyGroup_map_comp_eq_id {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (g : C(Y, X)) (hy : g y₀ = x₀) (f : C(X, Y)) (hx : f x₀ = y₀)
    (hid : g.comp f = ContinuousMap.id X) (k : ℕ) :
    (ReducedAbelianizedHomotopyGroup.map g hy k).comp
        (ReducedAbelianizedHomotopyGroup.map f hx k) =
      AddMonoidHom.id (ReducedAbelianizedHomotopyGroup X x₀ k) := by
  have hxx : (g.comp f) x₀ = x₀ := DFunLike.congr_fun hid x₀
  rw [← ReducedAbelianizedHomotopyGroup.map_comp g hy f hx hxx,
    congrFun (ReducedAbelianizedHomotopyGroup.map_congr hid hxx (ContinuousMap.id_apply x₀)) k,
    ReducedAbelianizedHomotopyGroup.map_id]

/-- Every homeomorphism $e : X \simeq_t Y$ sending $x_0 \mapsto y_0$ induces a graded bijective
family (`IsGradedBijective`) on `ReducedAbelianizedHomotopyGroup`. -/
theorem Homeomorph.isGradedBijective_reducedAbelianizedHomotopyGroup
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (e : X ≃ₜ Y) (hx : e x₀ = y₀) :
    IsGradedBijective (ReducedAbelianizedHomotopyGroup.map (e : C(X, Y)) hx) := by
  have hy : (e.symm : C(Y, X)) y₀ = x₀ := e.symm_apply_eq.mpr hx.symm
  have hleft :=
    reducedAbelianizedHomotopyGroup_map_comp_eq_id (e.symm : C(Y, X)) hy (e : C(X, Y)) hx
      (ContinuousMap.ext e.symm_apply_apply)
  have hright :=
    reducedAbelianizedHomotopyGroup_map_comp_eq_id (e : C(X, Y)) hx (e.symm : C(Y, X)) hy
      (ContinuousMap.ext e.apply_symm_apply)
  exact (isGradedBijective_iff _).mpr fun k ↦
    ⟨Function.LeftInverse.injective (DFunLike.congr_fun (hleft k)),
      Function.RightInverse.surjective (DFunLike.congr_fun (hright k))⟩

/-- Canonical degreewise additive group isomorphism
$\widetilde{\pi}^{\mathrm{ab}}_k(X, x_0) \simeq \widetilde{\pi}^{\mathrm{ab}}_k(Y, y_0)$ induced by
a homeomorphism $e : X \simeq_t Y$ sending $x_0 \mapsto y_0$. -/
@[expose]
noncomputable def Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (e : X ≃ₜ Y) (hx : e x₀ = y₀) (k : ℕ) :
    ReducedAbelianizedHomotopyGroup X x₀ k ≃+ ReducedAbelianizedHomotopyGroup Y y₀ k where
  toFun := ReducedAbelianizedHomotopyGroup.map (e : C(X, Y)) hx k
  invFun :=
    ReducedAbelianizedHomotopyGroup.map (e.symm : C(Y, X)) (e.symm_apply_eq.mpr hx.symm) k
  left_inv a :=
    DFunLike.congr_fun
      (reducedAbelianizedHomotopyGroup_map_comp_eq_id (e.symm : C(Y, X))
        (e.symm_apply_eq.mpr hx.symm) (e : C(X, Y)) hx (ContinuousMap.ext e.symm_apply_apply) k) a
  right_inv b :=
    DFunLike.congr_fun
      (reducedAbelianizedHomotopyGroup_map_comp_eq_id (e : C(X, Y)) hx (e.symm : C(Y, X))
        (e.symm_apply_eq.mpr hx.symm) (ContinuousMap.ext e.apply_symm_apply) k) b
  map_add' := (ReducedAbelianizedHomotopyGroup.map (e : C(X, Y)) hx k).map_add

/-- Definitional unfolding of `Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv`. -/
lemma Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv_def
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (e : X ≃ₜ Y) (hx : e x₀ = y₀) (k : ℕ) :
    Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv e hx k =
      { toFun := ReducedAbelianizedHomotopyGroup.map (e : C(X, Y)) hx k
        invFun :=
          ReducedAbelianizedHomotopyGroup.map (e.symm : C(Y, X)) (e.symm_apply_eq.mpr hx.symm) k
        left_inv := fun a ↦
          DFunLike.congr_fun
            (reducedAbelianizedHomotopyGroup_map_comp_eq_id (e.symm : C(Y, X))
              (e.symm_apply_eq.mpr hx.symm) (e : C(X, Y)) hx
              (ContinuousMap.ext e.symm_apply_apply) k) a
        right_inv := fun b ↦
          DFunLike.congr_fun
            (reducedAbelianizedHomotopyGroup_map_comp_eq_id (e : C(X, Y)) hx (e.symm : C(Y, X))
              (e.symm_apply_eq.mpr hx.symm) (ContinuousMap.ext e.apply_symm_apply) k) b
        map_add' := (ReducedAbelianizedHomotopyGroup.map (e : C(X, Y)) hx k).map_add } :=
  rfl

/-- Coercing `Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv` to an additive homomorphism gives
`ReducedAbelianizedHomotopyGroup.map`. -/
@[simp, grind =]
lemma Homeomorph.toAddMonoidHom_reducedAbelianizedHomotopyGroupAddEquiv
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (e : X ≃ₜ Y) (hx : e x₀ = y₀) (k : ℕ) :
    (Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv e hx k :
        ReducedAbelianizedHomotopyGroup X x₀ k →+ ReducedAbelianizedHomotopyGroup Y y₀ k) =
      ReducedAbelianizedHomotopyGroup.map (e : C(X, Y)) hx k :=
  rfl

/-- Forward evaluation of `Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv` agrees with
`ReducedAbelianizedHomotopyGroup.map`. -/
@[simp, grind =]
lemma Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv_apply
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (e : X ≃ₜ Y) (hx : e x₀ = y₀) (k : ℕ) (a : ReducedAbelianizedHomotopyGroup X x₀ k) :
    Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv e hx k a =
      ReducedAbelianizedHomotopyGroup.map (e : C(X, Y)) hx k a :=
  rfl

/-- The inverse of `Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv` equals the additive
isomorphism induced by the inverse homeomorphism $e^{-1} : Y \simeq_t X$. -/
@[simp, grind =]
lemma Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv_symm
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (e : X ≃ₜ Y) (hx : e x₀ = y₀) (k : ℕ) :
    (Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv e hx k).symm =
      Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv
        e.symm (e.symm_apply_eq.mpr hx.symm) k :=
  rfl

/-- Inverse evaluation of `Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv` agrees with
`ReducedAbelianizedHomotopyGroup.map` along $e^{-1}$. -/
@[grind =]
lemma Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv_symm_apply
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (e : X ≃ₜ Y) (hx : e x₀ = y₀) (k : ℕ) (b : ReducedAbelianizedHomotopyGroup Y y₀ k) :
    (Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv e hx k).symm b =
      ReducedAbelianizedHomotopyGroup.map
        (e.symm : C(Y, X)) (e.symm_apply_eq.mpr hx.symm) k b :=
  rfl

/-- For `Homeomorph.refl`, `Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv` equals
`AddEquiv.refl` in every degree $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv_refl
    (X : Type u) [TopologicalSpace X] (x₀ : X) {hx : _root_.Homeomorph.refl X x₀ = x₀} (k : ℕ) :
    Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv (_root_.Homeomorph.refl X) hx k =
      AddEquiv.refl (ReducedAbelianizedHomotopyGroup X x₀ k) :=
  AddEquiv.ext fun a ↦
    DFunLike.congr_fun (ReducedAbelianizedHomotopyGroup.map_id X x₀ (hx := hx) k) a

/-- Functorial composition law for `Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv` across
composable pointed homeomorphisms $e_1 : X \simeq_t Y$ and $e_2 : Y \simeq_t Z$. -/
theorem Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv_trans
    {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {x₀ : X} {y₀ : Y} {z₀ : Z} (e₁ : X ≃ₜ Y) (hx : e₁ x₀ = y₀) (e₂ : Y ≃ₜ Z) (hy : e₂ y₀ = z₀)
    (hxz : (e₁.trans e₂) x₀ = z₀) (k : ℕ) :
    Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv (e₁.trans e₂) hxz k =
      (Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv e₁ hx k).trans
        (Homeomorph.reducedAbelianizedHomotopyGroupAddEquiv e₂ hy k) :=
  AddEquiv.ext fun a ↦
    DFunLike.congr_fun
      (ReducedAbelianizedHomotopyGroup.map_comp (e₂ : C(Y, Z)) hy (e₁ : C(X, Y)) hx hxz k) a

end ReducedAbelianizedHomotopyGroupFunctoriality

section GradedHurewiczIntertwining

/-- Given two graded additive homomorphisms $h^{(1)} : \pi^{(1)} \to H^{(1)}$ and
$h^{(2)} : \pi^{(2)} \to H^{(2)}$, a pair of graded additive homomorphisms
$f_\pi : \pi^{(1)} \to \pi^{(2)}$ and $f_H : H^{(1)} \to H^{(2)}$ forms an intertwining morphism
of graded Hurewicz homomorphisms if $f_{H, k} \circ h^{(1)}_k = h^{(2)}_k \circ f_{\pi, k}$ holds
in every degree $k \in \mathbb{N}$. -/
@[expose]
def IsGradedHurewiczHom {π₁ H₁ π₂ H₂ : ℕ → Type*}
    [∀ k : ℕ, AddZeroClass (π₁ k)] [∀ k : ℕ, AddZeroClass (H₁ k)]
    [∀ k : ℕ, AddZeroClass (π₂ k)] [∀ k : ℕ, AddZeroClass (H₂ k)]
    (h₁ : ∀ k : ℕ, π₁ k →+ H₁ k) (h₂ : ∀ k : ℕ, π₂ k →+ H₂ k)
    (fπ : ∀ k : ℕ, π₁ k →+ π₂ k) (fH : ∀ k : ℕ, H₁ k →+ H₂ k) : Prop :=
  ∀ k : ℕ, (fH k).comp (h₁ k) = (h₂ k).comp (fπ k)

variable {π₁ H₁ π₂ H₂ π₃ H₃ : ℕ → Type*}
  [∀ k : ℕ, AddZeroClass (π₁ k)] [∀ k : ℕ, AddZeroClass (H₁ k)]
  [∀ k : ℕ, AddZeroClass (π₂ k)] [∀ k : ℕ, AddZeroClass (H₂ k)]
  [∀ k : ℕ, AddZeroClass (π₃ k)] [∀ k : ℕ, AddZeroClass (H₃ k)]

/-- Unfolding characterization of `IsGradedHurewiczHom` as degreewise equality of composite
additive homomorphisms $f_{H, k} \circ h^{(1)}_k = h^{(2)}_k \circ f_{\pi, k}$. -/
@[grind =]
lemma isGradedHurewiczHom_iff (h₁ : ∀ k : ℕ, π₁ k →+ H₁ k) (h₂ : ∀ k : ℕ, π₂ k →+ H₂ k)
    (fπ : ∀ k : ℕ, π₁ k →+ π₂ k) (fH : ∀ k : ℕ, H₁ k →+ H₂ k) :
    IsGradedHurewiczHom h₁ h₂ fπ fH ↔
      ∀ k : ℕ, (fH k).comp (h₁ k) = (h₂ k).comp (fπ k) :=
  Iff.rfl

/-- Elementwise characterization of `IsGradedHurewiczHom`: $(f_\pi, f_H)$ intertwines
$(h^{(1)}, h^{(2)})$ if and only if $f_{H, k}(h^{(1)}_k(x)) = h^{(2)}_k(f_{\pi, k}(x))$ for all
$k \in \mathbb{N}$ and $x \in \pi^{(1)}_k$. -/
lemma isGradedHurewiczHom_iff_forall (h₁ : ∀ k : ℕ, π₁ k →+ H₁ k) (h₂ : ∀ k : ℕ, π₂ k →+ H₂ k)
    (fπ : ∀ k : ℕ, π₁ k →+ π₂ k) (fH : ∀ k : ℕ, H₁ k →+ H₂ k) :
    IsGradedHurewiczHom h₁ h₂ fπ fH ↔
      ∀ k : ℕ, ∀ x : π₁ k, fH k (h₁ k x) = h₂ k (fπ k x) := by
  simp only [isGradedHurewiczHom_iff, DFunLike.ext_iff, AddMonoidHom.comp_apply]

/-- Degreewise intertwining identity $f_{H, k} \circ h^{(1)}_k = h^{(2)}_k \circ f_{\pi, k}$ for a
pair $(f_\pi, f_H)$ satisfying `IsGradedHurewiczHom`. -/
lemma IsGradedHurewiczHom.comp_eq {h₁ : ∀ k : ℕ, π₁ k →+ H₁ k} {h₂ : ∀ k : ℕ, π₂ k →+ H₂ k}
    {fπ : ∀ k : ℕ, π₁ k →+ π₂ k} {fH : ∀ k : ℕ, H₁ k →+ H₂ k}
    (hf : IsGradedHurewiczHom h₁ h₂ fπ fH) (k : ℕ) :
    (fH k).comp (h₁ k) = (h₂ k).comp (fπ k) :=
  hf k

/-- Pointwise intertwining identity $f_{H, k}(h^{(1)}_k(x)) = h^{(2)}_k(f_{\pi, k}(x))$ for a pair
$(f_\pi, f_H)$ satisfying `IsGradedHurewiczHom`. -/
lemma IsGradedHurewiczHom.apply_eq {h₁ : ∀ k : ℕ, π₁ k →+ H₁ k} {h₂ : ∀ k : ℕ, π₂ k →+ H₂ k}
    {fπ : ∀ k : ℕ, π₁ k →+ π₂ k} {fH : ∀ k : ℕ, H₁ k →+ H₂ k}
    (hf : IsGradedHurewiczHom h₁ h₂ fπ fH) (k : ℕ) (x : π₁ k) :
    fH k (h₁ k x) = h₂ k (fπ k x) :=
  DFunLike.congr_fun (hf.comp_eq k) x

/-- For any graded additive homomorphism $h : \pi^{(1)} \to H^{(1)}$, the pair of degreewise
identity homomorphisms satisfies `IsGradedHurewiczHom`. -/
theorem IsGradedHurewiczHom.id (h : ∀ k : ℕ, π₁ k →+ H₁ k) :
    IsGradedHurewiczHom h h (fun k ↦ AddMonoidHom.id (π₁ k)) (fun k ↦ AddMonoidHom.id (H₁ k)) :=
  fun k ↦ (AddMonoidHom.id_comp (h k)).trans (AddMonoidHom.comp_id (h k)).symm

/-- Intertwining pairs satisfying `IsGradedHurewiczHom` are closed under degreewise composition. -/
theorem IsGradedHurewiczHom.comp {h₁ : ∀ k : ℕ, π₁ k →+ H₁ k} {h₂ : ∀ k : ℕ, π₂ k →+ H₂ k}
    {h₃ : ∀ k : ℕ, π₃ k →+ H₃ k} {fπ : ∀ k : ℕ, π₁ k →+ π₂ k} {fH : ∀ k : ℕ, H₁ k →+ H₂ k}
    {gπ : ∀ k : ℕ, π₂ k →+ π₃ k} {gH : ∀ k : ℕ, H₂ k →+ H₃ k}
    (hg : IsGradedHurewiczHom h₂ h₃ gπ gH) (hf : IsGradedHurewiczHom h₁ h₂ fπ fH) :
    IsGradedHurewiczHom h₁ h₃ (fun k ↦ (gπ k).comp (fπ k)) (fun k ↦ (gH k).comp (fH k)) := by
  intro k
  calc
    ((gH k).comp (fH k)).comp (h₁ k) = (gH k).comp ((fH k).comp (h₁ k)) := rfl
    _ = (gH k).comp ((h₂ k).comp (fπ k)) := by rw [hf.comp_eq k]
    _ = ((gH k).comp (h₂ k)).comp (fπ k) := rfl
    _ = ((h₃ k).comp (gπ k)).comp (fπ k) := by rw [hg.comp_eq k]
    _ = (h₃ k).comp ((gπ k).comp (fπ k)) := rfl

/-- The pair of degreewise zero homomorphisms intertwines any two graded homomorphisms $h^{(1)}$
and $h^{(2)}$. -/
theorem IsGradedHurewiczHom.zero (h₁ : ∀ k : ℕ, π₁ k →+ H₁ k) (h₂ : ∀ k : ℕ, π₂ k →+ H₂ k) :
    IsGradedHurewiczHom h₁ h₂ (fun _ ↦ 0) (fun _ ↦ 0) :=
  fun k ↦ (AddMonoidHom.zero_comp (h₁ k)).trans (AddMonoidHom.comp_zero (h₂ k)).symm

/-- Symmetry of `IsGradedHurewiczHom` along graded bijective families: if $(f_\pi, f_H)$
intertwines $(h^{(1)}, h^{(2)})$ and both $f_\pi$ and $f_H$ satisfy `IsGradedBijective`, then
their degreewise inverse homomorphisms intertwine $(h^{(2)}, h^{(1)})$. -/
theorem IsGradedHurewiczHom.symm {h₁ : ∀ k : ℕ, π₁ k →+ H₁ k} {h₂ : ∀ k : ℕ, π₂ k →+ H₂ k}
    {fπ : ∀ k : ℕ, π₁ k →+ π₂ k} {fH : ∀ k : ℕ, H₁ k →+ H₂ k}
    (hf : IsGradedHurewiczHom h₁ h₂ fπ fH)
    (eπ : IsGradedBijective fπ) (eH : IsGradedBijective fH) :
    IsGradedHurewiczHom h₂ h₁
      (fun k ↦ (eπ.addEquiv k).symm.toAddMonoidHom)
      (fun k ↦ (eH.addEquiv k).symm.toAddMonoidHom) := by
  rw [isGradedHurewiczHom_iff_forall]
  intro k x
  apply eH.injective k
  simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, eH.apply_addEquiv_symm_apply,
    hf.apply_eq, eπ.apply_addEquiv_symm_apply]

/-- Naturality of `IsGradedBijectiveUpTo.addEquivOfLe` in degrees $k \le n$ with respect to an
intertwining pair satisfying `IsGradedHurewiczHom`. -/
theorem IsGradedHurewiczHom.addEquivOfLe_naturality {h₁ : ∀ k : ℕ, π₁ k →+ H₁ k}
    {h₂ : ∀ k : ℕ, π₂ k →+ H₂ k} {fπ : ∀ k : ℕ, π₁ k →+ π₂ k} {fH : ∀ k : ℕ, H₁ k →+ H₂ k}
    (hf : IsGradedHurewiczHom h₁ h₂ fπ fH) {n k : ℕ}
    (hh₁ : IsGradedBijectiveUpTo h₁ n) (hh₂ : IsGradedBijectiveUpTo h₂ n) (hk : k ≤ n)
    (x : π₁ k) :
    fH k (hh₁.addEquivOfLe hk x) = hh₂.addEquivOfLe hk (fπ k x) := by
  rw [hh₁.addEquivOfLe_apply hk, hh₂.addEquivOfLe_apply hk]
  exact hf.apply_eq k x

/-- Naturality of the inverse of `IsGradedBijectiveUpTo.addEquivOfLe` in degrees $k \le n$ with
respect to an intertwining pair satisfying `IsGradedHurewiczHom`. -/
theorem IsGradedHurewiczHom.addEquivOfLe_symm_naturality {h₁ : ∀ k : ℕ, π₁ k →+ H₁ k}
    {h₂ : ∀ k : ℕ, π₂ k →+ H₂ k} {fπ : ∀ k : ℕ, π₁ k →+ π₂ k} {fH : ∀ k : ℕ, H₁ k →+ H₂ k}
    (hf : IsGradedHurewiczHom h₁ h₂ fπ fH) {n k : ℕ}
    (hh₁ : IsGradedBijectiveUpTo h₁ n) (hh₂ : IsGradedBijectiveUpTo h₂ n) (hk : k ≤ n)
    (y : H₁ k) :
    (hh₂.addEquivOfLe hk).symm (fH k y) = fπ k ((hh₁.addEquivOfLe hk).symm y) := by
  apply (hh₂.addEquivOfLe hk).injective
  rw [AddEquiv.apply_symm_apply, ← hf.addEquivOfLe_naturality hh₁ hh₂ hk,
    AddEquiv.apply_symm_apply]

/-- If $(f_\pi, f_H)$ intertwines $(h^{(1)}, h^{(2)})$ and both $h^{(1)}$ and $h^{(2)}$ satisfy
`IsGradedBijectiveUpTo` up to degree $n$, then for every $k \le n$, $f_{H, k}$ is bijective if
and only if $f_{\pi, k}$ is bijective. -/
theorem IsGradedHurewiczHom.bijective_iff_of_le {h₁ : ∀ k : ℕ, π₁ k →+ H₁ k}
    {h₂ : ∀ k : ℕ, π₂ k →+ H₂ k} {fπ : ∀ k : ℕ, π₁ k →+ π₂ k} {fH : ∀ k : ℕ, H₁ k →+ H₂ k}
    (hf : IsGradedHurewiczHom h₁ h₂ fπ fH) {n k : ℕ}
    (hh₁ : IsGradedBijectiveUpTo h₁ n) (hh₂ : IsGradedBijectiveUpTo h₂ n) (hk : k ≤ n) :
    Function.Bijective (fH k) ↔ Function.Bijective (fπ k) := by
  have hcomm : ⇑(fH k) ∘ ⇑(h₁ k) = ⇑(h₂ k) ∘ ⇑(fπ k) := funext (hf.apply_eq k)
  calc
    Function.Bijective (fH k) ↔ Function.Bijective (⇑(fH k) ∘ ⇑(h₁ k)) :=
      (Function.Bijective.of_comp_iff (fH k) (hh₁.bijective_of_le hk)).symm
    _ ↔ Function.Bijective (⇑(h₂ k) ∘ ⇑(fπ k)) := by rw [hcomm]
    _ ↔ Function.Bijective (fπ k) :=
      Function.Bijective.of_comp_iff' (hh₂.bijective_of_le hk) (fπ k)

/-- Bounded bijectivity transfer: if $(f_\pi, f_H)$ intertwines $(h^{(1)}, h^{(2)})$ and both
$h^{(1)}$ and $h^{(2)}$ satisfy `IsGradedBijectiveUpTo` up to degree $n$, then for every stage
$m \le n$, $f_H$ satisfies `IsGradedBijectiveUpTo` at $m$ if and only if $f_\pi$ does. -/
theorem IsGradedHurewiczHom.isGradedBijectiveUpTo_iff {h₁ : ∀ k : ℕ, π₁ k →+ H₁ k}
    {h₂ : ∀ k : ℕ, π₂ k →+ H₂ k} {fπ : ∀ k : ℕ, π₁ k →+ π₂ k} {fH : ∀ k : ℕ, H₁ k →+ H₂ k}
    (hf : IsGradedHurewiczHom h₁ h₂ fπ fH) {m n : ℕ}
    (hh₁ : IsGradedBijectiveUpTo h₁ n) (hh₂ : IsGradedBijectiveUpTo h₂ n) (hmn : m ≤ n) :
    IsGradedBijectiveUpTo fH m ↔ IsGradedBijectiveUpTo fπ m := by
  rw [PaperLib.AlgebraicTopology.isGradedBijectiveUpTo_iff,
    PaperLib.AlgebraicTopology.isGradedBijectiveUpTo_iff]
  exact forall_congr' fun _ ↦ imp_congr_right fun hkm ↦
    hf.bijective_iff_of_le hh₁ hh₂ (Nat.le_trans hkm hmn)

/-- If $(f_\pi, f_H)$ intertwines $(h^{(1)}, h^{(2)})$, $f_\pi$ is graded bijective
(`IsGradedBijective`), and both $h^{(1)}$ and $h^{(2)}$ satisfy `IsGradedBijectiveUpTo` up to
degree $n$, then $f_{H, k}$ is bijective for every $k \le n$. -/
theorem IsGradedHurewiczHom.bijective_codomain_of_le {h₁ : ∀ k : ℕ, π₁ k →+ H₁ k}
    {h₂ : ∀ k : ℕ, π₂ k →+ H₂ k} {fπ : ∀ k : ℕ, π₁ k →+ π₂ k} {fH : ∀ k : ℕ, H₁ k →+ H₂ k}
    (hf : IsGradedHurewiczHom h₁ h₂ fπ fH) (hπ : IsGradedBijective fπ) {n k : ℕ}
    (hh₁ : IsGradedBijectiveUpTo h₁ n) (hh₂ : IsGradedBijectiveUpTo h₂ n) (hk : k ≤ n) :
    Function.Bijective (fH k) :=
  (hf.bijective_iff_of_le hh₁ hh₂ hk).mpr
    ((PaperLib.AlgebraicTopology.isGradedBijective_iff fπ).mp hπ k)

/-- If $(f_\pi, f_H)$ intertwines $(h^{(1)}, h^{(2)})$, $f_H$ is graded bijective
(`IsGradedBijective`), and both $h^{(1)}$ and $h^{(2)}$ satisfy `IsGradedBijectiveUpTo` up to
degree $n$, then $f_{\pi, k}$ is bijective for every $k \le n$. -/
theorem IsGradedHurewiczHom.bijective_domain_of_le {h₁ : ∀ k : ℕ, π₁ k →+ H₁ k}
    {h₂ : ∀ k : ℕ, π₂ k →+ H₂ k} {fπ : ∀ k : ℕ, π₁ k →+ π₂ k} {fH : ∀ k : ℕ, H₁ k →+ H₂ k}
    (hf : IsGradedHurewiczHom h₁ h₂ fπ fH) (hH : IsGradedBijective fH) {n k : ℕ}
    (hh₁ : IsGradedBijectiveUpTo h₁ n) (hh₂ : IsGradedBijectiveUpTo h₂ n) (hk : k ≤ n) :
    Function.Bijective (fπ k) :=
  (hf.bijective_iff_of_le hh₁ hh₂ hk).mp
    ((PaperLib.AlgebraicTopology.isGradedBijective_iff fH).mp hH k)

/-- Global bijectivity transfer: if $(f_\pi, f_H)$ intertwines $(h^{(1)}, h^{(2)})$ and both
$h^{(1)}$ and $h^{(2)}$ satisfy `IsGradedBijectiveUpTo` in every degree $n \in \mathbb{N}$, then
$f_\pi$ satisfies `IsGradedBijective` if and only if $f_H$ does. -/
theorem IsGradedHurewiczHom.isGradedBijective_iff {h₁ : ∀ k : ℕ, π₁ k →+ H₁ k}
    {h₂ : ∀ k : ℕ, π₂ k →+ H₂ k} {fπ : ∀ k : ℕ, π₁ k →+ π₂ k} {fH : ∀ k : ℕ, H₁ k →+ H₂ k}
    (hf : IsGradedHurewiczHom h₁ h₂ fπ fH)
    (hh₁ : ∀ n : ℕ, IsGradedBijectiveUpTo h₁ n) (hh₂ : ∀ n : ℕ, IsGradedBijectiveUpTo h₂ n) :
    IsGradedBijective fπ ↔ IsGradedBijective fH :=
  ⟨fun hπ ↦ (PaperLib.AlgebraicTopology.isGradedBijective_iff fH).mpr fun k ↦
      hf.bijective_codomain_of_le hπ (hh₁ k) (hh₂ k) (Nat.le_refl k),
   fun hH ↦ (PaperLib.AlgebraicTopology.isGradedBijective_iff fπ).mpr fun k ↦
      hf.bijective_domain_of_le hH (hh₁ k) (hh₂ k) (Nat.le_refl k)⟩

end GradedHurewiczIntertwining

section GradedHurewiczNegation

variable {π₁ H₁ π₂ H₂ : ℕ → Type*}
  [∀ k : ℕ, AddCommGroup (π₁ k)] [∀ k : ℕ, AddCommGroup (H₁ k)]
  [∀ k : ℕ, AddCommGroup (π₂ k)] [∀ k : ℕ, AddCommGroup (H₂ k)]

/-- Over graded additive commutative groups, degreewise negation $(-f_\pi, -f_H)$ preserves
`IsGradedHurewiczHom`. -/
theorem IsGradedHurewiczHom.neg {h₁ : ∀ k : ℕ, π₁ k →+ H₁ k} {h₂ : ∀ k : ℕ, π₂ k →+ H₂ k}
    {fπ : ∀ k : ℕ, π₁ k →+ π₂ k} {fH : ∀ k : ℕ, H₁ k →+ H₂ k}
    (hf : IsGradedHurewiczHom h₁ h₂ fπ fH) :
    IsGradedHurewiczHom h₁ h₂ (fun k ↦ -fπ k) (fun k ↦ -fH k) := by
  rw [isGradedHurewiczHom_iff_forall]
  intro k x
  simp only [AddMonoidHom.neg_apply, hf.apply_eq, map_neg]

end GradedHurewiczNegation

section ConcreteModelsAndWitnesses

open scoped Topology

/-- On the $(n - 1)$-connected integer Whitehead cover $W_n(\mathbb{Z})$, the Postnikov projection
$p^{(n)} : W_n(\mathbb{Z}) \to P_n(W_n(\mathbb{Z}))$ satisfies `IsGradedBijectiveUpTo` up to
threshold degree $n$. -/
theorem isGradedBijectiveUpTo_postnikovProj_whiteheadCover_int (n : ℕ) :
    IsGradedBijectiveUpTo (postnikovProj (WhiteheadCover (fun _ : ℕ ↦ ℤ) n) n) n :=
  isGradedBijectiveUpTo_postnikovProj (WhiteheadCover (fun _ : ℕ ↦ ℤ) n) n

/-- At stage $n$, the Postnikov $n$-truncation $P_n(W_n(\mathbb{Z}))$ of the integer Whitehead
cover satisfies `IsGradedConnected` at bound $n$. -/
theorem isGradedConnected_postnikovTrunc_whiteheadCover_int (n : ℕ) :
    IsGradedConnected (PostnikovTrunc (WhiteheadCover (fun _ : ℕ ↦ ℤ) n) n) n :=
  (isGradedBijectiveUpTo_postnikovProj_whiteheadCover_int n).isGradedConnected_codomain
    (isGradedConnected_whiteheadCover (fun _ : ℕ ↦ ℤ) n)

/-- In threshold degree $n$, the integer Whitehead cover $W_n(\mathbb{Z})_n$ is `Nontrivial`. -/
theorem nontrivial_whiteheadCover_int_self (n : ℕ) :
    Nontrivial (WhiteheadCover (fun _ : ℕ ↦ ℤ) n n) := by
  refine ⟨⟨whiteheadRetr (fun _ : ℕ ↦ ℤ) n n 1, 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg (whiteheadIncl (fun _ : ℕ ↦ ℤ) n n) h
  rw [whiteheadIncl_whiteheadRetr_self (fun _ : ℕ ↦ ℤ) n 1, map_zero] at h1
  exact Int.one_ne_zero h1

/-- In threshold degree $n$, the threshold truncated family $P_n(W_n(\mathbb{Z}))_n$ is
`Nontrivial`. -/
theorem nontrivial_postnikovTrunc_whiteheadCover_int_self (n : ℕ) :
    Nontrivial (PostnikovTrunc (WhiteheadCover (fun _ : ℕ ↦ ℤ) n) n n) :=
  (isGradedBijectiveUpTo_postnikovProj_whiteheadCover_int n).nontrivial_self_iff.mp
    (nontrivial_whiteheadCover_int_self n)

/-- Sharpness of the degree-$n$ graded-bijectivity threshold: on the $(n - 1)$-connected integer
Whitehead cover $W_n(\mathbb{Z})$, the Postnikov projection
$p^{(n)} : W_n(\mathbb{Z}) \to P_n(W_n(\mathbb{Z}))$ fails `IsGradedBijectiveUpTo` at degree
$n + 1$ because $W_n(\mathbb{Z})_{n+1} \cong \mathbb{Z}$ while $P_n(W_n(\mathbb{Z}))_{n+1}$
vanishes. -/
theorem not_isGradedBijectiveUpTo_postnikovProj_whiteheadCover_int_succ (n : ℕ) :
    ¬ IsGradedBijectiveUpTo (postnikovProj (WhiteheadCover (fun _ : ℕ ↦ ℤ) n) n) (n + 1) := by
  intro hIso
  have hbij := hIso.bijective_self
  have hx0 : whiteheadRetr (fun _ : ℕ ↦ ℤ) n (n + 1) (1 : ℤ) = 0 := by
    apply hbij.injective
    rw [map_zero, postnikovProj_def,
      CondTriv.proj_eq_zero_of_neg _ (Nat.not_succ_le_self n), AddMonoidHom.zero_apply]
  have h1 := congrArg (whiteheadIncl (fun _ : ℕ ↦ ℤ) n (n + 1)) hx0
  rw [whiteheadIncl_def, whiteheadRetr_def,
    CondTriv.incl_proj_of_pos ℤ (Nat.le_succ n) 1, map_zero] at h1
  exact Int.one_ne_zero h1

/-- The constant integer family $k \mapsto \mathbb{Z}$ does not satisfy `IsGradedConnected` at
$n + 1$ for any $n \in \mathbb{N}$. -/
theorem not_isGradedConnected_const_int_succ (n : ℕ) :
    ¬ IsGradedConnected (fun _ : ℕ ↦ ℤ) (n + 1) :=
  fun hH ↦ Int.one_ne_zero (hH.eq_zero_of_lt (Nat.zero_lt_succ n) (1 : ℤ))

/-- Necessity of bijectivity in connectivity transfer: the zero graded homomorphism
$0 : W_n(\mathbb{Z}) \to \underline{\mathbb{Z}}$ fails `IsGradedBijectiveUpTo` at every stage
$m \in \mathbb{N}$ even though its domain $W_n(\mathbb{Z})$ satisfies `IsGradedConnected` at
$n$ while its codomain $\underline{\mathbb{Z}}$ does not. -/
theorem not_isGradedBijectiveUpTo_zero_whiteheadCover_int (n m : ℕ) :
    ¬ IsGradedBijectiveUpTo
      (fun k : ℕ ↦ (0 : WhiteheadCover (fun _ : ℕ ↦ ℤ) n k →+ ℤ)) m := by
  intro hIso
  obtain ⟨_, hx⟩ := (hIso.bijective_of_le (Nat.zero_le m)).surjective (1 : ℤ)
  exact Int.one_ne_zero hx.symm

/-- The degreewise negation homomorphism $-\mathrm{id}_{\mathbb{Z}}$ on the constant integer graded
family $k \mapsto \mathbb{Z}$. -/
@[expose]
def negIntGradedHom : ∀ _ : ℕ, ℤ →+ ℤ :=
  fun _ ↦ -AddMonoidHom.id ℤ

/-- Definitional unfolding of `negIntGradedHom`. -/
lemma negIntGradedHom_def :
    negIntGradedHom = fun _ : ℕ ↦ -AddMonoidHom.id ℤ :=
  rfl

/-- Applying `negIntGradedHom` in any degree negates its integer argument. -/
@[simp, grind =]
lemma negIntGradedHom_apply (k : ℕ) (x : ℤ) :
    negIntGradedHom k x = -x :=
  rfl

/-- In every degree $k \in \mathbb{N}$, `negIntGradedHom` is distinct from `AddMonoidHom.id` on
$\mathbb{Z}$. -/
theorem negIntGradedHom_ne_id (k : ℕ) :
    negIntGradedHom k ≠ AddMonoidHom.id ℤ := by
  intro h
  have h1 := DFunLike.congr_fun h 1
  simp only [negIntGradedHom_apply, AddMonoidHom.id_apply] at h1
  omega

/-- The degreewise negation homomorphism `negIntGradedHom` is graded bijective
(`IsGradedBijective`). -/
theorem isGradedBijective_negIntGradedHom :
    IsGradedBijective negIntGradedHom :=
  (isGradedBijective_iff _).mpr fun _ ↦ ⟨fun _ _ hxy ↦ neg_inj.mp hxy, fun y ↦ ⟨-y, neg_neg y⟩⟩

/-- The zero graded homomorphism on the constant integer family $k \mapsto \mathbb{Z}$ is not
graded bijective (`IsGradedBijective`). -/
theorem not_isGradedBijective_zero_int :
    ¬ IsGradedBijective (fun _ : ℕ ↦ (0 : ℤ →+ ℤ)) := by
  intro h
  obtain ⟨_, hx⟩ := ((isGradedBijective_iff _).mp h 0).surjective (1 : ℤ)
  exact Int.one_ne_zero hx.symm

/-- On the Euclidean real line $\mathbb{R}$, the negation homeomorphism $x \mapsto -x$ defines a
continuous self-map distinct from `ContinuousMap.id`. -/
theorem negRealContinuousMap_ne_id :
    (_root_.Homeomorph.neg ℝ : C(ℝ, ℝ)) ≠ ContinuousMap.id ℝ := by
  intro h
  have h1 : (_root_.Homeomorph.neg ℝ : C(ℝ, ℝ)) 1 = ContinuousMap.id ℝ 1 :=
    DFunLike.congr_fun h 1
  have hneg : (-1 : ℝ) = 1 := h1
  have htwo : (2 : ℝ) = 0 := by
    rw [← one_add_one_eq_two, add_eq_zero_iff_neg_eq]
    exact hneg
  exact two_ne_zero htwo

/-- Concrete topological witness: the non-identity reflection homeomorphism $x \mapsto -x$ on the
nontrivial Euclidean space $(\mathbb{R}, 0)$ induces a graded bijective family
(`IsGradedBijective`) on `ReducedAbelianizedHomotopyGroup`. -/
theorem isGradedBijective_reducedAbelianizedHomotopyGroup_neg_real :
    IsGradedBijective
      (ReducedAbelianizedHomotopyGroup.map (_root_.Homeomorph.neg ℝ : C(ℝ, ℝ))
        (neg_zero : -(0 : ℝ) = 0)) :=
  Homeomorph.isGradedBijective_reducedAbelianizedHomotopyGroup (_root_.Homeomorph.neg ℝ) neg_zero

/-- In threshold degree $n$, negation on $W_n(\mathbb{Z})_n$ is distinct from `AddMonoidHom.id`. -/
theorem neg_id_whiteheadCover_int_ne_id (n : ℕ) :
    (-AddMonoidHom.id (WhiteheadCover (fun _ : ℕ ↦ ℤ) n n)) ≠
      AddMonoidHom.id (WhiteheadCover (fun _ : ℕ ↦ ℤ) n n) := by
  intro h
  have h1 := DFunLike.congr_fun h (whiteheadRetr (fun _ : ℕ ↦ ℤ) n n 1)
  rw [AddMonoidHom.neg_apply, AddMonoidHom.id_apply] at h1
  have h2 := congrArg (whiteheadIncl (fun _ : ℕ ↦ ℤ) n n) h1
  rw [map_neg, whiteheadIncl_whiteheadRetr_self (fun _ : ℕ ↦ ℤ) n 1] at h2
  omega

/-- Concrete non-identity intertwining witness: degreewise negation $(-\mathrm{id}, -\mathrm{id})$
intertwines the degree-$n$ Postnikov projection
$p^{(n)} : W_n(\mathbb{Z}) \to P_n(W_n(\mathbb{Z}))$ (`IsGradedHurewiczHom`). -/
theorem isGradedHurewiczHom_neg_postnikovProj_whiteheadCover_int (n : ℕ) :
    IsGradedHurewiczHom
      (postnikovProj (WhiteheadCover (fun _ : ℕ ↦ ℤ) n) n)
      (postnikovProj (WhiteheadCover (fun _ : ℕ ↦ ℤ) n) n)
      (fun k ↦ -AddMonoidHom.id (WhiteheadCover (fun _ : ℕ ↦ ℤ) n k))
      (fun k ↦ -AddMonoidHom.id (PostnikovTrunc (WhiteheadCover (fun _ : ℕ ↦ ℤ) n) n k)) :=
  (IsGradedHurewiczHom.id (postnikovProj (WhiteheadCover (fun _ : ℕ ↦ ℤ) n) n)).neg

/-- Non-tautology of `IsGradedHurewiczHom`: on the degree-$n$ Postnikov projection
$p^{(n)} : W_n(\mathbb{Z}) \to P_n(W_n(\mathbb{Z}))$, pairing the identity on $W_n(\mathbb{Z})$
with the zero homomorphism on $P_n(W_n(\mathbb{Z}))$ does not satisfy `IsGradedHurewiczHom`. -/
theorem not_isGradedHurewiczHom_id_zero_postnikovProj_whiteheadCover_int (n : ℕ) :
    ¬ IsGradedHurewiczHom
      (postnikovProj (WhiteheadCover (fun _ : ℕ ↦ ℤ) n) n)
      (postnikovProj (WhiteheadCover (fun _ : ℕ ↦ ℤ) n) n)
      (fun k ↦ AddMonoidHom.id (WhiteheadCover (fun _ : ℕ ↦ ℤ) n k))
      (fun _ ↦ 0) := by
  intro hf
  have h1 := hf.apply_eq n (whiteheadRetr (fun _ : ℕ ↦ ℤ) n n 1)
  rw [AddMonoidHom.zero_apply, AddMonoidHom.id_apply] at h1
  have h2 := congrArg (postnikovSection (WhiteheadCover (fun _ : ℕ ↦ ℤ) n) n n) h1.symm
  rw [map_zero, postnikovSection_postnikovProj_self] at h2
  have h3 := congrArg (whiteheadIncl (fun _ : ℕ ↦ ℤ) n n) h2
  rw [map_zero, whiteheadIncl_whiteheadRetr_self (fun _ : ℕ ↦ ℤ) n 1] at h3
  exact Int.one_ne_zero h3

end ConcreteModelsAndWitnesses

end PaperLib.AlgebraicTopology
