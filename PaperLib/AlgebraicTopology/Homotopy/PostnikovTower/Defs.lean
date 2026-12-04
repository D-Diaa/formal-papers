module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Topology.Homotopy.HomotopyGroup

import TauCeti.Topology.Homotopy.HomotopyGroup.TopologicalVectorSpace

/-!
# Graded Homotopy Connectivity, Bijectivity, Eilenberg–Mac Lane Groups, and Short Exactness

This module establishes the foundational algebraic definitions, topological bridges, and graded
homomorphism infrastructure for:
1. Graded vanishing below degree $n$ (`IsGradedConnected`) on $\mathbb{N}$-graded families of
   types equipped with zero elements (`Zero`), stagewise degree-bounded bijectivity up to degree $n$
   (`IsGradedBijectiveUpTo`) and degreewise bijectivity across all degrees (`IsGradedBijective`)
   for graded families of additive homomorphisms, and the canonical reduced abelianized homotopy
   groups (`ReducedAbelianizedHomotopyGroup`) of pointed topological spaces built on Mathlib's
   `HomotopyGroup.Pi`, `Abelianization`, and affine homotopy contractibility of real topological
   vector spaces (contrasted with unreduced $\pi_0(X, x_0)$ and `PathConnectedSpace`).
2. Graded Eilenberg–Mac Lane $K(G, n)$ group families (`IsEilenbergMacLaneGraded`), the canonical
   model `eilenbergMacLaneModel`, loop shift operators (`loopShift`, `iterLoopShift`), and additive
   cohomology representability (`IsRepresentableCohomology`).
3. Short exact sequences of additive homomorphisms (`IsShortExactAddHom`) built on Mathlib's
   `Function.Exact`.

## Main declarations

- `PaperLib.AlgebraicTopology.IsGradedConnected`,
  `PaperLib.AlgebraicTopology.IsGradedBijectiveUpTo`,
  `PaperLib.AlgebraicTopology.IsGradedBijectiveUpTo.addEquivOfLe`,
  `PaperLib.AlgebraicTopology.IsGradedBijectiveUpTo.addEquivSelf`: graded vanishing below degree
  $n$ on $\mathbb{N}$-graded families with zero elements, bijectivity of graded additive
  homomorphisms in all degrees $k \le n$, and induced degreewise additive equivalences.
- `PaperLib.AlgebraicTopology.IsGradedBijective`,
  `PaperLib.AlgebraicTopology.IsGradedBijective.addEquiv`:
  degreewise bijectivity of a graded family of additive homomorphisms
  $(f_k : \pi^X_k \to \pi^Y_k)_{k \in \mathbb{N}}$ and induced additive isomorphisms.
- `PaperLib.AlgebraicTopology.ReducedAbelianizedHomotopyGroup`,
  `PaperLib.AlgebraicTopology.reducedAbelianizedHomotopyGroupOneMulEquiv`,
  `PaperLib.AlgebraicTopology.reducedAbelianizedHomotopyGroupAddTwoMulEquiv`,
  `PaperLib.AlgebraicTopology.subsingleton_homotopyGroup_zero_iff_pathConnectedSpace`,
  `isGradedConnected_reducedAbelianizedHomotopyGroup_iff_of_simplyConnected`,
  `isGradedConnected_reducedAbelianizedHomotopyGroup_of_topologicalVectorSpace`:
  canonical reduced abelianized homotopy groups of a pointed topological space $(X, x_0)$ and
  bridges to `HomotopyGroup.Pi`, `PathConnectedSpace`, and real topological vector spaces.
- `PaperLib.AlgebraicTopology.IsEilenbergMacLaneGraded`,
  `PaperLib.AlgebraicTopology.eilenbergMacLaneModel`,
  `PaperLib.AlgebraicTopology.eilenbergMacLaneIota`,
  `PaperLib.AlgebraicTopology.eilenbergMacLaneRho`: purely algebraic graded Eilenberg–Mac Lane
  $K(G, n)$ group family characterization and canonical model.
- `PaperLib.AlgebraicTopology.loopShift`, `PaperLib.AlgebraicTopology.iterLoopShift`: single and
  iterated loop shifts of $\mathbb{N}$-graded families.
- `PaperLib.AlgebraicTopology.IsRepresentableCohomology`: additive Eilenberg–Mac Lane cohomology
  representability via mutually inverse evaluation and classification homomorphisms.
- `PaperLib.AlgebraicTopology.IsShortExactAddHom`: short exactness predicate for composable
  additive homomorphisms built on `Function.Exact`.
-/

public section

namespace PaperLib.AlgebraicTopology

section GradedConnectivity

variable {G : ℕ → Type*} [∀ k : ℕ, Zero (G k)]

variable (G) in
/-- For $n \in \mathbb{N}$, an $\mathbb{N}$-graded family of types equipped with zero elements
(`Zero`) $G = (G_k)_{k \in \mathbb{N}}$ is $(n - 1)$-connected in the graded algebraic sense if
for every degree $k < n$, every element $x \in G_k$ satisfies $x = 0$. Note that for topological
spaces this coincides with topological $(n - 1)$-connectedness only when $G$ faithfully records
$\pi_0$ and non-abelian $\pi_1$ across basepoints. -/
@[expose]
def IsGradedConnected (n : ℕ) : Prop :=
  ∀ k < n, ∀ x : G k, x = 0

variable (G) in
/-- Definitional characterization of `IsGradedConnected`: every element in degree $k < n$ is $0$. -/
@[grind =]
lemma isGradedConnected_iff (n : ℕ) :
    IsGradedConnected G n ↔ ∀ k < n, ∀ x : G k, x = 0 :=
  Iff.rfl

/-- Under `IsGradedConnected` at bound $n$, every element of $G_k$ for $k < n$ is equal to $0$. -/
lemma IsGradedConnected.eq_zero_of_lt {n k : ℕ}
    (hG : IsGradedConnected G n) (hk : k < n) (x : G k) : x = 0 :=
  hG k hk x

/-- Under `IsGradedConnected` at bound $n$, each graded component $G_k$ for $k < n$ is a
`Subsingleton`. -/
lemma IsGradedConnected.subsingleton_of_lt {n k : ℕ}
    (hG : IsGradedConnected G n) (hk : k < n) : Subsingleton (G k) :=
  ⟨fun x y ↦ by rw [hG.eq_zero_of_lt hk x, hG.eq_zero_of_lt hk y]⟩

variable (G) in
/-- An $\mathbb{N}$-graded family of types with zero elements $G$ satisfies `IsGradedConnected` at
bound $n$ if and only if $G_k$ is a `Subsingleton` for every $k < n$. -/
theorem isGradedConnected_iff_subsingleton (n : ℕ) :
    IsGradedConnected G n ↔ ∀ k < n, Subsingleton (G k) :=
  ⟨fun hG _ hk ↦ hG.subsingleton_of_lt hk,
   fun h _ hk x ↦ @Subsingleton.elim _ (h _ hk) x 0⟩

variable (G) in
/-- Every $\mathbb{N}$-graded family of types with zero elements is vacuously $(-1)$-connected
($n = 0$). -/
theorem isGradedConnected_zero : IsGradedConnected G 0 :=
  fun k hk ↦ False.elim (Nat.not_lt_zero k hk)

variable (G) in
/-- An $\mathbb{N}$-graded family of types with zero elements $G$ satisfies `IsGradedConnected` at
bound $n + 1$ if and only if it satisfies it at $n$ and every element of $G_n$ vanishes. -/
theorem isGradedConnected_succ_iff (n : ℕ) :
    IsGradedConnected G (n + 1) ↔ IsGradedConnected G n ∧ ∀ x : G n, x = 0 :=
  ⟨fun h ↦ ⟨fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)⟩,
   fun ⟨hlt, hn⟩ k hk ↦ by
     rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk' | rfl
     · exact hlt k hk'
     · exact hn⟩

/-- `IsGradedConnected` on $\mathbb{N}$-graded families of types with zero elements is downward
monotone in the bound $n$. -/
theorem IsGradedConnected.mono {m n : ℕ}
    (hmn : m ≤ n) (hG : IsGradedConnected G n) : IsGradedConnected G m :=
  fun k hk x ↦ hG k (Nat.lt_of_lt_of_le hk hmn) x

/-- Binary product closure of `IsGradedConnected`: for $\mathbb{N}$-graded families of types with
zero elements, if $G_1$ and $G_2$ satisfy `IsGradedConnected` at bound $n$, then
$k \mapsto G_1(k) \times G_2(k)$ does as well. -/
theorem IsGradedConnected.prod {G₂ : ℕ → Type*} [∀ k : ℕ, Zero (G₂ k)] {n : ℕ}
    (h₁ : IsGradedConnected G n) (h₂ : IsGradedConnected G₂ n) :
    IsGradedConnected (fun k ↦ G k × G₂ k) n :=
  fun k hk ⟨x₁, x₂⟩ ↦ Prod.ext (h₁ k hk x₁) (h₂ k hk x₂)

/-- Indexed product closure of `IsGradedConnected`: for $\mathbb{N}$-graded families of types with
zero elements, if each $F_i$ satisfies `IsGradedConnected` at bound $n$, then
$k \mapsto \prod_{i \in I} F_i(k)$ does as well. -/
theorem IsGradedConnected.pi {I : Type*} {F : I → ℕ → Type*}
    [∀ i k, Zero (F i k)] {n : ℕ}
    (h : ∀ i : I, IsGradedConnected (F i) n) :
    IsGradedConnected (fun k ↦ ∀ i : I, F i k) n :=
  fun k hk x ↦ funext fun i ↦ h i k hk (x i)

end GradedConnectivity

section GradedBijectiveUpTo

variable {π H : ℕ → Type*} [∀ k : ℕ, AddZeroClass (π k)] [∀ k : ℕ, AddZeroClass (H k)]

/-- If a graded additive homomorphism $h : \pi \to H$ is surjective in all degrees $k < n$ and
$\pi$ satisfies `IsGradedConnected` at bound $n$, then $H$ satisfies `IsGradedConnected` at $n$. -/
theorem IsGradedConnected.of_surjective {h : ∀ k : ℕ, π k →+ H k} {n : ℕ}
    (hsurj : ∀ k < n, Function.Surjective (h k)) (hπ : IsGradedConnected π n) :
    IsGradedConnected H n := by
  intro k hk y
  obtain ⟨x, rfl⟩ := hsurj k hk y
  rw [hπ k hk x, map_zero]

/-- If a graded additive homomorphism $h : \pi \to H$ is injective in all degrees $k < n$ and $H$
satisfies `IsGradedConnected` at bound $n$, then $\pi$ satisfies `IsGradedConnected` at $n$. -/
theorem IsGradedConnected.of_injective {h : ∀ k : ℕ, π k →+ H k} {n : ℕ}
    (hinj : ∀ k < n, Function.Injective (h k)) (hH : IsGradedConnected H n) :
    IsGradedConnected π n := by
  intro k hk x
  apply hinj k hk
  rw [map_zero]
  exact hH k hk (h k x)

/-- If a graded additive homomorphism $h : \pi \to H$ is bijective in all degrees $k < n$, then
$\pi$ satisfies `IsGradedConnected` at $n$ if and only if $H$ does. -/
theorem isGradedConnected_iff_of_bijective_lt {h : ∀ k : ℕ, π k →+ H k} {n : ℕ}
    (hbij : ∀ k < n, Function.Bijective (h k)) :
    IsGradedConnected π n ↔ IsGradedConnected H n :=
  ⟨IsGradedConnected.of_surjective fun _ hk ↦ (hbij _ hk).surjective,
   IsGradedConnected.of_injective fun _ hk ↦ (hbij _ hk).injective⟩

/-- Equivalence invariance of `IsGradedConnected` across a degreewise family of additive
equivalences $e_k : \pi_k \simeq H_k$. -/
theorem isGradedConnected_congr (e : ∀ k : ℕ, π k ≃+ H k) (n : ℕ) :
    IsGradedConnected π n ↔ IsGradedConnected H n :=
  isGradedConnected_iff_of_bijective_lt (h := fun k ↦ (e k).toAddMonoidHom)
    fun k _ ↦ (e k).bijective

/-- A graded family of additive homomorphisms $(h_k : \pi_k \to H_k)_{k \in \mathbb{N}}$ between
$\mathbb{N}$-graded families of additive zero types is graded bijective up to degree $n$ if $h_k$
is bijective (`Function.Bijective`) for every degree $k \le n$. -/
@[expose]
def IsGradedBijectiveUpTo (h : ∀ k : ℕ, π k →+ H k) (n : ℕ) : Prop :=
  ∀ k ≤ n, Function.Bijective (h k)

/-- Definitional characterization of `IsGradedBijectiveUpTo`: $h_k$ is bijective for every
$k \le n$. -/
@[grind =]
lemma isGradedBijectiveUpTo_iff (h : ∀ k : ℕ, π k →+ H k) (n : ℕ) :
    IsGradedBijectiveUpTo h n ↔ ∀ k ≤ n, Function.Bijective (h k) :=
  Iff.rfl

/-- At degree bound $n = 0$, `IsGradedBijectiveUpTo` holds for $h$ if and only if the degree-$0$
homomorphism $h_0$ is bijective. -/
@[grind =]
theorem isGradedBijectiveUpTo_zero_iff (h : ∀ k : ℕ, π k →+ H k) :
    IsGradedBijectiveUpTo h 0 ↔ Function.Bijective (h 0) :=
  ⟨fun hh ↦ hh 0 (Nat.le_refl 0), fun hh k hk ↦ by rw [Nat.le_zero.mp hk]; exact hh⟩

/-- `IsGradedBijectiveUpTo` holds at $n + 1$ if and only if it holds at $n$ and $h_{n+1}$ is
bijective. -/
theorem isGradedBijectiveUpTo_succ_iff (h : ∀ k : ℕ, π k →+ H k) (n : ℕ) :
    IsGradedBijectiveUpTo h (n + 1) ↔
      IsGradedBijectiveUpTo h n ∧ Function.Bijective (h (n + 1)) :=
  ⟨fun hh ↦ ⟨fun k hk ↦ hh k (Nat.le_succ_of_le hk), hh (n + 1) (Nat.le_refl _)⟩,
   fun ⟨hjn, hsucc⟩ k hk ↦ by
     rcases Nat.lt_or_eq_of_le hk with hlt | rfl
     · exact hjn k (Nat.le_of_lt_succ hlt)
     · exact hsucc⟩

/-- `IsGradedBijectiveUpTo` is downward monotone in the degree bound $n$. -/
theorem IsGradedBijectiveUpTo.mono {h : ∀ k : ℕ, π k →+ H k} {m n : ℕ}
    (hmn : m ≤ n) (hh : IsGradedBijectiveUpTo h n) : IsGradedBijectiveUpTo h m :=
  fun k hk ↦ hh k (Nat.le_trans hk hmn)

/-- Under `IsGradedBijectiveUpTo` at degree $n$, $h_k$ is bijective for every $k \le n$. -/
theorem IsGradedBijectiveUpTo.bijective_of_le {h : ∀ k : ℕ, π k →+ H k} {n k : ℕ}
    (hh : IsGradedBijectiveUpTo h n) (hk : k ≤ n) : Function.Bijective (h k) :=
  hh k hk

/-- Under `IsGradedBijectiveUpTo` at degree $n$, $h_k$ is bijective for every $k < n$. -/
theorem IsGradedBijectiveUpTo.bijective_of_lt {h : ∀ k : ℕ, π k →+ H k} {n k : ℕ}
    (hh : IsGradedBijectiveUpTo h n) (hk : k < n) : Function.Bijective (h k) :=
  hh k (Nat.le_of_lt hk)

/-- Under `IsGradedBijectiveUpTo` at degree $n$, the threshold homomorphism $h_n$ is bijective. -/
theorem IsGradedBijectiveUpTo.bijective_self {h : ∀ k : ℕ, π k →+ H k} {n : ℕ}
    (hh : IsGradedBijectiveUpTo h n) : Function.Bijective (h n) :=
  hh n (Nat.le_refl _)

variable (π) in
/-- The degreewise identity homomorphism on $\pi$ satisfies `IsGradedBijectiveUpTo` at every stage
$n \in \mathbb{N}$. -/
theorem IsGradedBijectiveUpTo.id (n : ℕ) :
    IsGradedBijectiveUpTo (fun k : ℕ ↦ AddMonoidHom.id (π k)) n :=
  fun _ _ ↦ Function.bijective_id

/-- Closure of `IsGradedBijectiveUpTo` under degreewise composition of graded additive
homomorphisms. -/
theorem IsGradedBijectiveUpTo.comp {K : ℕ → Type*} [∀ k : ℕ, AddZeroClass (K k)]
    {f : ∀ k : ℕ, π k →+ H k} {g : ∀ k : ℕ, H k →+ K k} {n : ℕ}
    (hg : IsGradedBijectiveUpTo g n) (hf : IsGradedBijectiveUpTo f n) :
    IsGradedBijectiveUpTo (fun k : ℕ ↦ (g k).comp (f k)) n :=
  fun k hk ↦ (hg k hk).comp (hf k hk)

/-- Under `IsGradedBijectiveUpTo` at degree $n$, each homomorphism $h_k$ for $k \le n$ induces a
canonical additive isomorphism $\pi_k \simeq H_k$. -/
@[expose]
noncomputable def IsGradedBijectiveUpTo.addEquivOfLe {h : ∀ k : ℕ, π k →+ H k} {n k : ℕ}
    (hh : IsGradedBijectiveUpTo h n) (hk : k ≤ n) : π k ≃+ H k :=
  AddEquiv.ofBijective (h k) (hh.bijective_of_le hk)

/-- Definitional unfolding of `IsGradedBijectiveUpTo.addEquivOfLe` via `AddEquiv.ofBijective`. -/
lemma IsGradedBijectiveUpTo.addEquivOfLe_def {h : ∀ k : ℕ, π k →+ H k} {n k : ℕ}
    (hh : IsGradedBijectiveUpTo h n) (hk : k ≤ n) :
    hh.addEquivOfLe hk = AddEquiv.ofBijective (h k) (hh.bijective_of_le hk) :=
  rfl

/-- Applying `IsGradedBijectiveUpTo.addEquivOfLe` evaluates the underlying homomorphism $h_k$. -/
@[simp, grind =]
lemma IsGradedBijectiveUpTo.addEquivOfLe_apply {h : ∀ k : ℕ, π k →+ H k} {n k : ℕ}
    (hh : IsGradedBijectiveUpTo h n) (hk : k ≤ n) (x : π k) :
    hh.addEquivOfLe hk x = h k x :=
  rfl

/-- Left-inverse cancellation for `IsGradedBijectiveUpTo.addEquivOfLe` and $h_k$. -/
@[simp, grind =]
lemma IsGradedBijectiveUpTo.addEquivOfLe_symm_apply_apply {h : ∀ k : ℕ, π k →+ H k} {n k : ℕ}
    (hh : IsGradedBijectiveUpTo h n) (hk : k ≤ n) (x : π k) :
    (hh.addEquivOfLe hk).symm (h k x) = x :=
  (hh.addEquivOfLe hk).symm_apply_apply x

/-- Right-inverse cancellation for $h_k$ and the inverse of
`IsGradedBijectiveUpTo.addEquivOfLe`. -/
@[simp, grind =]
lemma IsGradedBijectiveUpTo.apply_addEquivOfLe_symm_apply {h : ∀ k : ℕ, π k →+ H k} {n k : ℕ}
    (hh : IsGradedBijectiveUpTo h n) (hk : k ≤ n) (y : H k) :
    h k ((hh.addEquivOfLe hk).symm y) = y :=
  (hh.addEquivOfLe hk).apply_symm_apply y

/-- Under `IsGradedBijectiveUpTo` at degree $n$, the threshold homomorphism $h_n$ induces a
canonical additive isomorphism $\pi_n \simeq H_n$. -/
noncomputable abbrev IsGradedBijectiveUpTo.addEquivSelf {h : ∀ k : ℕ, π k →+ H k} {n : ℕ}
    (hh : IsGradedBijectiveUpTo h n) : π n ≃+ H n :=
  hh.addEquivOfLe (Nat.le_refl n)

/-- Applying `IsGradedBijectiveUpTo.addEquivSelf` evaluates the threshold homomorphism $h_n$. -/
lemma IsGradedBijectiveUpTo.addEquivSelf_apply {h : ∀ k : ℕ, π k →+ H k} {n : ℕ}
    (hh : IsGradedBijectiveUpTo h n) (x : π n) :
    hh.addEquivSelf x = h n x :=
  rfl

/-- Under `IsGradedBijectiveUpTo` at degree $n$, $\pi$ satisfies `IsGradedConnected` at bound $n$
if and only if $H$ does. -/
theorem IsGradedBijectiveUpTo.isGradedConnected_iff {h : ∀ k : ℕ, π k →+ H k} {n : ℕ}
    (hh : IsGradedBijectiveUpTo h n) :
    IsGradedConnected π n ↔ IsGradedConnected H n :=
  isGradedConnected_iff_of_bijective_lt fun _ hk ↦ hh.bijective_of_lt hk

end GradedBijectiveUpTo

section GradedBijective

variable {πX πY : ℕ → Type*} [∀ k : ℕ, AddZeroClass (πX k)] [∀ k : ℕ, AddZeroClass (πY k)]

/-- Given two $\mathbb{N}$-graded families of additive zero types $\pi^X$ and $\pi^Y$, a graded
family of additive homomorphisms $(f_k : \pi^X_k \to \pi^Y_k)_{k \in \mathbb{N}}$ is graded
bijective if $f_k$ is bijective (`Function.Bijective`) in every degree $k \in \mathbb{N}$. -/
@[expose]
def IsGradedBijective (f : ∀ k : ℕ, πX k →+ πY k) : Prop :=
  ∀ k : ℕ, Function.Bijective (f k)

/-- Definitional characterization of `IsGradedBijective`: $f_k$ is bijective in every degree. -/
@[grind =]
lemma isGradedBijective_iff (f : ∀ k : ℕ, πX k →+ πY k) :
    IsGradedBijective f ↔ ∀ k : ℕ, Function.Bijective (f k) :=
  Iff.rfl

/-- Every degree-$k$ component of a graded bijective family is injective. -/
lemma IsGradedBijective.injective {f : ∀ k : ℕ, πX k →+ πY k}
    (hf : IsGradedBijective f) (k : ℕ) : Function.Injective (f k) :=
  (hf k).injective

/-- Every degree-$k$ component of a graded bijective family is surjective. -/
lemma IsGradedBijective.surjective {f : ∀ k : ℕ, πX k →+ πY k}
    (hf : IsGradedBijective f) (k : ℕ) : Function.Surjective (f k) :=
  (hf k).surjective

/-- A graded bijective family $f$ induces a canonical additive isomorphism
$\pi^X_k \simeq \pi^Y_k$ (`AddEquiv`) in every degree $k \in \mathbb{N}$. -/
@[expose]
noncomputable def IsGradedBijective.addEquiv {f : ∀ k : ℕ, πX k →+ πY k}
    (hf : IsGradedBijective f) (k : ℕ) : πX k ≃+ πY k :=
  AddEquiv.ofBijective (f k) (hf k)

/-- Definitional unfolding of `IsGradedBijective.addEquiv` via `AddEquiv.ofBijective`. -/
lemma IsGradedBijective.addEquiv_def {f : ∀ k : ℕ, πX k →+ πY k}
    (hf : IsGradedBijective f) (k : ℕ) :
    hf.addEquiv k = AddEquiv.ofBijective (f k) (hf k) :=
  rfl

/-- Applying `IsGradedBijective.addEquiv` evaluates the underlying homomorphism $f_k$. -/
@[simp, grind =]
lemma IsGradedBijective.addEquiv_apply {f : ∀ k : ℕ, πX k →+ πY k}
    (hf : IsGradedBijective f) (k : ℕ) (x : πX k) :
    hf.addEquiv k x = f k x :=
  rfl

/-- Left-inverse cancellation for `IsGradedBijective.addEquiv` and $f_k$. -/
@[simp, grind =]
lemma IsGradedBijective.addEquiv_symm_apply_apply {f : ∀ k : ℕ, πX k →+ πY k}
    (hf : IsGradedBijective f) (k : ℕ) (x : πX k) :
    (hf.addEquiv k).symm (f k x) = x :=
  (hf.addEquiv k).symm_apply_apply x

/-- Right-inverse cancellation for $f_k$ and the inverse of `IsGradedBijective.addEquiv`. -/
@[simp, grind =]
lemma IsGradedBijective.apply_addEquiv_symm_apply {f : ∀ k : ℕ, πX k →+ πY k}
    (hf : IsGradedBijective f) (k : ℕ) (y : πY k) :
    f k ((hf.addEquiv k).symm y) = y :=
  (hf.addEquiv k).apply_symm_apply y

/-- The family of identity homomorphisms on an $\mathbb{N}$-graded family of additive zero types
is graded bijective. -/
theorem IsGradedBijective.id :
    IsGradedBijective (fun k : ℕ ↦ AddMonoidHom.id (πX k)) :=
  fun _ ↦ Function.bijective_id

/-- The degreewise inverse of a graded bijective family is graded bijective. -/
theorem IsGradedBijective.symm {f : ∀ k : ℕ, πX k →+ πY k} (hf : IsGradedBijective f) :
    IsGradedBijective (fun k : ℕ ↦ (hf.addEquiv k).symm.toAddMonoidHom) :=
  fun k ↦ (hf.addEquiv k).symm.bijective

/-- Every graded bijective family satisfies `IsGradedBijectiveUpTo` at every stage
$n \in \mathbb{N}$. -/
theorem IsGradedBijective.isGradedBijectiveUpTo {f : ∀ k : ℕ, πX k →+ πY k}
    (hf : IsGradedBijective f) (n : ℕ) : IsGradedBijectiveUpTo f n :=
  fun k _ ↦ hf k

/-- A graded family of additive homomorphisms $f$ is graded bijective if and only if $f$ satisfies
`IsGradedBijectiveUpTo` at every stage $n \in \mathbb{N}$. -/
theorem isGradedBijective_iff_forall_isGradedBijectiveUpTo (f : ∀ k : ℕ, πX k →+ πY k) :
    IsGradedBijective f ↔ ∀ n : ℕ, IsGradedBijectiveUpTo f n :=
  ⟨fun hf n ↦ hf.isGradedBijectiveUpTo n, fun h k ↦ h k k (Nat.le_refl k)⟩

/-- Every graded bijective family $f : \pi^X \to \pi^Y$ preserves and reflects
`IsGradedConnected` at every bound $n \in \mathbb{N}$. -/
theorem IsGradedBijective.isGradedConnected_iff {f : ∀ k : ℕ, πX k →+ πY k}
    (hf : IsGradedBijective f) (n : ℕ) :
    IsGradedConnected πX n ↔ IsGradedConnected πY n :=
  (hf.isGradedBijectiveUpTo n).isGradedConnected_iff

end GradedBijective

section ReducedAbelianizedHomotopyGroup

/- Explicit universe parameter `u` ensures that all degrees of
`ReducedAbelianizedHomotopyGroup X x₀` (`PUnit.{u + 1}`,
`Additive (Abelianization (π_ 1 X x₀))`, and `Additive (π_ (m + 2) X x₀)`)
inhabit the same universe `Type u` as `X : Type u`. -/
universe u

open scoped Topology

/-- The canonical $\mathbb{N}$-graded family of reduced abelianized homotopy groups of a pointed
topological space $(X, x_0)$: the trivial group `PUnit` in degree $0$ (by reduced convention, since
$\pi_0(X, x_0)$ is a pointed set without a canonical group structure), the additive abelianization
$\pi_1(X, x_0)^{\mathrm{ab}}$ in degree $1$, and the additive higher homotopy group
$\pi_{m+2}(X, x_0)$ (`HomotopyGroup.Pi`) in degrees $k = m + 2 \ge 2$. Note that degree $0$ is
reduced to `PUnit` regardless of whether $X$ is path-connected (`PathConnectedSpace`). -/
@[expose]
def ReducedAbelianizedHomotopyGroup (X : Type u) [TopologicalSpace X] (x₀ : X) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | 1 => Additive (Group.Abelianization (π_ 1 X x₀))
  | m + 2 => Additive (π_ (m + 2) X x₀)

/-- In degree $0$, `ReducedAbelianizedHomotopyGroup` is definitionally `PUnit`. -/
lemma reducedAbelianizedHomotopyGroup_zero (X : Type u) [TopologicalSpace X] (x₀ : X) :
    ReducedAbelianizedHomotopyGroup X x₀ 0 = PUnit.{u + 1} :=
  rfl

/-- In degree $1$, `ReducedAbelianizedHomotopyGroup` is definitionally the additive abelianization
of $\pi_1(X, x_0)$. -/
lemma reducedAbelianizedHomotopyGroup_one (X : Type u) [TopologicalSpace X] (x₀ : X) :
    ReducedAbelianizedHomotopyGroup X x₀ 1 = Additive (Group.Abelianization (π_ 1 X x₀)) :=
  rfl

/-- In degree $m + 2$, `ReducedAbelianizedHomotopyGroup` is definitionally the additive higher
homotopy group $\pi_{m+2}(X, x_0)$. -/
lemma reducedAbelianizedHomotopyGroup_add_two (X : Type u) [TopologicalSpace X] (x₀ : X) (m : ℕ) :
    ReducedAbelianizedHomotopyGroup X x₀ (m + 2) = Additive (π_ (m + 2) X x₀) :=
  rfl

/-- Canonical additive commutative group structure on `ReducedAbelianizedHomotopyGroup` in every
degree $k \in \mathbb{N}$, induced by `PUnit` in degree $0$, `Abelianization` of $\pi_1(X, x_0)$ in
degree $1$, and Eckmann–Hilton commutativity (`HomotopyGroup.commGroup`) of $\pi_{m+2}(X, x_0)$ in
degrees $m + 2 \ge 2$. -/
noncomputable instance instAddCommGroupReducedAbelianizedHomotopyGroup
    (X : Type u) [TopologicalSpace X] (x₀ : X) :
    ∀ k : ℕ, AddCommGroup (ReducedAbelianizedHomotopyGroup X x₀ k)
  | 0 => inferInstanceAs (AddCommGroup PUnit.{u + 1})
  | 1 => inferInstanceAs (AddCommGroup (Additive (Group.Abelianization (π_ 1 X x₀))))
  | m + 2 => inferInstanceAs (AddCommGroup (Additive (π_ (m + 2) X x₀)))

/-- In degree $0$, `ReducedAbelianizedHomotopyGroup` is a `Subsingleton`. -/
@[expose]
instance instSubsingletonReducedAbelianizedHomotopyGroupZero
    (X : Type u) [TopologicalSpace X] (x₀ : X) :
    Subsingleton (ReducedAbelianizedHomotopyGroup X x₀ 0) :=
  inferInstanceAs (Subsingleton PUnit.{u + 1})

/-- Canonical multiplicative group isomorphism identifying degree $1$ of
`ReducedAbelianizedHomotopyGroup` with Mathlib's `Abelianization` of $\pi_1(X, x_0)$. -/
@[expose]
noncomputable def reducedAbelianizedHomotopyGroupOneMulEquiv
    (X : Type u) [TopologicalSpace X] (x₀ : X) :
    Multiplicative (ReducedAbelianizedHomotopyGroup X x₀ 1) ≃*
      Group.Abelianization (π_ 1 X x₀) :=
  MulEquiv.refl (Group.Abelianization (π_ 1 X x₀))

/-- Definitional unfolding of `reducedAbelianizedHomotopyGroupOneMulEquiv` as `MulEquiv.refl`. -/
lemma reducedAbelianizedHomotopyGroupOneMulEquiv_def
    (X : Type u) [TopologicalSpace X] (x₀ : X) :
    reducedAbelianizedHomotopyGroupOneMulEquiv X x₀ =
      MulEquiv.refl (Group.Abelianization (π_ 1 X x₀)) :=
  rfl

/-- Forward evaluation of `reducedAbelianizedHomotopyGroupOneMulEquiv`. -/
@[simp, grind =]
lemma reducedAbelianizedHomotopyGroupOneMulEquiv_apply
    (X : Type u) [TopologicalSpace X] (x₀ : X)
    (g : Multiplicative (ReducedAbelianizedHomotopyGroup X x₀ 1)) :
    reducedAbelianizedHomotopyGroupOneMulEquiv X x₀ g = Multiplicative.toAdd g :=
  rfl

/-- Inverse evaluation of `reducedAbelianizedHomotopyGroupOneMulEquiv`. -/
@[simp, grind =]
lemma reducedAbelianizedHomotopyGroupOneMulEquiv_symm_apply
    (X : Type u) [TopologicalSpace X] (x₀ : X) (g : Group.Abelianization (π_ 1 X x₀)) :
    (reducedAbelianizedHomotopyGroupOneMulEquiv X x₀).symm g =
      Multiplicative.ofAdd (Additive.ofMul g) :=
  rfl

/-- Canonical multiplicative group isomorphism identifying degree $m + 2$ of
`ReducedAbelianizedHomotopyGroup` with Mathlib's higher homotopy group $\pi_{m+2}(X, x_0)$. -/
@[expose]
noncomputable def reducedAbelianizedHomotopyGroupAddTwoMulEquiv
    (X : Type u) [TopologicalSpace X] (x₀ : X) (m : ℕ) :
    Multiplicative (ReducedAbelianizedHomotopyGroup X x₀ (m + 2)) ≃* π_ (m + 2) X x₀ :=
  MulEquiv.refl (π_ (m + 2) X x₀)

/-- Definitional unfolding of `reducedAbelianizedHomotopyGroupAddTwoMulEquiv` as
`MulEquiv.refl`. -/
lemma reducedAbelianizedHomotopyGroupAddTwoMulEquiv_def
    (X : Type u) [TopologicalSpace X] (x₀ : X) (m : ℕ) :
    reducedAbelianizedHomotopyGroupAddTwoMulEquiv X x₀ m = MulEquiv.refl (π_ (m + 2) X x₀) :=
  rfl

/-- Forward evaluation of `reducedAbelianizedHomotopyGroupAddTwoMulEquiv`. -/
@[simp, grind =]
lemma reducedAbelianizedHomotopyGroupAddTwoMulEquiv_apply
    (X : Type u) [TopologicalSpace X] (x₀ : X) (m : ℕ)
    (g : Multiplicative (ReducedAbelianizedHomotopyGroup X x₀ (m + 2))) :
    reducedAbelianizedHomotopyGroupAddTwoMulEquiv X x₀ m g = Multiplicative.toAdd g :=
  rfl

/-- Inverse evaluation of `reducedAbelianizedHomotopyGroupAddTwoMulEquiv`. -/
@[simp, grind =]
lemma reducedAbelianizedHomotopyGroupAddTwoMulEquiv_symm_apply
    (X : Type u) [TopologicalSpace X] (x₀ : X) (m : ℕ) (g : π_ (m + 2) X x₀) :
    (reducedAbelianizedHomotopyGroupAddTwoMulEquiv X x₀ m).symm g =
      Multiplicative.ofAdd (Additive.ofMul g) :=
  rfl

/-- For any pointed topological space $(X, x_0)$, the zeroth homotopy set
$\pi_0(X, x_0)$ (`HomotopyGroup.Pi 0 X x₀`) is a `Subsingleton` if and only if $X$ is path
connected (`PathConnectedSpace`). -/
theorem subsingleton_homotopyGroup_zero_iff_pathConnectedSpace
    (X : Type u) [TopologicalSpace X] (x₀ : X) :
    Subsingleton (π_ 0 X x₀) ↔ PathConnectedSpace X := by
  rw [pathConnectedSpace_iff_zerothHomotopy]
  have hne : Nonempty (ZerothHomotopy X) :=
    Nonempty.map (HomotopyGroup.pi0EquivZerothHomotopy (x := x₀)) ⟨⟦GenLoop.const⟧⟩
  exact (HomotopyGroup.pi0EquivZerothHomotopy (x := x₀)).subsingleton_congr.trans
    ⟨fun h ↦ ⟨hne, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- For every pointed topological space $(X, x_0)$, `ReducedAbelianizedHomotopyGroup` satisfies
`IsGradedConnected` at bound $n = 1$ because its degree-$0$ component is reduced to `PUnit`
(independent of whether `PathConnectedSpace X` holds). -/
theorem isGradedConnected_reducedAbelianizedHomotopyGroup_one
    (X : Type u) [TopologicalSpace X] (x₀ : X) :
    IsGradedConnected (ReducedAbelianizedHomotopyGroup X x₀) 1 := by
  rw [isGradedConnected_iff_subsingleton]
  intro k hk
  rw [Nat.lt_one_iff.mp hk]
  infer_instance

/-- Separation witness for reduced degree-$0$ convention: on the discrete two-point space `Bool`,
`PathConnectedSpace Bool` (equivalently `Subsingleton (π_ 0 Bool false)`) fails, even though
`ReducedAbelianizedHomotopyGroup Bool false` satisfies `IsGradedConnected` at bound $1$. -/
theorem not_subsingleton_homotopyGroup_zero_bool_and_isGradedConnected_one :
    ¬ Subsingleton (π_ 0 Bool false) ∧
      IsGradedConnected (ReducedAbelianizedHomotopyGroup Bool false) 1 := by
  refine ⟨fun hsub ↦ ?_, isGradedConnected_reducedAbelianizedHomotopyGroup_one Bool false⟩
  have hpc : PathConnectedSpace Bool :=
    (subsingleton_homotopyGroup_zero_iff_pathConnectedSpace Bool false).mp hsub
  obtain ⟨γ⟩ := @PathConnectedSpace.joined Bool _ hpc false true
  have huniv : (γ ⁻¹' {false}) = Set.univ :=
    ((isClopen_discrete ({false} : Set Bool)).preimage γ.continuous).eq_univ ⟨0, γ.source⟩
  have h1 : (1 : unitInterval) ∈ γ ⁻¹' {false} := huniv ▸ Set.mem_univ 1
  exact Bool.false_ne_true (h1.symm.trans γ.target)

/-- If the homotopy groups $\pi_k(X, x_0)$ (`HomotopyGroup.Pi`) of a pointed topological space
$(X, x_0)$ are subsingletons for all $1 \le k < n$, then `ReducedAbelianizedHomotopyGroup`
satisfies `IsGradedConnected` at bound $n$. -/
theorem isGradedConnected_reducedAbelianizedHomotopyGroup_of_subsingleton
    {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ}
    (h : ∀ k : ℕ, 1 ≤ k → k < n → Subsingleton (π_ k X x₀)) :
    IsGradedConnected (ReducedAbelianizedHomotopyGroup X x₀) n := by
  rw [isGradedConnected_iff_subsingleton]
  intro k hk
  match k with
  | 0 => exact inferInstanceAs (Subsingleton PUnit.{u + 1})
  | 1 =>
    have : Subsingleton (π_ 1 X x₀) := h 1 (Nat.le_refl 1) hk
    have : Subsingleton (Group.Abelianization (π_ 1 X x₀)) :=
      QuotientGroup.mk_surjective.subsingleton
    exact Additive.ofMul.symm.injective.subsingleton
  | m + 2 =>
    have : Subsingleton (π_ (m + 2) X x₀) := h (m + 2) (by omega) hk
    exact Additive.ofMul.symm.injective.subsingleton

/-- If every homotopy set or group $\pi_k(X, x_0)$ (`HomotopyGroup.Pi`) vanishes for all $k < n$
and $1 \le n$, then $X$ is path-connected (`PathConnectedSpace`) and
`ReducedAbelianizedHomotopyGroup` satisfies `IsGradedConnected` at bound $n$. -/
theorem pathConnectedSpace_and_isGradedConnected_of_subsingleton
    {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ k : ℕ, k < n → Subsingleton (π_ k X x₀)) :
    PathConnectedSpace X ∧ IsGradedConnected (ReducedAbelianizedHomotopyGroup X x₀) n :=
  ⟨(subsingleton_homotopyGroup_zero_iff_pathConnectedSpace X x₀).mp (h 0 hn),
   isGradedConnected_reducedAbelianizedHomotopyGroup_of_subsingleton fun k _ hkn ↦ h k hkn⟩

/-- Conversely, if `ReducedAbelianizedHomotopyGroup` of $(X, x_0)$ satisfies `IsGradedConnected`
at bound $n$, then every higher homotopy group $\pi_{m+2}(X, x_0)$ with $m + 2 < n$ is a
`Subsingleton`. -/
theorem IsGradedConnected.subsingleton_homotopyGroup_add_two
    {X : Type u} [TopologicalSpace X] {x₀ : X} {n m : ℕ}
    (hconn : IsGradedConnected (ReducedAbelianizedHomotopyGroup X x₀) n) (hm : m + 2 < n) :
    Subsingleton (π_ (m + 2) X x₀) := by
  have : Subsingleton (ReducedAbelianizedHomotopyGroup X x₀ (m + 2)) :=
    hconn.subsingleton_of_lt hm
  exact (reducedAbelianizedHomotopyGroupAddTwoMulEquiv X x₀ m).symm.injective.subsingleton

/-- When $\pi_1(X, x_0)$ is trivial (`Subsingleton`), `ReducedAbelianizedHomotopyGroup` of
$(X, x_0)$ satisfies `IsGradedConnected` at bound $n$ if and only if $\pi_k(X, x_0)$ is a
`Subsingleton` for all $1 \le k < n$. -/
theorem isGradedConnected_reducedAbelianizedHomotopyGroup_iff_of_simplyConnected
    {X : Type u} [TopologicalSpace X] {x₀ : X} [h₁ : Subsingleton (π_ 1 X x₀)] (n : ℕ) :
    IsGradedConnected (ReducedAbelianizedHomotopyGroup X x₀) n ↔
      ∀ k : ℕ, 1 ≤ k → k < n → Subsingleton (π_ k X x₀) := by
  refine ⟨fun hconn k hk1 hkn ↦ ?_,
    isGradedConnected_reducedAbelianizedHomotopyGroup_of_subsingleton⟩
  match k with
  | 0 => exact False.elim (Nat.not_succ_le_zero 0 hk1)
  | 1 => exact h₁
  | m + 2 => exact hconn.subsingleton_homotopyGroup_add_two hkn

/-- For every real topological vector space $E$, `ReducedAbelianizedHomotopyGroup` satisfies
`IsGradedConnected` at every bound $n \in \mathbb{N}$ and basepoint $x_0 \in E$. -/
theorem isGradedConnected_reducedAbelianizedHomotopyGroup_of_topologicalVectorSpace
    (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (n : ℕ) (x₀ : E) :
    IsGradedConnected (ReducedAbelianizedHomotopyGroup E x₀) n :=
  isGradedConnected_reducedAbelianizedHomotopyGroup_of_subsingleton
    fun _ _ _ ↦ HomotopyGroup.subsingleton_of_topologicalVectorSpace

end ReducedAbelianizedHomotopyGroup

section EilenbergMacLaneAndRepresentability

/-- Let $G$ be an additive commutative group and $n \in \mathbb{N}$. A purely algebraic graded
family of additive commutative groups $\pi = (\pi_k)_{k \in \mathbb{N}}$ equipped with
homomorphisms $\iota : G \to \pi_n$ and $\rho : \pi_n \to G$ is a graded Eilenberg–Mac Lane
$K(G, n)$ group family if $\rho \circ \iota = \mathrm{id}_G$,
$\iota \circ \rho = \mathrm{id}_{\pi_n}$, and every element of $\pi_k$ is zero for $k \ne n$.
(This algebraic profile models the homotopy groups of a $K(G, n)$ space in the abelianized
graded setting, independent of point-set topology or non-abelian $\pi_1$.) -/
@[expose]
def IsEilenbergMacLaneGraded (G : Type*) [AddCommGroup G] (n : ℕ) (π : ℕ → Type*)
    [∀ k, AddCommGroup (π k)] (ι : G →+ π n) (ρ : π n →+ G) : Prop :=
  (ρ.comp ι = AddMonoidHom.id G ∧ ι.comp ρ = AddMonoidHom.id (π n)) ∧
    ∀ k ≠ n, ∀ x : π k, x = 0

variable {G : Type*} [AddCommGroup G] {n : ℕ} {π : ℕ → Type*} [∀ k, AddCommGroup (π k)]
  {ι : G →+ π n} {ρ : π n →+ G}

/-- Definitional characterization of `IsEilenbergMacLaneGraded`. -/
@[grind =]
lemma isEilenbergMacLaneGraded_iff :
    IsEilenbergMacLaneGraded G n π ι ρ ↔
      (ρ.comp ι = AddMonoidHom.id G ∧ ι.comp ρ = AddMonoidHom.id (π n)) ∧
        ∀ k ≠ n, ∀ x : π k, x = 0 :=
  Iff.rfl

/-- Elementwise characterization of `IsEilenbergMacLaneGraded`. -/
lemma isEilenbergMacLaneGraded_iff_forall :
    IsEilenbergMacLaneGraded G n π ι ρ ↔
      ((∀ g : G, ρ (ι g) = g) ∧ ∀ x : π n, ι (ρ x) = x) ∧
        ∀ k ≠ n, ∀ x : π k, x = 0 := by
  simp only [isEilenbergMacLaneGraded_iff, DFunLike.ext_iff, AddMonoidHom.comp_apply,
    AddMonoidHom.id_apply]

/-- Left-inverse homomorphism identity $\rho \circ \iota = \mathrm{id}_G$ for a graded
Eilenberg–Mac Lane $K(G, n)$ group family. -/
@[grind =]
lemma IsEilenbergMacLaneGraded.comp_iota (h : IsEilenbergMacLaneGraded G n π ι ρ) :
    ρ.comp ι = AddMonoidHom.id G :=
  h.1.1

/-- Right-inverse homomorphism identity $\iota \circ \rho = \mathrm{id}_{\pi_n}$ for a graded
Eilenberg–Mac Lane $K(G, n)$ group family. -/
@[grind =]
lemma IsEilenbergMacLaneGraded.iota_comp (h : IsEilenbergMacLaneGraded G n π ι ρ) :
    ι.comp ρ = AddMonoidHom.id (π n) :=
  h.1.2

/-- Pointwise left-inverse identity $\rho(\iota(g)) = g$ for a graded Eilenberg–Mac Lane $K(G, n)$
group family. -/
@[grind =]
lemma IsEilenbergMacLaneGraded.rho_iota (h : IsEilenbergMacLaneGraded G n π ι ρ) (g : G) :
    ρ (ι g) = g :=
  DFunLike.congr_fun h.comp_iota g

/-- Pointwise right-inverse identity $\iota(\rho(x)) = x$ for a graded Eilenberg–Mac Lane
$K(G, n)$ group family. -/
@[grind =]
lemma IsEilenbergMacLaneGraded.iota_rho (h : IsEilenbergMacLaneGraded G n π ι ρ) (x : π n) :
    ι (ρ x) = x :=
  DFunLike.congr_fun h.iota_comp x

/-- In a graded Eilenberg–Mac Lane $K(G, n)$ group family, every element of $\pi_k$ vanishes for
$k \ne n$. -/
lemma IsEilenbergMacLaneGraded.eq_zero_of_ne (h : IsEilenbergMacLaneGraded G n π ι ρ) {k : ℕ}
    (hk : k ≠ n) (x : π k) : x = 0 :=
  h.2 k hk x

/-- The canonical additive group isomorphism $G \simeq \pi_n$ induced by a graded
Eilenberg–Mac Lane $K(G, n)$ group family. -/
@[expose]
def IsEilenbergMacLaneGraded.degreeAddEquiv
    (h : IsEilenbergMacLaneGraded G n π ι ρ) : G ≃+ π n where
  toFun := ι
  invFun := ρ
  left_inv := h.rho_iota
  right_inv := h.iota_rho
  map_add' := ι.map_add

/-- Definitional unfolding of `IsEilenbergMacLaneGraded.degreeAddEquiv`. -/
lemma IsEilenbergMacLaneGraded.degreeAddEquiv_def
    (h : IsEilenbergMacLaneGraded G n π ι ρ) :
    h.degreeAddEquiv =
      { toFun := ι
        invFun := ρ
        left_inv := h.rho_iota
        right_inv := h.iota_rho
        map_add' := ι.map_add } :=
  rfl

/-- Forward evaluation of `IsEilenbergMacLaneGraded.degreeAddEquiv` gives $\iota$. -/
@[simp, grind =]
lemma IsEilenbergMacLaneGraded.degreeAddEquiv_apply
    (h : IsEilenbergMacLaneGraded G n π ι ρ) (g : G) :
    h.degreeAddEquiv g = ι g :=
  rfl

/-- Inverse evaluation of `IsEilenbergMacLaneGraded.degreeAddEquiv` gives $\rho$. -/
@[simp, grind =]
lemma IsEilenbergMacLaneGraded.degreeAddEquiv_symm_apply
    (h : IsEilenbergMacLaneGraded G n π ι ρ) (x : π n) :
    h.degreeAddEquiv.symm x = ρ x :=
  rfl

/-- In a graded Eilenberg–Mac Lane $K(G, n)$ group family, the structure map $\iota : G \to \pi_n$
is bijective. -/
theorem IsEilenbergMacLaneGraded.bijective_iota (h : IsEilenbergMacLaneGraded G n π ι ρ) :
    Function.Bijective ι :=
  h.degreeAddEquiv.bijective

/-- In a graded Eilenberg–Mac Lane $K(G, n)$ group family, the structure map $\rho : \pi_n \to G$
is bijective. -/
theorem IsEilenbergMacLaneGraded.bijective_rho (h : IsEilenbergMacLaneGraded G n π ι ρ) :
    Function.Bijective ρ :=
  h.degreeAddEquiv.symm.bijective

/-- In a graded Eilenberg–Mac Lane $K(G, n)$ group family, each group $\pi_k$ for $k \ne n$ is a
subsingleton. -/
theorem IsEilenbergMacLaneGraded.subsingleton_of_ne
    (h : IsEilenbergMacLaneGraded G n π ι ρ) {k : ℕ} (hk : k ≠ n) :
    Subsingleton (π k) :=
  ⟨fun x y ↦ by rw [h.eq_zero_of_ne hk x, h.eq_zero_of_ne hk y]⟩

/-- The canonical graded Eilenberg–Mac Lane $K(G, n)$ group family, defined in degree $k$ as the
additive group of functions from `PLift` of $k = n$ to $G$. -/
abbrev eilenbergMacLaneModel (G : Type*) (n k : ℕ) : Type _ :=
  PLift (k = n) → G

variable (G n) in
/-- The canonical inclusion homomorphism $\iota : G \to \pi_n$ on `eilenbergMacLaneModel` for
$(G, n)$, sending $g \in G$ to the constant function on `PLift` of $n = n$. -/
@[expose]
def eilenbergMacLaneIota : G →+ eilenbergMacLaneModel G n n where
  toFun g _ := g
  map_zero' := rfl
  map_add' _ _ := rfl

variable (G n) in
/-- Definitional unfolding of `eilenbergMacLaneIota`. -/
lemma eilenbergMacLaneIota_def :
    eilenbergMacLaneIota G n =
      { toFun := fun g _ ↦ g
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl } :=
  rfl

/-- Evaluating `eilenbergMacLaneIota` at any `PLift` witness of $n = n$ returns $g$. -/
@[simp, grind =]
lemma eilenbergMacLaneIota_apply (g : G) (h : PLift (n = n)) :
    eilenbergMacLaneIota G n g h = g :=
  rfl

variable (G n) in
/-- The canonical retraction homomorphism $\rho : \pi_n \to G$ on `eilenbergMacLaneModel` for
$(G, n)$, evaluating a family at the canonical reflexivity witness (`PLift.up`) for $n = n$. -/
@[expose]
def eilenbergMacLaneRho : eilenbergMacLaneModel G n n →+ G where
  toFun x := x (PLift.up rfl)
  map_zero' := rfl
  map_add' _ _ := rfl

variable (G n) in
/-- Definitional unfolding of `eilenbergMacLaneRho`. -/
lemma eilenbergMacLaneRho_def :
    eilenbergMacLaneRho G n =
      { toFun := fun x ↦ x (PLift.up rfl)
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl } :=
  rfl

/-- Evaluating `eilenbergMacLaneRho` evaluates its argument at `PLift.up rfl`. -/
@[simp, grind =]
lemma eilenbergMacLaneRho_apply (x : eilenbergMacLaneModel G n n) :
    eilenbergMacLaneRho G n x = x (PLift.up rfl) :=
  rfl

variable (G n) in
/-- For any additive commutative group $G$ and degree $n \in \mathbb{N}$, `eilenbergMacLaneModel`
for $(G, n)$ equipped with `eilenbergMacLaneIota` and `eilenbergMacLaneRho` is a graded
Eilenberg–Mac Lane $K(G, n)$ group family. -/
theorem isEilenbergMacLaneGraded_eilenbergMacLaneModel :
    IsEilenbergMacLaneGraded G n (eilenbergMacLaneModel G n)
      (eilenbergMacLaneIota G n) (eilenbergMacLaneRho G n) := by
  refine ⟨⟨?_, ?_⟩, fun k hk x ↦ ?_⟩
  · ext g
    rfl
  · refine AddMonoidHom.ext fun x ↦ funext fun ⟨h⟩ ↦ ?_
    cases h
    rfl
  · funext ⟨h⟩
    exact (hk h).elim

/-- The loop-shifted $\mathbb{N}$-graded family $(\Omega\pi)_k = \pi_{k+1}$. -/
abbrev loopShift (π : ℕ → Type*) (k : ℕ) : Type _ :=
  π (k + 1)

/-- The $d$-fold iterated loop-shifted $\mathbb{N}$-graded family $(\Omega^d\pi)_k = \pi_{k+d}$. -/
abbrev iterLoopShift (d : ℕ) (π : ℕ → Type*) (k : ℕ) : Type _ :=
  π (k + d)

/-- The $0$-fold iterated loop shift $\Omega^0\pi$ agrees with $\pi$ in every degree. -/
lemma iterLoopShift_zero (π : ℕ → Type*) (k : ℕ) :
    iterLoopShift 0 π k = π k :=
  rfl

/-- The $1$-fold iterated loop shift $\Omega^1\pi$ is definitionally $\Omega\pi$ (`loopShift`). -/
lemma iterLoopShift_one (π : ℕ → Type*) (k : ℕ) :
    iterLoopShift 1 π k = loopShift π k :=
  rfl

/-- Iterated loop shifts compose additively in the shift degree:
$(\Omega^{d_1}(\Omega^{d_2}\pi))_k = (\Omega^{d_1 + d_2}\pi)_k$. -/
lemma iterLoopShift_add (d₁ d₂ : ℕ) (π : ℕ → Type*) (k : ℕ) :
    iterLoopShift d₁ (iterLoopShift d₂ π) k = iterLoopShift (d₁ + d₂) π k :=
  congrArg π (Nat.add_assoc k d₁ d₂)

/-- Additive Eilenberg–Mac Lane cohomology representability: given additive types $\mathrm{Ho}$
(representing pointed homotopy classes $[X, K(G, n)]_*$ equipped with loop or H-group addition) and
$H$ (representing the cohomology group $H^n(X; G)$), the additive evaluation homomorphism
$\mathrm{ev} : \mathrm{Ho} \to H$ and additive classification homomorphism
$\mathrm{classify} : H \to \mathrm{Ho}$ are mutually inverse. -/
@[expose]
def IsRepresentableCohomology {Ho H : Type*} [AddZeroClass Ho] [AddZeroClass H]
    (ev : Ho →+ H) (classify : H →+ Ho) : Prop :=
  Function.LeftInverse classify ev ∧ Function.RightInverse classify ev

variable {Ho H : Type*} [AddZeroClass Ho] [AddZeroClass H]
  {ev : Ho →+ H} {classify : H →+ Ho}

/-- Definitional characterization of `IsRepresentableCohomology` as mutual inverse functions. -/
@[grind =]
lemma isRepresentableCohomology_iff :
    IsRepresentableCohomology ev classify ↔
      Function.LeftInverse classify ev ∧ Function.RightInverse classify ev :=
  Iff.rfl

/-- Characterization of `IsRepresentableCohomology` via `AddMonoidHom` composition:
$\mathrm{classify} \circ \mathrm{ev} = \mathrm{id}_{\mathrm{Ho}}$ and
$\mathrm{ev} \circ \mathrm{classify} = \mathrm{id}_H$ (`AddMonoidHom.id`). -/
theorem isRepresentableCohomology_iff_comp :
    IsRepresentableCohomology ev classify ↔
      classify.comp ev = AddMonoidHom.id Ho ∧ ev.comp classify = AddMonoidHom.id H := by
  simp only [isRepresentableCohomology_iff, Function.LeftInverse, Function.RightInverse,
    DFunLike.ext_iff, AddMonoidHom.comp_apply, AddMonoidHom.id_apply]

/-- Pointwise left-inverse identity $\mathrm{classify}(\mathrm{ev}(f)) = f$ under
`IsRepresentableCohomology`. -/
@[grind =]
lemma IsRepresentableCohomology.classify_ev (h : IsRepresentableCohomology ev classify)
    (f : Ho) : classify (ev f) = f :=
  h.1 f

/-- Pointwise right-inverse identity $\mathrm{ev}(\mathrm{classify}(c)) = c$ under
`IsRepresentableCohomology`. -/
@[grind =]
lemma IsRepresentableCohomology.ev_classify (h : IsRepresentableCohomology ev classify)
    (c : H) : ev (classify c) = c :=
  h.2 c

/-- For additive homomorphisms $\mathrm{ev} : \mathrm{Ho} \to H$ and
$\mathrm{classify} : H \to \mathrm{Ho}$ satisfying `IsRepresentableCohomology`, the composite
$\mathrm{classify} \circ \mathrm{ev}$ (`AddMonoidHom.comp`) equals `AddMonoidHom.id` on
$\mathrm{Ho}$. -/
@[grind =]
lemma IsRepresentableCohomology.comp_ev (h : IsRepresentableCohomology ev classify) :
    classify.comp ev = AddMonoidHom.id Ho :=
  AddMonoidHom.ext h.classify_ev

/-- For additive homomorphisms $\mathrm{ev} : \mathrm{Ho} \to H$ and
$\mathrm{classify} : H \to \mathrm{Ho}$ satisfying `IsRepresentableCohomology`, the composite
$\mathrm{ev} \circ \mathrm{classify}$ (`AddMonoidHom.comp`) equals `AddMonoidHom.id` on $H$. -/
@[grind =]
lemma IsRepresentableCohomology.ev_comp (h : IsRepresentableCohomology ev classify) :
    ev.comp classify = AddMonoidHom.id H :=
  AddMonoidHom.ext h.ev_classify

/-- For additive homomorphisms $(\mathrm{ev}, \mathrm{classify})$ satisfying
`IsRepresentableCohomology`, the evaluation homomorphism $\mathrm{ev}$ is bijective. -/
theorem IsRepresentableCohomology.bijective_ev (h : IsRepresentableCohomology ev classify) :
    Function.Bijective ev :=
  ⟨Function.LeftInverse.injective h.classify_ev, Function.RightInverse.surjective h.ev_classify⟩

/-- For additive homomorphisms $(\mathrm{ev}, \mathrm{classify})$ satisfying
`IsRepresentableCohomology`, the classification homomorphism $\mathrm{classify}$ is bijective. -/
theorem IsRepresentableCohomology.bijective_classify (h : IsRepresentableCohomology ev classify) :
    Function.Bijective classify :=
  ⟨Function.LeftInverse.injective h.ev_classify, Function.RightInverse.surjective h.classify_ev⟩

/-- Symmetry of `IsRepresentableCohomology`: if $(\mathrm{ev}, \mathrm{classify})$ satisfies
representability, then $(\mathrm{classify}, \mathrm{ev})$ does as well. -/
theorem IsRepresentableCohomology.symm (h : IsRepresentableCohomology ev classify) :
    IsRepresentableCohomology classify ev :=
  ⟨h.ev_classify, h.classify_ev⟩

/-- Every graded Eilenberg–Mac Lane $K(G, n)$ group family $(\pi, \iota, \rho)$ induces an additive
cohomology representation (`IsRepresentableCohomology`) for $(\rho, \iota)$ in degree $n$. -/
theorem IsEilenbergMacLaneGraded.isRepresentableCohomology
    (h : IsEilenbergMacLaneGraded G n π ι ρ) :
    IsRepresentableCohomology ρ ι :=
  ⟨h.iota_rho, h.rho_iota⟩

end EilenbergMacLaneAndRepresentability

section ShortExactAddHom

variable {A B C : Type*} [AddZeroClass A] [AddZeroClass B] [AddZeroClass C]

/-- A pair of composable additive homomorphisms $f : A \to B$ and $g : B \to C$ forms a short
exact sequence if $f$ is injective, $g$ is surjective, and $(f, g)$ is exact at $B$ in the sense of
`Function.Exact`. -/
@[expose]
def IsShortExactAddHom (f : A →+ B) (g : B →+ C) : Prop :=
  Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g

/-- Definitional characterization of `IsShortExactAddHom`. -/
@[grind =]
lemma isShortExactAddHom_iff (f : A →+ B) (g : B →+ C) :
    IsShortExactAddHom f g ↔
      Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g :=
  Iff.rfl

/-- In a short exact sequence `IsShortExactAddHom` for $(f, g)$, the left map $f$ is injective. -/
lemma IsShortExactAddHom.injective {f : A →+ B} {g : B →+ C}
    (h : IsShortExactAddHom f g) : Function.Injective f :=
  h.1

/-- In a short exact sequence `IsShortExactAddHom` for $(f, g)$, the right map $g$ is surjective. -/
lemma IsShortExactAddHom.surjective {f : A →+ B} {g : B →+ C}
    (h : IsShortExactAddHom f g) : Function.Surjective g :=
  h.2.1

/-- In a short exact sequence `IsShortExactAddHom` for $(f, g)$, the pair $(f, g)$ is exact at the
middle term. -/
lemma IsShortExactAddHom.exact {f : A →+ B} {g : B →+ C}
    (h : IsShortExactAddHom f g) : Function.Exact f g :=
  h.2.2

/-- Pointwise vanishing $g(f(a)) = 0$ in a short exact sequence `IsShortExactAddHom` for
$(f, g)$. -/
@[grind =]
lemma IsShortExactAddHom.apply_apply_eq_zero {f : A →+ B} {g : B →+ C}
    (h : IsShortExactAddHom f g) (a : A) : g (f a) = 0 :=
  h.exact.apply_apply_eq_zero a

/-- In a short exact sequence of additive homomorphisms $(f, g)$ satisfying `IsShortExactAddHom`,
the composite $g \circ f$ (`AddMonoidHom.comp`) is the zero homomorphism. -/
theorem IsShortExactAddHom.comp_eq_zero {f : A →+ B} {g : B →+ C}
    (h : IsShortExactAddHom f g) : g.comp f = 0 :=
  AddMonoidHom.ext h.apply_apply_eq_zero

/-- In a short exact sequence of additive homomorphisms $(f, g)$ satisfying `IsShortExactAddHom`,
the set-theoretic range (`Set.range`) of $f$ equals $\{b \in B \mid g(b) = 0\}$. -/
theorem IsShortExactAddHom.set_range_eq {f : A →+ B} {g : B →+ C}
    (h : IsShortExactAddHom f g) : Set.range f = {b : B | g b = 0} :=
  Set.ext fun b ↦ (h.exact b).symm

end ShortExactAddHom

section ShortExactAddGroup

variable {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C]

/-- For additive group homomorphisms $f : A \to B$ and $g : B \to C$ satisfying
`IsShortExactAddHom` for $(f, g)$, the additive range subgroup `AddMonoidHom.range` of $f$ equals
the kernel subgroup `AddMonoidHom.ker` of $g$. -/
theorem IsShortExactAddHom.range_eq_ker {f : A →+ B} {g : B →+ C}
    (h : IsShortExactAddHom f g) : f.range = g.ker :=
  h.exact.addMonoidHom_ker_eq.symm

/-- Over additive groups, `IsShortExactAddHom` holds for $f$ and $g$ if and only if $f$ is
injective, $g$ is surjective, and the `AddMonoidHom.range` of $f$ equals the `AddMonoidHom.ker` of
$g$ as additive subgroups of $B$. -/
theorem isShortExactAddHom_iff_range_eq_ker (f : A →+ B) (g : B →+ C) :
    IsShortExactAddHom f g ↔
      Function.Injective f ∧ Function.Surjective g ∧ f.range = g.ker := by
  rw [isShortExactAddHom_iff, AddMonoidHom.exact_iff, eq_comm]

end ShortExactAddGroup

end PaperLib.AlgebraicTopology
