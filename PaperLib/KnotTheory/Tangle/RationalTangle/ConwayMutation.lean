module

public import PaperLib.KnotTheory.Tangle.RationalTangle.Slope
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Algebraic Tangle Connectivity and Conway Mutation

Marked boundary points and fixed-point-free pairings on $2$-string tangles, rational slope pairing
$\varpi(\alpha)$, associative commutative horizontal and vertical tangle connectivity monoids,
algebraic $2$-tangle trees, Conway's mutation group $\Gamma_0 \cong (\mathbb{Z}/2\mathbb{Z})^2$,
its surjective quotient $D_8 \twoheadrightarrow \Gamma_0$, and invariance of connectivity and closed
link component counts under Conway mutation. All results are proved using standard Lean axioms.

## Main definitions

- `PaperLib.KnotTheory.TangleBoundaryPoint`, `PaperLib.KnotTheory.TanglePairing`,
  `PaperLib.KnotTheory.TanglePairing.partner`, `PaperLib.KnotTheory.TanglePairing.rot90`,
  `PaperLib.KnotTheory.TanglePairing.hsum`, `PaperLib.KnotTheory.TanglePairing.vsum`:
  cardinal boundary points and fixed-point-free boundary pairings with quarter-turn rotation and
  horizontal/vertical sum operations.
- `PaperLib.KnotTheory.slopePairing`:
  rational slope pairing $\varpi(\alpha) \in \{\mathsf{H}, \mathsf{V}, \mathsf{X}\}$ determined by
  the parities of $(N(\alpha), D(\alpha))$.
- `PaperLib.KnotTheory.TangleConnectivity`, `PaperLib.KnotTheory.TangleConnectivity.hsum`,
  `PaperLib.KnotTheory.TangleConnectivity.vsum`, `PaperLib.KnotTheory.TangleConnectivity.rot90`,
  `PaperLib.KnotTheory.TangleConnectivity.unionComponents`,
  `PaperLib.KnotTheory.TangleConnectivity.numeratorComponents`,
  `PaperLib.KnotTheory.TangleConnectivity.denominatorComponents`:
  tangle connectivity states $(s, \ell)$ with associative commutative sums and gluing/closure
  component counts.
- `PaperLib.KnotTheory.AlgebraicTangleTree`,
  `PaperLib.KnotTheory.AlgebraicTangleTree.connectivity`,
  `PaperLib.KnotTheory.AlgebraicTangleTree.gluingComponents`,
  `PaperLib.KnotTheory.AlgebraicTangleTree.numeratorComponents`,
  `PaperLib.KnotTheory.AlgebraicTangleTree.denominatorComponents`,
  `PaperLib.KnotTheory.AlgebraicTangleTree.mutate`,
  `PaperLib.KnotTheory.AlgebraicTangleTree.mutantGluingComponents`:
  inductive syntax of algebraic $2$-tangle trees, connectivity evaluation, and Conway mutation.
- `PaperLib.KnotTheory.ConwayMutation`, `PaperLib.KnotTheory.ConwayMutation.instCommGroup`,
  `PaperLib.KnotTheory.ConwayMutation.actBoundary`,
  `PaperLib.KnotTheory.dihedralToConwayMutation`:
  Conway's Klein four-group $\Gamma_0$, its boundary action, and the quotient
  $D_8 \twoheadrightarrow \Gamma_0$.

## Main results

- `PaperLib.KnotTheory.slopePairing_slopeNeg`, `PaperLib.KnotTheory.slopePairing_slopeInv`:
  behavior of the rational slope pairing under projective slope negation and inversion.
- `PaperLib.KnotTheory.TangleConnectivity.hsum_comm`,
  `PaperLib.KnotTheory.TangleConnectivity.hsum_assoc`,
  `PaperLib.KnotTheory.TangleConnectivity.vsum_comm`,
  `PaperLib.KnotTheory.TangleConnectivity.vsum_assoc`,
  `PaperLib.KnotTheory.TangleConnectivity.rot90_vsum`,
  `PaperLib.KnotTheory.TangleConnectivity.rot90_hsum`:
  commutativity, associativity, and quarter-turn intertwining of horizontal and vertical
  connectivity sums.
- `PaperLib.KnotTheory.ConwayMutation.actBoundary_partner`:
  every Conway mutation commutes with every boundary pairing involution.
- `PaperLib.KnotTheory.AlgebraicTangleTree.connectivity_mutate`,
  `PaperLib.KnotTheory.AlgebraicTangleTree.mutantGluingComponents_eq`,
  `PaperLib.KnotTheory.AlgebraicTangleTree.numeratorComponents_mutate`,
  `PaperLib.KnotTheory.AlgebraicTangleTree.denominatorComponents_mutate`:
  invariance of algebraic tangle connectivity and closed-link component counts under Conway
  mutation.
- `PaperLib.KnotTheory.dihedralToConwayMutation_r_one`,
  `PaperLib.KnotTheory.dihedralToConwayMutation_sr_zero`,
  `PaperLib.KnotTheory.dihedralToConwayMutation_surjective`:
  generator images and surjectivity of $D_8 \twoheadrightarrow \Gamma_0$.

## References

- J. H. Conway, *An enumeration of knots and links, and some of their algebraic properties*,
  in *Computational Problems in Abstract Algebra*, Pergamon Press, 1970, pp. 329–358.
  DOI: 10.1016/b978-0-08-012975-4.50034-5.
- L. H. Kauffman and S. Lambropoulou, *On the classification of rational tangles*,
  Adv. in Appl. Math. **33** (2004), no. 2, 199–237.
  DOI: 10.1016/j.aam.2003.06.002.
- W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics, vol. 175,
  Springer-Verlag, New York, 1997.
  ISBN: 0-387-98254-X. DOI: 10.1007/978-1-4612-0691-0.

## Tags

knot theory, rational tangle, algebraic tangle, tangle connectivity, Conway mutation,
dihedral group, Klein four-group
-/

public section

namespace PaperLib.KnotTheory

section AlgebraicTangles

/-- Marked cardinal boundary points $\{\mathrm{NW}, \mathrm{NE}, \mathrm{SE}, \mathrm{SW}\}$ of a
$2$-string tangle in the three-ball. -/
inductive TangleBoundaryPoint : Type | nw | ne | se | sw deriving DecidableEq, Repr

namespace TangleBoundaryPoint
/-- Canonical basepoint `TangleBoundaryPoint.nw`. -/
instance instInhabited : Inhabited TangleBoundaryPoint := ⟨.nw⟩

/-- `TangleBoundaryPoint` has distinct boundary points. -/
instance instNontrivial : Nontrivial TangleBoundaryPoint := ⟨⟨.nw, .ne, by decide⟩⟩

/-- Finite enumeration of `TangleBoundaryPoint`. -/
instance instFintype : Fintype TangleBoundaryPoint :=
  ⟨{.nw, .ne, .se, .sw}, fun p ↦ by cases p <;> simp⟩

@[simp, grind =] lemma card : Fintype.card TangleBoundaryPoint = 4 := rfl
end TangleBoundaryPoint

/-- Fixed-point-free boundary pairings `horiz` ($\mathsf{H}$), `vert` ($\mathsf{V}$), and `cross`
($\mathsf{X}$). -/
inductive TanglePairing : Type | horiz | vert | cross deriving DecidableEq, Repr

namespace TanglePairing
/-- Canonical basepoint `TanglePairing.vert`. -/
instance instInhabited : Inhabited TanglePairing := ⟨.vert⟩

/-- `TanglePairing` has three distinct pairings. -/
instance instNontrivial : Nontrivial TanglePairing := ⟨⟨.horiz, .vert, by decide⟩⟩

/-- Finite enumeration of `TanglePairing`. -/
instance instFintype : Fintype TanglePairing :=
  ⟨{.horiz, .vert, .cross}, fun s ↦ by cases s <;> simp⟩

@[simp, grind =] lemma card : Fintype.card TanglePairing = 3 := rfl

/-- Fixed-point-free boundary involution on `TangleBoundaryPoint` induced by a `TanglePairing`. -/
@[expose] def partner : TanglePairing → TangleBoundaryPoint → TangleBoundaryPoint
  | .horiz, .nw => .ne | .horiz, .ne => .nw | .horiz, .sw => .se | .horiz, .se => .sw
  | .vert, .nw => .sw | .vert, .sw => .nw | .vert, .ne => .se | .vert, .se => .ne
  | .cross, .nw => .se | .cross, .se => .nw | .cross, .ne => .sw | .cross, .sw => .ne

/-- Each boundary pairing acts as an involution on `TangleBoundaryPoint`. -/
@[simp, grind =] theorem partner_partner (s : TanglePairing) (p : TangleBoundaryPoint) :
    s.partner (s.partner p) = p := by cases s <;> cases p <;> rfl

/-- Each boundary pairing is fixed-point-free on `TangleBoundaryPoint`. -/
theorem partner_ne_self (s : TanglePairing) (p : TangleBoundaryPoint) : s.partner p ≠ p := by
  cases s <;> cases p <;> decide

/-- Quarter-turn swap $\mathsf{H} \leftrightarrow \mathsf{V}$ fixing $\mathsf{X}$. -/
@[expose] def rot90 : TanglePairing → TanglePairing
  | .horiz => .vert | .vert => .horiz | .cross => .cross

@[simp, grind =] lemma rot90_horiz : horiz.rot90 = .vert := rfl

@[simp, grind =] lemma rot90_vert : vert.rot90 = .horiz := rfl

@[simp, grind =] lemma rot90_cross : cross.rot90 = .cross := rfl

@[simp, grind =] lemma rot90_rot90 (s : TanglePairing) : s.rot90.rot90 = s := by cases s <;> rfl

/-- Horizontal sum $+_{\mathsf{h}}$ on boundary pairings. -/
@[expose] def hsum : TanglePairing → TanglePairing → TanglePairing
  | .vert, _ | _, .vert => .vert | .horiz, .horiz | .cross, .cross => .horiz
  | .horiz, .cross | .cross, .horiz => .cross

/-- Vertical sum $+_{\mathsf{v}}$ on boundary pairings, conjugate to `hsum` by `rot90`. -/
@[expose] def vsum : TanglePairing → TanglePairing → TanglePairing
  | .horiz, _ | _, .horiz => .horiz | .vert, .vert | .cross, .cross => .vert
  | .vert, .cross | .cross, .vert => .cross

/-- Quarter-turn rotation intertwines vertical sum with horizontal sum on boundary pairings. -/
@[simp, grind =] lemma rot90_vsum (s₁ s₂ : TanglePairing) :
    (s₁.vsum s₂).rot90 = s₁.rot90.hsum s₂.rot90 := by cases s₁ <;> cases s₂ <;> rfl

/-- Quarter-turn rotation intertwines horizontal sum with vertical sum on boundary pairings. -/
@[simp, grind =] lemma rot90_hsum (s₁ s₂ : TanglePairing) :
    (s₁.hsum s₂).rot90 = s₁.rot90.vsum s₂.rot90 := by cases s₁ <;> cases s₂ <;> rfl
end TanglePairing

/-- Rational slope pairing $\varpi(\alpha) \in \{\mathsf{H}, \mathsf{V}, \mathsf{X}\}$ determined
by the parities of $N(\alpha)$ and $D(\alpha)$. -/
@[expose] def slopePairing (α : WithTop ℚ) : TanglePairing :=
  if slopeNum α % 2 == 0 then .horiz else if slopeDen α % 2 == 1 then .cross else .vert

lemma slopePairing_def (α : WithTop ℚ) : slopePairing α =
    if slopeNum α % 2 == 0 then .horiz else if slopeDen α % 2 == 1 then .cross else .vert := rfl

@[simp, grind =] lemma slopePairing_top : slopePairing ⊤ = .vert := rfl

@[simp, grind =] lemma slopePairing_zero : slopePairing 0 = .horiz := rfl

@[simp, grind =] lemma slopePairing_one : slopePairing 1 = .cross := rfl

/-- Projective slope negation preserves $\varpi(-\alpha) = \varpi(\alpha)$. -/
@[simp, grind =] theorem slopePairing_slopeNeg (α : WithTop ℚ) :
    slopePairing (slopeNeg α) = slopePairing α := by
  induction α using WithTop.recTopCoe with
  | top => rfl
  | coe q =>
    simp only [slopePairing_def, slopeNeg_coe, slopeNum_coe, slopeDen_coe, Rat.neg_num,
      Rat.neg_den, beq_iff_eq]
    split_ifs <;> first | rfl | omega

/-- Projective slope inversion conjugates $\varpi$ by quarter-turn rotation. -/
@[simp, grind =] theorem slopePairing_slopeInv (α : WithTop ℚ) :
    slopePairing (slopeInv α) = (slopePairing α).rot90 := by
  induction α using WithTop.recTopCoe with
  | top => rfl
  | coe q =>
    by_cases hq : q = 0
    · subst hq; change slopePairing (slopeInv 0) = (slopePairing 0).rot90; rfl
    · have hnum : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
      have hsign : q.num.sign = 1 ∨ q.num.sign = -1 :=
        ((lt_or_gt_of_ne hnum).imp Int.sign_eq_neg_one_of_neg Int.sign_eq_one_of_pos).symm
      have hnot2 : ¬ (q.num % 2 = 0 ∧ q.den % 2 = 0) := fun ⟨_hp2, _hd2⟩ ↦ by
        have h2 : 2 ∣ q.num.natAbs.gcd q.den := Nat.dvd_gcd (by omega) (by omega)
        rw [q.reduced] at h2; omega
      simp only [slopeInv_coe_of_ne_zero hq, slopePairing_def, slopeNum_coe, slopeDen_coe,
        Rat.num_inv, Rat.den_inv, hnum, ↓reduceIte, beq_iff_eq]
      have heven : q.num.sign * (q.den : ℤ) % 2 = 0 ↔ q.den % 2 = 0 := by
        rcases hsign with hs | hs <;> rw [hs] <;> omega
      have hodd : q.num.natAbs % 2 = 1 ↔ q.num % 2 ≠ 0 := by omega
      rw [if_congr heven rfl rfl]; split_ifs <;> simp_all

/-- Tangle connectivity state $(s, \ell)$ recording a boundary pairing and internal loop count. -/
@[ext] structure TangleConnectivity where
  /-- Induced fixed-point-free boundary pairing. -/
  pairing : TanglePairing
  /-- Number of closed circle components strictly inside the three-ball. -/
  internalLoops : ℕ
  deriving DecidableEq, Repr

namespace TangleConnectivity
/-- Default connectivity state `(vert, 0)`. -/
instance instInhabited : Inhabited TangleConnectivity := ⟨⟨.vert, 0⟩⟩

/-- `TangleConnectivity` is nontrivial. -/
instance instNontrivial : Nontrivial TangleConnectivity :=
  ⟨⟨⟨.horiz, 0⟩, ⟨.vert, 0⟩, by decide⟩⟩

/-- Horizontal sum $+_{\mathsf{h}}$ on connectivity states. -/
@[expose, simps] def hsum (c₁ c₂ : TangleConnectivity) : TangleConnectivity :=
  ⟨c₁.pairing.hsum c₂.pairing, c₁.internalLoops + c₂.internalLoops +
    if c₁.pairing == .vert && c₂.pairing == .vert then 1 else 0⟩

/-- Vertical sum $+_{\mathsf{v}}$ on connectivity states. -/
@[expose, simps] def vsum (c₁ c₂ : TangleConnectivity) : TangleConnectivity :=
  ⟨c₁.pairing.vsum c₂.pairing, c₁.internalLoops + c₂.internalLoops +
    if c₁.pairing == .horiz && c₂.pairing == .horiz then 1 else 0⟩

/-- Quarter-turn rotation on connectivity states. -/
@[expose, simps] def rot90 (c : TangleConnectivity) : TangleConnectivity :=
  ⟨c.pairing.rot90, c.internalLoops⟩

@[simp, grind =] lemma rot90_rot90 (c : TangleConnectivity) : c.rot90.rot90 = c := by ext <;> simp

/-- Closed-link component count produced by gluing two connectivity states along $\mathcal{B}$. -/
@[expose] def unionComponents (c₁ c₂ : TangleConnectivity) : ℕ :=
  c₁.internalLoops + c₂.internalLoops + if c₁.pairing == c₂.pairing then 2 else 1

lemma unionComponents_def (c₁ c₂ : TangleConnectivity) : c₁.unionComponents c₂ =
    c₁.internalLoops + c₂.internalLoops + if c₁.pairing == c₂.pairing then 2 else 1 := rfl

/-- Numerator-closure component count, specializing `unionComponents` to $(\mathsf{H}, 0)$. -/
@[expose] def numeratorComponents (c : TangleConnectivity) : ℕ := c.unionComponents ⟨.horiz, 0⟩

lemma numeratorComponents_def (c : TangleConnectivity) :
    c.numeratorComponents = c.unionComponents ⟨.horiz, 0⟩ := rfl

@[simp, grind =] lemma numeratorComponents_apply (c : TangleConnectivity) :
    c.numeratorComponents = c.internalLoops + if c.pairing == .horiz then 2 else 1 := by
  simp [numeratorComponents_def, unionComponents_def]

/-- Denominator-closure component count, specializing `unionComponents` to $(\mathsf{V}, 0)$. -/
@[expose] def denominatorComponents (c : TangleConnectivity) : ℕ := c.unionComponents ⟨.vert, 0⟩

lemma denominatorComponents_def (c : TangleConnectivity) :
    c.denominatorComponents = c.unionComponents ⟨.vert, 0⟩ := rfl

@[simp, grind =] lemma denominatorComponents_apply (c : TangleConnectivity) :
    c.denominatorComponents = c.internalLoops + if c.pairing == .vert then 2 else 1 := by
  simp [denominatorComponents_def, unionComponents_def]

/-- Commutativity of horizontal sum $+_{\mathsf{h}}$ on connectivity states. -/
theorem hsum_comm (c₁ c₂ : TangleConnectivity) : c₁.hsum c₂ = c₂.hsum c₁ := by
  rcases c₁ with ⟨s₁, l₁⟩; rcases c₂ with ⟨s₂, l₂⟩
  cases s₁ <;> cases s₂ <;> simp [hsum, TanglePairing.hsum, Nat.add_comm]

/-- Associativity of horizontal sum $+_{\mathsf{h}}$ on connectivity states. -/
@[simp, grind =] theorem hsum_assoc (c₁ c₂ c₃ : TangleConnectivity) :
    (c₁.hsum c₂).hsum c₃ = c₁.hsum (c₂.hsum c₃) := by
  rcases c₁ with ⟨s₁, l₁⟩; rcases c₂ with ⟨s₂, l₂⟩; rcases c₃ with ⟨s₃, l₃⟩
  cases s₁ <;> cases s₂ <;> cases s₃ <;> simp [hsum, TanglePairing.hsum] <;> omega

/-- Quarter-turn rotation intertwines vertical sum with horizontal sum. -/
@[simp, grind =] theorem rot90_vsum (c₁ c₂ : TangleConnectivity) :
    (c₁.vsum c₂).rot90 = c₁.rot90.hsum c₂.rot90 := by
  rcases c₁ with ⟨s₁, l₁⟩; rcases c₂ with ⟨s₂, l₂⟩; cases s₁ <;> cases s₂ <;> rfl

/-- Quarter-turn rotation intertwines horizontal sum with vertical sum. -/
@[simp, grind =] theorem rot90_hsum (c₁ c₂ : TangleConnectivity) :
    (c₁.hsum c₂).rot90 = c₁.rot90.vsum c₂.rot90 := by
  rcases c₁ with ⟨s₁, l₁⟩; rcases c₂ with ⟨s₂, l₂⟩; cases s₁ <;> cases s₂ <;> rfl

/-- Commutativity of vertical sum $+_{\mathsf{v}}$ on connectivity states. -/
theorem vsum_comm (c₁ c₂ : TangleConnectivity) : c₁.vsum c₂ = c₂.vsum c₁ := by
  rw [← rot90_rot90 (c₁.vsum c₂), rot90_vsum, hsum_comm, ← rot90_vsum, rot90_rot90]

/-- Associativity of vertical sum $+_{\mathsf{v}}$ on connectivity states. -/
@[simp, grind =] theorem vsum_assoc (c₁ c₂ c₃ : TangleConnectivity) :
    (c₁.vsum c₂).vsum c₃ = c₁.vsum (c₂.vsum c₃) := by
  rw [← rot90_rot90 ((c₁.vsum c₂).vsum c₃), rot90_vsum, rot90_vsum, hsum_assoc,
    ← rot90_vsum, ← rot90_vsum, rot90_rot90]
end TangleConnectivity

/-- Inductive syntax of algebraic $2$-tangle trees. -/
inductive AlgebraicTangleTree : Type
  | rational (α : WithTop ℚ) | hsum (T₁ T₂ : AlgebraicTangleTree)
  | vsum (T₁ T₂ : AlgebraicTangleTree) | mirror (T : AlgebraicTangleTree)
  | diagRefl (T : AlgebraicTangleTree) | flipH (T : AlgebraicTangleTree)
  | flipV (T : AlgebraicTangleTree)
  deriving DecidableEq

namespace AlgebraicTangleTree
/-- Default algebraic tangle tree `rational ⊤`. -/
instance instInhabited : Inhabited AlgebraicTangleTree := ⟨.rational ⊤⟩

/-- `AlgebraicTangleTree` is nontrivial. -/
instance instNontrivial : Nontrivial AlgebraicTangleTree :=
  ⟨⟨.rational 0, .rational ⊤, by decide⟩⟩

/-- Connectivity state $(s, \ell)$ of an algebraic $2$-tangle tree. -/
@[expose] def connectivity : AlgebraicTangleTree → TangleConnectivity
  | .rational α => ⟨slopePairing α, 0⟩ | .hsum T₁ T₂ => T₁.connectivity.hsum T₂.connectivity
  | .vsum T₁ T₂ => T₁.connectivity.vsum T₂.connectivity
  | .mirror T | .flipH T | .flipV T => T.connectivity | .diagRefl T => T.connectivity.rot90

@[simp, grind =] lemma connectivity_rational (α : WithTop ℚ) :
    (rational α).connectivity = ⟨slopePairing α, 0⟩ := rfl

@[simp, grind =] lemma connectivity_hsum (T₁ T₂ : AlgebraicTangleTree) :
    (hsum T₁ T₂).connectivity = T₁.connectivity.hsum T₂.connectivity := rfl

@[simp, grind =] lemma connectivity_vsum (T₁ T₂ : AlgebraicTangleTree) :
    (vsum T₁ T₂).connectivity = T₁.connectivity.vsum T₂.connectivity := rfl

@[simp, grind =] lemma connectivity_mirror (T : AlgebraicTangleTree) :
    (mirror T).connectivity = T.connectivity := rfl

@[simp, grind =] lemma connectivity_diagRefl (T : AlgebraicTangleTree) :
    (diagRefl T).connectivity = T.connectivity.rot90 := rfl

@[simp, grind =] lemma connectivity_flipH (T : AlgebraicTangleTree) :
    (flipH T).connectivity = T.connectivity := rfl

@[simp, grind =] lemma connectivity_flipV (T : AlgebraicTangleTree) :
    (flipV T).connectivity = T.connectivity := rfl

/-- Closed-link component count of gluing two algebraic $2$-tangle trees. -/
@[expose] def gluingComponents (T₀ T₁ : AlgebraicTangleTree) : ℕ :=
  T₀.connectivity.unionComponents T₁.connectivity

lemma gluingComponents_def (T₀ T₁ : AlgebraicTangleTree) :
    T₀.gluingComponents T₁ = T₀.connectivity.unionComponents T₁.connectivity := rfl

/-- Closed-link component count of the numerator closure of an algebraic $2$-tangle tree. -/
@[expose] def numeratorComponents (T : AlgebraicTangleTree) : ℕ :=
  T.connectivity.numeratorComponents

lemma numeratorComponents_def (T : AlgebraicTangleTree) :
    T.numeratorComponents = T.connectivity.numeratorComponents := rfl

/-- Closed-link component count of the denominator closure of an algebraic $2$-tangle tree. -/
@[expose] def denominatorComponents (T : AlgebraicTangleTree) : ℕ :=
  T.connectivity.denominatorComponents

lemma denominatorComponents_def (T : AlgebraicTangleTree) :
    T.denominatorComponents = T.connectivity.denominatorComponents := rfl
end AlgebraicTangleTree

/-- Conway's mutation group $\Gamma_0 = \{1, \rho_{\mathsf{h}}, \rho_{\mathsf{v}},
\rho_{\mathsf{r}}\} \cong (\mathbb{Z}/2\mathbb{Z})^2$. -/
inductive ConwayMutation : Type | id | flipH | flipV | rot180 deriving DecidableEq, Repr

namespace ConwayMutation
/-- Identity Conway mutation `ConwayMutation.id`. -/
instance instInhabited : Inhabited ConwayMutation := ⟨.id⟩

/-- `ConwayMutation` is nontrivial. -/
instance instNontrivial : Nontrivial ConwayMutation := ⟨⟨.id, .flipH, by decide⟩⟩

/-- Finite enumeration of `ConwayMutation`. -/
instance instFintype : Fintype ConwayMutation :=
  ⟨{.id, .flipH, .flipV, .rot180}, fun μ ↦ by cases μ <;> simp⟩

/-- Group multiplication on `ConwayMutation`. -/
@[expose] def mul : ConwayMutation → ConwayMutation → ConwayMutation
  | .id, x | x, .id => x | .flipH, .flipH | .flipV, .flipV | .rot180, .rot180 => .id
  | .flipH, .flipV | .flipV, .flipH => .rot180 | .flipH, .rot180 | .rot180, .flipH => .flipV
  | .flipV, .rot180 | .rot180, .flipV => .flipH

/-- Commutative Klein four-group structure on `ConwayMutation`. -/
instance instCommGroup : CommGroup ConwayMutation where
  mul := mul
  one := .id
  inv x := x
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

@[simp, grind =] lemma card : Fintype.card ConwayMutation = 4 := rfl

@[simp, grind =] lemma mul_self (μ : ConwayMutation) : μ * μ = 1 := by cases μ <;> rfl

/-- Boundary-point action of `ConwayMutation` on `TangleBoundaryPoint`. -/
@[expose] def actBoundary : ConwayMutation → TangleBoundaryPoint → TangleBoundaryPoint
  | .id, p => p
  | .flipH, .nw => .sw | .flipH, .sw => .nw | .flipH, .ne => .se | .flipH, .se => .ne
  | .flipV, .nw => .ne | .flipV, .ne => .nw | .flipV, .sw => .se | .flipV, .se => .sw
  | .rot180, .nw => .se | .rot180, .se => .nw | .rot180, .ne => .sw | .rot180, .sw => .ne

@[simp, grind =] lemma actBoundary_one (p : TangleBoundaryPoint) :
    (1 : ConwayMutation).actBoundary p = p := rfl

@[simp, grind =] lemma actBoundary_mul (μ₁ μ₂ : ConwayMutation) (p : TangleBoundaryPoint) :
    (μ₁ * μ₂).actBoundary p = μ₁.actBoundary (μ₂.actBoundary p) := by
  cases μ₁ <;> cases μ₂ <;> cases p <;> rfl

/-- Left `MulAction` of `ConwayMutation` on `TangleBoundaryPoint`. -/
instance instMulActionTangleBoundaryPoint : MulAction ConwayMutation TangleBoundaryPoint where
  smul := actBoundary
  one_smul := actBoundary_one
  mul_smul := actBoundary_mul

/-- Every Conway mutation $\mu \in \Gamma_0$ commutes with each boundary pairing involution. -/
@[simp, grind =] theorem actBoundary_partner (μ : ConwayMutation) (s : TanglePairing)
    (p : TangleBoundaryPoint) : μ.actBoundary (s.partner p) = s.partner (μ.actBoundary p) := by
  cases μ <;> cases s <;> cases p <;> rfl
end ConwayMutation

/-- Action of Conway's mutation group $\Gamma_0$ on algebraic $2$-tangle trees. -/
@[expose] def AlgebraicTangleTree.mutate (μ : ConwayMutation) (T : AlgebraicTangleTree) :
    AlgebraicTangleTree :=
  match μ with
  | .id => T | .flipH => .flipH T | .flipV => .flipV T | .rot180 => .flipH (.flipV T)

lemma AlgebraicTangleTree.mutate_def (μ : ConwayMutation) (T : AlgebraicTangleTree) :
    T.mutate μ = match μ with
      | .id => T | .flipH => .flipH T | .flipV => .flipV T | .rot180 => .flipH (.flipV T) := rfl

/-- Every Conway mutation preserves the connectivity state of any algebraic $2$-tangle tree. -/
@[simp, grind =] theorem AlgebraicTangleTree.connectivity_mutate (μ : ConwayMutation)
    (T : AlgebraicTangleTree) : (T.mutate μ).connectivity = T.connectivity := by cases μ <;> rfl

/-- Closed-link component count of a mutant tangle gluing. -/
@[expose] def AlgebraicTangleTree.mutantGluingComponents (μ : ConwayMutation)
    (T₀ T₁ : AlgebraicTangleTree) : ℕ := T₀.gluingComponents (T₁.mutate μ)

lemma AlgebraicTangleTree.mutantGluingComponents_def (μ : ConwayMutation)
    (T₀ T₁ : AlgebraicTangleTree) :
    AlgebraicTangleTree.mutantGluingComponents μ T₀ T₁ = T₀.gluingComponents (T₁.mutate μ) := rfl

/-- Conway mutation preserves the closed-link component count of every mutant tangle gluing. -/
@[simp, grind =] theorem AlgebraicTangleTree.mutantGluingComponents_eq (μ : ConwayMutation)
    (T₀ T₁ : AlgebraicTangleTree) :
    AlgebraicTangleTree.mutantGluingComponents μ T₀ T₁ = T₀.gluingComponents T₁ := by
  simp [mutantGluingComponents_def, gluingComponents_def]

/-- Conway mutation preserves numerator-closure link component counts. -/
@[simp, grind =] theorem AlgebraicTangleTree.numeratorComponents_mutate (μ : ConwayMutation)
    (T : AlgebraicTangleTree) : (T.mutate μ).numeratorComponents = T.numeratorComponents := by
  simp [numeratorComponents_def]

/-- Conway mutation preserves denominator-closure link component counts. -/
@[simp, grind =] theorem AlgebraicTangleTree.denominatorComponents_mutate (μ : ConwayMutation)
    (T : AlgebraicTangleTree) : (T.mutate μ).denominatorComponents = T.denominatorComponents := by
  simp [denominatorComponents_def]

/-- Surjective group homomorphism $D_8 \twoheadrightarrow \Gamma_0$ mapping `r 1` to `flipH` and
`sr 0` to `flipV`. -/
@[expose] def dihedralToConwayMutation : DihedralGroup 4 →* ConwayMutation where
  toFun
    | .r i => if i.val % 2 == 0 then .id else .flipH
    | .sr i => if i.val % 2 == 0 then .flipV else .rot180
  map_one' := rfl
  map_mul' g₁ g₂ := by
    cases g₁ <;> cases g₂ <;> rename_i i j <;> fin_cases i <;> fin_cases j <;> rfl

lemma dihedralToConwayMutation_def (g : DihedralGroup 4) : dihedralToConwayMutation g =
    match g with
    | .r i => if i.val % 2 == 0 then .id else .flipH
    | .sr i => if i.val % 2 == 0 then .flipV else .rot180 := rfl

/-- The $90^\circ$ rotation generator of $D_8$ maps to $\rho_{\mathsf{h}}$ (`flipH`). -/
@[simp, grind =] theorem dihedralToConwayMutation_r_one :
    dihedralToConwayMutation (.r 1) = .flipH := rfl

/-- The reflection generator of $D_8$ maps to $\rho_{\mathsf{v}}$ (`flipV`). -/
@[simp, grind =] theorem dihedralToConwayMutation_sr_zero :
    dihedralToConwayMutation (.sr 0) = .flipV := rfl

/-- Surjectivity of `PaperLib.KnotTheory.dihedralToConwayMutation`
($D_8 \twoheadrightarrow \Gamma_0$). -/
theorem dihedralToConwayMutation_surjective : Function.Surjective dihedralToConwayMutation := by
  rintro (_ | _ | _ | _)
  · exact ⟨1, rfl⟩
  · exact ⟨.r 1, rfl⟩
  · exact ⟨.sr 0, rfl⟩
  · exact ⟨.sr 1, rfl⟩

end AlgebraicTangles

end PaperLib.KnotTheory
