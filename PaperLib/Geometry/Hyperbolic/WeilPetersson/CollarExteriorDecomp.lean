module

public import PaperLib.Geometry.Hyperbolic.WeilPetersson.FrickeContinuity
public import PaperLib.Geometry.Hyperbolic.WeilPetersson.HexagonCollarWalks
public import PaperLib.Geometry.Hyperbolic.WeilPetersson.SchottkyDouble

/-! # Bordered Subsurface Collar Framings and Exterior-Glued Walk Decompositions

Develops canonical UHP Fenchel–Nielsen pair-of-pants framings, subsurface core embeddings,
interior/boundary cuff matching, fixed complementary exterior bordered pieces, exterior geodesic
arc segments, coordinate-matched cuff-glued doubled-octagon and single-hexagon `π₁` homotopy-word
predicates, and standard-Lean-axiom openness and strictly positive exterior-length theorems.

## Main definitions

* `PaperLib.WeilPetersson.pantsShiftA`, `PaperLib.WeilPetersson.pantsShiftC`,
  `PaperLib.WeilPetersson.IsCanonicalPantsFrame`: canonical UHP pair-of-pants Fenchel–Nielsen
  framing along `cuffA`, seam `β`, and `cuffC`.
* `PaperLib.WeilPetersson.IsSubsurfaceCoreEmbedding`,
  `PaperLib.WeilPetersson.IsCollarCuffMatch`: deck-equivariant isometric subsurface embeddings and
  cuff boundary/interior geodesic matching.
* `PaperLib.WeilPetersson.CollarExteriorPiece`, `PaperLib.WeilPetersson.InteriorCuffAttachment`,
  `PaperLib.WeilPetersson.ExteriorGeodesicArc`, `PaperLib.WeilPetersson.ExteriorGeodesicArc.length`:
  fixed complementary bordered pieces, Fenchel–Nielsen twist gluing attachments, and essential
  exterior geodesic arcs.
* `PaperLib.WeilPetersson.octagonStepWord`, `PaperLib.WeilPetersson.octagonPantsClosedWord`,
  `PaperLib.WeilPetersson.octagonPantsOpenWord`, `PaperLib.WeilPetersson.hexagonPantsStepAux`,
  `PaperLib.WeilPetersson.hexagonPantsClosedWord`,
  `PaperLib.WeilPetersson.hexagonPantsOpenWord`: `π₁(P)` word evaluators for doubled-octagon and
  single-hexagon walks.
* `PaperLib.WeilPetersson.IsOctagonExtEndpoint`, `PaperLib.WeilPetersson.IsOctagonExtBridge`,
  `PaperLib.WeilPetersson.IsOctagonExtChainWord`, `PaperLib.WeilPetersson.IsHexagonExtEndpoint`,
  `PaperLib.WeilPetersson.IsHexagonExtChainWord`: coordinate-matched cyclic gluing predicates across
  exterior pieces; `PaperLib.WeilPetersson.IsTightCollarHexagonDecomp`: regime-tight
  single-hexagon collar decomposition predicate.

## Main results

* `PaperLib.WeilPetersson.isOctagonExtChainWord_open`,
  `PaperLib.WeilPetersson.isOctagonExtChainWord_steps_pos`,
  `PaperLib.WeilPetersson.isHexagonExtChainWord_open`,
  `PaperLib.WeilPetersson.isHexagonExtChainWord_steps_pos`,
  `PaperLib.WeilPetersson.isTightCollarHexagonDecomp_of_ne`: openness of every collar walk and
  nonempty strictly positive total exterior arc length in general exterior-glued decompositions
  under standard Lean axioms.

## References

* P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progr. Math. **106**, Birkhäuser,
  1992 (2010 reprint), DOI `10.1007/978-0-8176-4992-0`.
* H. Parlier, *Ann. Acad. Sci. Fenn. Math.* **30** (2005), 227–236; A. Papadopoulos and G. Théret,
  *Proc. Amer. Math. Soc.* **138** (2010), 1775–1784, DOI `10.1090/S0002-9939-09-10195-8`. -/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology UpperHalfPlane WeilPetersson
open scoped MatrixGroups Pointwise

namespace PaperLib.WeilPetersson

/-- Hyperbolic translation by `2a` along the `cuffA` boundary axis `{fermiCoord 0 u}` in `ℍ`. -/
@[expose] def pantsShiftA (a : ℝ) : PSL(2, ℝ) :=
  QuotientGroup.mk
    (⟨!![Real.cosh a, Real.sinh a; Real.sinh a, Real.cosh a], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← sq, ← sq]
      exact Real.cosh_sq_sub_sinh_sq a⟩ : SL(2, ℝ))

/-- Hyperbolic translation by `2c` along the `cuffC` boundary axis
`{fermiCoord (pantsBeta a b c) v}` in `ℍ`. -/
@[expose] def pantsShiftC (a b c : ℝ) : PSL(2, ℝ) :=
  (↑(Matrix.SpecialLinearGroup.dilation (pantsBeta a b c)) : PSL(2, ℝ)) *
    pantsShiftA c *
    (↑(Matrix.SpecialLinearGroup.dilation (pantsBeta a b c)) : PSL(2, ℝ))⁻¹

/-- Canonical UHP Fenchel–Nielsen framing of a pair of pants
`P : MarkedBorderedSurface 0 3 ![2a, 2b, 2c]` with orientation sign `posOrient : Bool`, placing
`cuffA` (`j = 0`) at `{fermiCoord 0 u}` and `cuffC` (`j = 2`) at `{fermiCoord (pantsBeta a b c) v}`
with orthogonal seam `β` along `{fermiCoord t 0}` prior to deck-equivariant conjugation under a
core embedding. -/
@[expose] def IsCanonicalPantsFrame (a b c : ℝ)
    (P : MarkedBorderedSurface 0 3 ![2 * a, 2 * b, 2 * c]) (posOrient : Bool) : Prop :=
  if posOrient then
    (P.marking (.peripheral 0 3 0) : PSL(2, ℝ)) = pantsShiftA a ∧
    (P.marking (.peripheral 0 3 2) : PSL(2, ℝ)) = (pantsShiftC a b c)⁻¹
  else
    (P.marking (.peripheral 0 3 0) : PSL(2, ℝ)) = (pantsShiftA a)⁻¹ ∧
    (P.marking (.peripheral 0 3 2) : PSL(2, ℝ)) = pantsShiftC a b c

/-- Deck-equivariant isometric embedding of a bordered subsurface core `(Q, σ)` into a marked
bordered surface `S` realizing the fundamental-group homomorphism `ι`. -/
@[expose] def IsSubsurfaceCoreEmbedding {g n g₀ k : ℕ} {x : Fin n → ℝ} {L : Fin k → ℝ}
    (S : MarkedBorderedSurface g n x) (Q : MarkedBorderedSurface g₀ k L)
    (ι : TauCeti.SurfaceGroup.Orientable g₀ k →* TauCeti.SurfaceGroup.Orientable g n)
    (σ : PSL(2, ℝ)) : Prop :=
  (∀ j : Fin k, 0 < L j) ∧
  Q.group.map (MulAut.conj σ).toMonoidHom ≤ S.group ∧
  (∀ z, (S.marking (ι z) : PSL(2, ℝ)) = σ * (Q.marking z : PSL(2, ℝ)) * σ⁻¹) ∧
  IsPreconnected (interior Q.core) ∧
  closure (interior Q.core) = Q.core ∧
  σ • Q.core ⊆ S.core ∧
  (∀ γ : S.group, ∀ z ∈ interior Q.core,
    γ.1 • (σ • z) ∈ σ • interior Q.core →
      γ.1 ∈ Q.group.map (MulAut.conj σ).toMonoidHom) ∧
  Disjoint (QuotientSurface.mk S.group '' (σ • frontier Q.core))
    (QuotientSurface.mk S.group '' (σ • interior Q.core))

/-- Matches the `j`-th cuff of an embedded pair of pants `(P, ιP)` in `S` against either a boundary
component `.inl k` of `S` or a simple primitive essential closed geodesic `.inr γ` of pinned
length `len`. -/
@[expose] def IsCollarCuffMatch {g n : ℕ} {x : Fin n → ℝ} (S : MarkedBorderedSurface g n x)
    (ιP : TauCeti.SurfaceGroup.Orientable 0 3 →* TauCeti.SurfaceGroup.Orientable g n)
    (j : Fin 3) (len : ℝ) (cuff : Fin n ⊕ EssentialCurve g n) : Prop :=
  match cuff with
  | .inl k =>
    0 < x k ∧ len = x k ∧
    ∃ h : TauCeti.SurfaceGroup.Orientable g n,
      ιP (.peripheral 0 3 j) = h * .peripheral g n k * h⁻¹ ∨
      ιP (.peripheral 0 3 j) = h * (.peripheral g n k)⁻¹ * h⁻¹
  | .inr γ =>
    IsSimpleEssentialCurve g n γ ∧ IsPrimitiveEssentialCurve g n γ ∧
    len = essentialLengthOfHom S.marking.toMonoidHom γ ∧
    ∃ h_ess : IsEssentialElement (ιP (.peripheral 0 3 j)),
      Quotient.mk (unorientedConjSetoid g n) ⟨ιP (.peripheral 0 3 j), h_ess⟩ = γ

/-- Fixed complementary connected bordered hyperbolic subsurface piece of `Y \ int(P)` equipped
with its inclusion into `Orientable g n` and canonical `geodesicLine` boundary framings. -/
structure CollarExteriorPiece (g n : ℕ) : Type where
  /-- Topological genus of the exterior component. -/
  subGenus : ℕ
  /-- Number of boundary components of the exterior component. -/
  numBoundary : ℕ
  /-- Positive boundary lengths of the exterior component. -/
  boundaryLengths : Fin numBoundary → ℝ
  /-- Marked bordered hyperbolic surface metric (constant along the collar deformation). -/
  surface : MarkedBorderedSurface subGenus numBoundary boundaryLengths
  /-- Fundamental-group inclusion into `Orientable g n`. -/
  incl : TauCeti.SurfaceGroup.Orientable subGenus numBoundary →*
    TauCeti.SurfaceGroup.Orientable g n
  /-- Canonical `PSL(2, ℝ)` axis framing for each boundary component `j`. -/
  boundaryShift : Fin numBoundary → PSL(2, ℝ)
  euler_pos : 1 ≤ 2 * (subGenus : ℤ) - 2 + (numBoundary : ℤ)
  lengths_pos : ∀ j, 0 < boundaryLengths j
  shift_spec : ∀ j,
    (surface.marking (.peripheral subGenus numBoundary j) : PSL(2, ℝ)) =
      boundaryShift j * ↑(Matrix.SpecialLinearGroup.dilation (boundaryLengths j)) *
        (boundaryShift j)⁻¹

/-- Topological and Fenchel–Nielsen gluing datum attaching an interior cuff `s` (`0` or `2`) of `P`
to a boundary component `pieceBdy` of an exterior piece `pieces pieceIdx` with fixed twist `twist`
and connecting `π₁` bridge element `bridge`. -/
structure InteriorCuffAttachment {g n m : ℕ} (pieces : Fin m → CollarExteriorPiece g n)
    (ιP : TauCeti.SurfaceGroup.Orientable 0 3 →* TauCeti.SurfaceGroup.Orientable g n)
    (s : Fin 3) (len : ℝ) : Type where
  /-- Index of the adjacent exterior component. -/
  pieceIdx : Fin m
  /-- Boundary index on `pieces pieceIdx` glued to cuff `s` of `P`. -/
  pieceBdy : Fin (pieces pieceIdx).numBoundary
  /-- Fixed Fenchel–Nielsen gluing twist parameter along cuff `s`. -/
  twist : ℝ
  /-- Connecting path element in `Orientable g n` across cuff `s` from `P` to `pieces pieceIdx`. -/
  bridge : TauCeti.SurfaceGroup.Orientable g n
  len_eq : (pieces pieceIdx).boundaryLengths pieceBdy = len
  bridge_conj :
    bridge * (pieces pieceIdx).incl (.peripheral _ _ pieceBdy) * bridge⁻¹ =
      (ιP (.peripheral 0 3 s))⁻¹

/-- Essential geodesic arc segment crossing a fixed exterior subsurface `piece` from boundary lift
`(inIdx, inCoord)` to `(outIdx, outCoord)` along deck element `deck`. -/
structure ExteriorGeodesicArc {g n : ℕ} (piece : CollarExteriorPiece g n) : Type where
  /-- Entry boundary index of `piece`. -/
  inIdx : Fin piece.numBoundary
  /-- Exit boundary index of `piece`. -/
  outIdx : Fin piece.numBoundary
  /-- Signed arc-length entry coordinate along `geodesicLine (piece.boundaryShift inIdx)`. -/
  inCoord : ℝ
  /-- Signed arc-length exit coordinate along `geodesicLine (piece.boundaryShift outIdx)`. -/
  outCoord : ℝ
  /-- Relative fundamental-group deck element in `piece` traversed by the arc. -/
  deck : TauCeti.SurfaceGroup.Orientable piece.subGenus piece.numBoundary
  nondegenerate :
    inIdx ≠ outIdx ∨ deck ∉ Subgroup.zpowers (.peripheral _ _ inIdx)
  pos_length :
    0 < dist (TauCeti.UpperHalfPlane.geodesicLine (piece.boundaryShift inIdx) inCoord)
      ((piece.surface.marking deck : PSL(2, ℝ)) •
        TauCeti.UpperHalfPlane.geodesicLine (piece.boundaryShift outIdx) outCoord)

/-- Exact hyperbolic length of `arc` in the fixed metric `piece.surface`. -/
@[expose] def ExteriorGeodesicArc.length {g n : ℕ} {piece : CollarExteriorPiece g n}
    (arc : ExteriorGeodesicArc piece) : ℝ :=
  dist (TauCeti.UpperHalfPlane.geodesicLine (piece.boundaryShift arc.inIdx) arc.inCoord)
    ((piece.surface.marking arc.deck : PSL(2, ℝ)) •
      TauCeti.UpperHalfPlane.geodesicLine (piece.boundaryShift arc.outIdx) arc.outCoord)

/-- Interior seam-crossing factor in `Orientable 0 3` (`p₀ = peripheral 0 3 0`,
`p₂ = peripheral 0 3 2`) for an octagon boundary point `p`. -/
@[expose] def octagonStepWord {G : Type*} [Group G] (posOrient : Bool) (p₀ p₂ : G) :
    OctagonBoundaryPoint → G
  | .seamGamma true _ => if posOrient then p₀ else p₀⁻¹
  | .seamGamma false _ => if posOrient then p₀⁻¹ else p₀
  | .seamAlpha false _ => if posOrient then p₂ else p₂⁻¹
  | .seamAlpha true _ => if posOrient then p₂⁻¹ else p₂
  | _ => 1

/-- Closed `π₁(P)` word of a seam-closed doubled-octagon walk `chords` (including the closing seam
step). -/
@[expose] def octagonPantsClosedWord {G : Type*} [Group G] (posOrient : Bool) (p₀ p₂ : G)
    (chords : List OctagonArcChord) : G :=
  (chords.map (fun ch ↦ octagonStepWord posOrient p₀ p₂ ch.snd)).prod

/-- Relative `π₁(P)` word of an open doubled-octagon walk `chords` between its cuff endpoints. -/
@[expose] def octagonPantsOpenWord {G : Type*} [Group G] (posOrient : Bool) (p₀ p₂ : G)
    (chords : List OctagonArcChord) : G :=
  (chords.dropLast.map (fun ch ↦ octagonStepWord posOrient p₀ p₂ ch.snd)).prod

/-- Recursive `π₁(P)` seam-crossing evaluator tracking the current hexagon sheet (`H_+` vs `H_-`)
across `HexagonArcChord`s. -/
@[expose] def hexagonPantsStepAux {G : Type*} [Group G] (posOrient : Bool) (p₀ p₂ : G) :
    Bool → List HexagonArcChord → G × Bool
  | σ, [] => (1, σ)
  | σ, ch :: rest =>
    let q₀ := if posOrient then p₀ else p₀⁻¹
    let q₂ := if posOrient then p₂ else p₂⁻¹
    let step := match ch.snd with
      | .sideGamma _ => if σ then q₀ else q₀⁻¹
      | .sideAlpha _ => if σ then q₂⁻¹ else q₂
      | _ => 1
    let res := hexagonPantsStepAux posOrient p₀ p₂ (!σ) rest
    (step * res.1, res.2)

/-- Closed `π₁(P)` word of an even-length seam-closed single-hexagon walk `chords`. -/
@[expose] def hexagonPantsClosedWord {G : Type*} [Group G] (posOrient : Bool) (p₀ p₂ : G)
    (chords : List HexagonArcChord) : G :=
  (hexagonPantsStepAux posOrient p₀ p₂ true chords).1

/-- Relative `π₁(P)` word and terminal sheet of an open single-hexagon walk starting in sheet
`σ₀`. -/
@[expose] def hexagonPantsOpenWord {G : Type*} [Group G] (posOrient : Bool) (p₀ p₂ : G)
    (σ₀ : Bool) (chords : List HexagonArcChord) : G × Bool :=
  hexagonPantsStepAux posOrient p₀ p₂ σ₀ chords.dropLast

/-- Endpoint matching predicate for an octagon walk endpoint `p` entering/exiting interior cuff `0`
or `2` into exterior piece `(q, bdy)` at coordinate `coord` with integer wrap `k`. -/
@[expose] def IsOctagonExtEndpoint {g n m : ℕ} (a c : ℝ)
    (pieces : Fin m → CollarExteriorPiece g n)
    (ιP : TauCeti.SurfaceGroup.Orientable 0 3 →* TauCeti.SurfaceGroup.Orientable g n)
    (posOrient : Bool)
    (attA : Option (InteriorCuffAttachment pieces ιP 0 (2 * a)))
    (attC : Option (InteriorCuffAttachment pieces ιP 2 (2 * c)))
    (p : OctagonBoundaryPoint) (q : Fin m) (bdy : Fin (pieces q).numBoundary) (coord : ℝ)
    (k : ℤ) (wBridge : TauCeti.SurfaceGroup.Orientable g n) : Prop :=
  (∃ (u : ℝ) (a₀ : InteriorCuffAttachment pieces ιP 0 (2 * a)) (hq : a₀.pieceIdx = q),
    attA = some a₀ ∧ p = .cuffA u ∧ bdy = hq ▸ a₀.pieceBdy ∧
    (if posOrient then u else -u) + coord + a₀.twist = (k : ℝ) * (2 * a) ∧
    wBridge = (ιP (.peripheral 0 3 0)) ^ k * a₀.bridge) ∨
  (∃ (v : ℝ) (a₂ : InteriorCuffAttachment pieces ιP 2 (2 * c)) (hq : a₂.pieceIdx = q),
    attC = some a₂ ∧ p = .cuffC v ∧ bdy = hq ▸ a₂.pieceBdy ∧
    (if posOrient then -v else v) + coord + a₂.twist = (k : ℝ) * (2 * c) ∧
    wBridge = (ιP (.peripheral 0 3 2)) ^ k * a₂.bridge)

/-- Matched exterior transition bridging `pOut` (`Wᵢ`) to `pIn` (`W_{i+1}`) along `ext`. -/
@[expose] def IsOctagonExtBridge {g n m : ℕ} (a c : ℝ)
    (pieces : Fin m → CollarExteriorPiece g n)
    (ιP : TauCeti.SurfaceGroup.Orientable 0 3 →* TauCeti.SurfaceGroup.Orientable g n)
    (posOrient : Bool)
    (attA : Option (InteriorCuffAttachment pieces ιP 0 (2 * a)))
    (attC : Option (InteriorCuffAttachment pieces ιP 2 (2 * c)))
    (pOut pIn : OctagonBoundaryPoint) (q : Fin m) (ext : ExteriorGeodesicArc (pieces q))
    (wStep : TauCeti.SurfaceGroup.Orientable g n) : Prop :=
  ∃ (kOut kIn : ℤ) (wOut wIn : TauCeti.SurfaceGroup.Orientable g n),
    IsOctagonExtEndpoint a c pieces ιP posOrient attA attC pOut q ext.inIdx ext.inCoord
      kOut wOut ∧
    IsOctagonExtEndpoint a c pieces ιP posOrient attA attC pIn q ext.outIdx ext.outCoord
      kIn wIn ∧
    wStep = wOut * (pieces q).incl ext.deck * wIn⁻¹

/-- Cyclic gluing and `π₁(Orientable g n)` word accumulation across alternating open octagon walks
`arcs` and exterior geodesic arcs `steps`. -/
@[expose] def IsOctagonExtChainWord {g n m : ℕ} {a b₀ c : ℝ}
    (pieces : Fin m → CollarExteriorPiece g n)
    (ιP : TauCeti.SurfaceGroup.Orientable 0 3 →* TauCeti.SurfaceGroup.Orientable g n)
    (posOrient : Bool)
    (attA : Option (InteriorCuffAttachment pieces ιP 0 (2 * a)))
    (attC : Option (InteriorCuffAttachment pieces ιP 2 (2 * c)))
    (targetStart : OctagonBoundaryPoint) :
    List (EssentialOctagonWalk a b₀ c) →
    List ((q : Fin m) × ExteriorGeodesicArc (pieces q)) →
    TauCeti.SurfaceGroup.Orientable g n → Prop
  | [W], [⟨q, ext⟩], w =>
    ∃ (hW : W.chords ≠ []) (wStep : TauCeti.SurfaceGroup.Orientable g n),
      ¬ W.IsSeamClosed ∧
      IsOctagonExtBridge a c pieces ιP posOrient attA attC
        (W.chords.getLast hW).snd targetStart q ext wStep ∧
      w = ιP (octagonPantsOpenWord posOrient (.peripheral 0 3 0) (.peripheral 0 3 2) W.chords) *
        wStep
  | W₁ :: W₂ :: rest, ⟨q, ext⟩ :: sRest, w =>
    ∃ (h₁ : W₁.chords ≠ []) (h₂ : W₂.chords ≠ [])
      (wStep wRest : TauCeti.SurfaceGroup.Orientable g n),
      ¬ W₁.IsSeamClosed ∧
      IsOctagonExtBridge a c pieces ιP posOrient attA attC
        (W₁.chords.getLast h₁).snd (W₂.chords.head h₂).fst q ext wStep ∧
      IsOctagonExtChainWord pieces ιP posOrient attA attC targetStart (W₂ :: rest) sRest wRest ∧
      w = ιP (octagonPantsOpenWord posOrient (.peripheral 0 3 0) (.peripheral 0 3 2) W₁.chords) *
        wStep * wRest
  | _, _, _ => False

/-- Endpoint matching predicate for an open hexagon walk endpoint `.sideA u` on sheet `σ`
entering/exiting the unique interior cuff `0` into exterior piece `attA`. -/
@[expose] def IsHexagonExtEndpoint {g n m : ℕ} (a : ℝ)
    {pieces : Fin m → CollarExteriorPiece g n}
    (ιP : TauCeti.SurfaceGroup.Orientable 0 3 →* TauCeti.SurfaceGroup.Orientable g n)
    (posOrient : Bool) (attA : InteriorCuffAttachment pieces ιP 0 (2 * a))
    (u : ℝ) (σ : Bool) (q : Fin m) (bdy : Fin (pieces q).numBoundary) (coord : ℝ)
    (k : ℤ) (wBridge : TauCeti.SurfaceGroup.Orientable g n) : Prop :=
  ∃ hq : attA.pieceIdx = q, bdy = hq ▸ attA.pieceBdy ∧
    (let su := if σ then u else -u
     (if posOrient then su else -su) + coord + attA.twist = (k : ℝ) * (2 * a)) ∧
    wBridge = (ιP (.peripheral 0 3 0)) ^ k * attA.bridge

/-- Cyclic gluing and `π₁(Orientable g n)` word accumulation across alternating open single-hexagon
walks `arcs` and exterior geodesic arcs `steps`. -/
@[expose] def IsHexagonExtChainWord {g n m : ℕ} {a b₀ c₀ : ℝ}
    (pieces : Fin m → CollarExteriorPiece g n)
    (ιP : TauCeti.SurfaceGroup.Orientable 0 3 →* TauCeti.SurfaceGroup.Orientable g n)
    (posOrient : Bool) (attA : InteriorCuffAttachment pieces ιP 0 (2 * a))
    (targetPt : ℝ) (targetSheet : Bool) :
    Bool → List (EssentialHexagonWalk a b₀ c₀) →
    List ((q : Fin m) × ExteriorGeodesicArc (pieces q)) →
    TauCeti.SurfaceGroup.Orientable g n → Prop
  | σCur, [W], [⟨q, ext⟩], w =>
    ∃ (hW : W.chords ≠ []) (uStart uEnd : ℝ) (kOut kIn : ℤ)
      (wOut wIn : TauCeti.SurfaceGroup.Orientable g n),
      (W.chords.head hW).fst = .sideA uStart ∧ (W.chords.getLast hW).snd = .sideA uEnd ∧
      let res := hexagonPantsOpenWord posOrient (.peripheral 0 3 0) (.peripheral 0 3 2)
        σCur W.chords
      IsHexagonExtEndpoint a ιP posOrient attA uEnd res.2 q ext.inIdx ext.inCoord
        kOut wOut ∧
      IsHexagonExtEndpoint a ιP posOrient attA targetPt targetSheet q ext.outIdx
        ext.outCoord kIn wIn ∧
      w = ιP res.1 * (wOut * (pieces q).incl ext.deck * wIn⁻¹)
  | σCur, W₁ :: W₂ :: rest, ⟨q, ext⟩ :: sRest, w =>
    ∃ (h₁ : W₁.chords ≠ []) (h₂ : W₂.chords ≠ []) (uStart uEnd u₂ : ℝ) (σ₂ : Bool)
      (kOut kIn : ℤ) (wOut wIn wRest : TauCeti.SurfaceGroup.Orientable g n),
      (W₁.chords.head h₁).fst = .sideA uStart ∧ (W₁.chords.getLast h₁).snd = .sideA uEnd ∧
      (W₂.chords.head h₂).fst = .sideA u₂ ∧
      let res := hexagonPantsOpenWord posOrient (.peripheral 0 3 0) (.peripheral 0 3 2)
        σCur W₁.chords
      IsHexagonExtEndpoint a ιP posOrient attA uEnd res.2 q ext.inIdx ext.inCoord
        kOut wOut ∧
      IsHexagonExtEndpoint a ιP posOrient attA u₂ σ₂ q ext.outIdx ext.outCoord kIn wIn ∧
      IsHexagonExtChainWord pieces ιP posOrient attA targetPt targetSheet σ₂
        (W₂ :: rest) sRest wRest ∧
      w = ιP res.1 * (wOut * (pieces q).incl ext.deck * wIn⁻¹) * wRest
  | _, _, _, _ => False

/-- Every octagon walk appearing in an `IsOctagonExtChainWord` chain is open
(`¬ W.IsSeamClosed`). -/
theorem isOctagonExtChainWord_open {g n m : ℕ} {a b₀ c : ℝ}
    {pieces : Fin m → CollarExteriorPiece g n}
    {ιP : TauCeti.SurfaceGroup.Orientable 0 3 →* TauCeti.SurfaceGroup.Orientable g n}
    {posOrient : Bool}
    {attA : Option (InteriorCuffAttachment pieces ιP 0 (2 * a))}
    {attC : Option (InteriorCuffAttachment pieces ιP 2 (2 * c))}
    {targetStart : OctagonBoundaryPoint} :
    ∀ {arcs : List (EssentialOctagonWalk a b₀ c)}
      {steps : List ((q : Fin m) × ExteriorGeodesicArc (pieces q))}
      {w : TauCeti.SurfaceGroup.Orientable g n},
      IsOctagonExtChainWord pieces ιP posOrient attA attC targetStart arcs steps w →
      ∀ W ∈ arcs, ¬ W.IsSeamClosed
  | [W], [_], _, ⟨_, _, hopen, _, _⟩, W', hmem => by
    obtain rfl := List.mem_singleton.mp hmem; exact hopen
  | W₁ :: W₂ :: rest, _ :: sRest, _, ⟨_, _, _, _, hopen, _, htail, _⟩, W', hmem => by
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hopen
    · exact isOctagonExtChainWord_open htail W' hmem'

/-- Every exterior-glued octagon chain has nonempty `steps` of strictly positive total length. -/
theorem isOctagonExtChainWord_steps_pos {g n m : ℕ} {a b₀ c : ℝ}
    {pieces : Fin m → CollarExteriorPiece g n}
    {ιP : TauCeti.SurfaceGroup.Orientable 0 3 →* TauCeti.SurfaceGroup.Orientable g n}
    {posOrient : Bool}
    {attA : Option (InteriorCuffAttachment pieces ιP 0 (2 * a))}
    {attC : Option (InteriorCuffAttachment pieces ιP 2 (2 * c))}
    {targetStart : OctagonBoundaryPoint}
    {arcs : List (EssentialOctagonWalk a b₀ c)}
    {steps : List ((q : Fin m) × ExteriorGeodesicArc (pieces q))}
    {w : TauCeti.SurfaceGroup.Orientable g n}
    (hne : arcs ≠ [])
    (hch : IsOctagonExtChainWord pieces ιP posOrient attA attC targetStart arcs steps w) :
    steps ≠ [] ∧ 0 < (steps.map (·.2.length)).sum := by
  have hst : steps ≠ [] := by
    intro hnil; subst hnil
    cases arcs with
    | nil => exact hne rfl
    | cons _ rest => cases rest <;> exact hch
  refine ⟨hst, ?_⟩
  cases steps with
  | nil => exact absurd rfl hst
  | cons st rest =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : 0 < st.2.length := st.2.pos_length
    have h2 : 0 ≤ (rest.map (·.2.length)).sum :=
      List.sum_nonneg fun x hx ↦ by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        exact y.2.pos_length.le
    linarith

/-- Every hexagon walk in an `IsHexagonExtChainWord` chain starts and ends on cuff `0`
(`.sideA`). -/
theorem isHexagonExtChainWord_open {g n m : ℕ} {a b₀ c₀ : ℝ}
    {pieces : Fin m → CollarExteriorPiece g n}
    {ιP : TauCeti.SurfaceGroup.Orientable 0 3 →* TauCeti.SurfaceGroup.Orientable g n}
    {posOrient : Bool} {attA : InteriorCuffAttachment pieces ιP 0 (2 * a)}
    {targetPt : ℝ} {targetSheet : Bool} :
    ∀ {σCur : Bool} {arcs : List (EssentialHexagonWalk a b₀ c₀)}
      {steps : List ((q : Fin m) × ExteriorGeodesicArc (pieces q))}
      {w : TauCeti.SurfaceGroup.Orientable g n},
      IsHexagonExtChainWord pieces ιP posOrient attA targetPt targetSheet σCur arcs steps w →
      ∀ W ∈ arcs, ∃ h : W.chords ≠ [],
        (W.chords.head h).fst.sideTag = 0 ∧ (W.chords.getLast h).snd.sideTag = 0
  | _, [W], [_], _, ⟨hW, uStart, uEnd, _, _, _, _, hhead, hlast, _, _, _⟩, W', hmem => by
    obtain rfl := List.mem_singleton.mp hmem
    refine ⟨hW, ?_, ?_⟩
    · rw [hhead]; rfl
    · rw [hlast]; rfl
  | _, W₁ :: W₂ :: rest, _ :: sRest, _,
      ⟨h₁, _, uStart, uEnd, _, _, _, _, _, _, _, hhead, hlast, _, _, _, htail, _⟩, W', hmem => by
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · refine ⟨h₁, ?_, ?_⟩
      · rw [hhead]; rfl
      · rw [hlast]; rfl
    · exact isHexagonExtChainWord_open htail W' hmem'

/-- Every exterior-glued hexagon chain has nonempty `steps` of strictly positive total length. -/
theorem isHexagonExtChainWord_steps_pos {g n m : ℕ} {a b₀ c₀ : ℝ}
    {pieces : Fin m → CollarExteriorPiece g n}
    {ιP : TauCeti.SurfaceGroup.Orientable 0 3 →* TauCeti.SurfaceGroup.Orientable g n}
    {posOrient : Bool} {attA : InteriorCuffAttachment pieces ιP 0 (2 * a)}
    {targetPt : ℝ} {targetSheet σ₀ : Bool}
    {arcs : List (EssentialHexagonWalk a b₀ c₀)}
    {steps : List ((q : Fin m) × ExteriorGeodesicArc (pieces q))}
    {w : TauCeti.SurfaceGroup.Orientable g n}
    (hne : arcs ≠ [])
    (hch : IsHexagonExtChainWord pieces ιP posOrient attA targetPt targetSheet σ₀ arcs steps w) :
    steps ≠ [] ∧ 0 < (steps.map (·.2.length)).sum := by
  have hst : steps ≠ [] := by
    intro hnil; subst hnil
    cases arcs with
    | nil => exact hne rfl
    | cons _ rest => cases rest <;> exact hch
  refine ⟨hst, ?_⟩
  cases steps with
  | nil => exact absurd rfl hst
  | cons st rest =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : 0 < st.2.length := st.2.pos_length
    have h2 : 0 ≤ (rest.map (·.2.length)).sum :=
      List.sum_nonneg fun x hx ↦ by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        exact y.2.pos_length.le
    linarith

/-- Regime-tight decomposition predicate for inter-boundary collar pants:
* `(0, 3)`: `L_ext = 0` and `arcs = [W]` is an even-length seam-closed hexagon walk representing
  `η` in `π₁(P)`;
* `(g, n) ≠ (0, 3)`: every walk in `arcs` is open (starting and ending on `.sideA` of the unique
  interior cuff), paired cyclically with exterior arcs `steps` of total fixed length
  `L_ext = ∑ ext.length`, matching coordinates mod `(2a, τ_A)` and representing `η` in
  `π₁(Orientable g n)`. -/
@[expose] def IsTightCollarHexagonDecomp :
    (g n : ℕ) → {m : ℕ} → {a b₀ c₀ : ℝ} →
    (pieces : Fin m → CollarExteriorPiece g n) →
    (ιP : TauCeti.SurfaceGroup.Orientable 0 3 →* TauCeti.SurfaceGroup.Orientable g n) →
    (posOrient : Bool) →
    (attA : Option (InteriorCuffAttachment pieces ιP 0 (2 * a))) →
    ℝ → List (EssentialHexagonWalk a b₀ c₀) → EssentialCurve g n → Prop
  | 0, 3, _, _, _, _, _, ιP, posOrient, _, L_ext, arcs, η =>
    L_ext = 0 ∧ ∃ W, arcs = [W] ∧
      (∃ h : W.chords ≠ [],
        (W.chords.head h).fst = (W.chords.getLast h).snd ∧
        (W.chords.head h).fst.sideTag ≠ 0 ∧ Even W.chords.length ∧
        (∃ ch ∈ W.chords, ch.fst.sideTag = 2 ∨ ch.snd.sideTag = 2) ∧
        (∃ ch ∈ W.chords, ch.fst.sideTag = 3 ∨ ch.snd.sideTag = 3)) ∧
      ∃ hw_ess : IsEssentialElement
          (ιP (hexagonPantsClosedWord posOrient (.peripheral 0 3 0) (.peripheral 0 3 2)
            W.chords)),
        Quotient.mk (unorientedConjSetoid 0 3) ⟨_, hw_ess⟩ = η
  | _, _, _, _, _, _, pieces, ιP, posOrient, attA, L_ext, arcs, η =>
    ∃ (a₀ : InteriorCuffAttachment pieces ιP 0 _) (h_ne : arcs ≠ [])
      (h₀ : (arcs.head h_ne).chords ≠ []) (u₀ : ℝ) (σ₀ : Bool)
      (steps : List ((q : Fin _) × ExteriorGeodesicArc (pieces q)))
      (w : TauCeti.SurfaceGroup.Orientable _ _) (hw : IsEssentialElement w),
      attA = some a₀ ∧
      ((arcs.head h_ne).chords.head h₀).fst = .sideA u₀ ∧
      L_ext = (steps.map (·.2.length)).sum ∧
      IsHexagonExtChainWord pieces ιP posOrient a₀ u₀ σ₀ σ₀ arcs steps w ∧
      Quotient.mk (unorientedConjSetoid _ _) ⟨w, hw⟩ = η

/-- Regime-tight characterization of `IsTightCollarHexagonDecomp` when `(g, n) ≠ (0, 3)`. -/
theorem isTightCollarHexagonDecomp_of_ne {g n m : ℕ} {a b₀ c : ℝ}
    {pieces : Fin m → CollarExteriorPiece g n}
    {ιP : TauCeti.SurfaceGroup.Orientable 0 3 →* TauCeti.SurfaceGroup.Orientable g n}
    {posOrient : Bool} {attA : Option (InteriorCuffAttachment pieces ιP 0 (2 * a))}
    {L_ext : ℝ} {arcs : List (EssentialHexagonWalk a b₀ c)} {η : EssentialCurve g n}
    (hne03 : ¬ (g = 0 ∧ n = 3))
    (hdec : IsTightCollarHexagonDecomp g n pieces ιP posOrient attA L_ext arcs η) :
    ∃ (a₀ : InteriorCuffAttachment pieces ιP 0 (2 * a)) (h_ne : arcs ≠ [])
      (h₀ : (arcs.head h_ne).chords ≠ []) (u₀ : ℝ) (σ₀ : Bool)
      (steps : List ((q : Fin m) × ExteriorGeodesicArc (pieces q)))
      (w : TauCeti.SurfaceGroup.Orientable g n) (_ : IsEssentialElement w),
      attA = some a₀ ∧ ((arcs.head h_ne).chords.head h₀).fst = .sideA u₀ ∧
      L_ext = (steps.map (·.2.length)).sum ∧
      IsHexagonExtChainWord pieces ιP posOrient a₀ u₀ σ₀ σ₀ arcs steps w := by
  rcases g with _ | g' <;> rcases n with _ | _ | _ | _ | n'
  · obtain ⟨a₀, h1, h2, u₀, σ₀, st, w, hw, ha, hf, hl, hch, -⟩ := hdec
    exact ⟨a₀, h1, h2, u₀, σ₀, st, w, hw, ha, hf, hl, hch⟩
  · obtain ⟨a₀, h1, h2, u₀, σ₀, st, w, hw, ha, hf, hl, hch, -⟩ := hdec
    exact ⟨a₀, h1, h2, u₀, σ₀, st, w, hw, ha, hf, hl, hch⟩
  · obtain ⟨a₀, h1, h2, u₀, σ₀, st, w, hw, ha, hf, hl, hch, -⟩ := hdec
    exact ⟨a₀, h1, h2, u₀, σ₀, st, w, hw, ha, hf, hl, hch⟩
  · exact (hne03 ⟨rfl, rfl⟩).elim
  all_goals exact
    let ⟨a₀, h1, h2, u₀, σ₀, st, w, hw, ha, hf, hl, hch, _⟩ := hdec
    ⟨a₀, h1, h2, u₀, σ₀, st, w, hw, ha, hf, hl, hch⟩

end PaperLib.WeilPetersson
