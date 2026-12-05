module

public import PaperLib.Logic.ProofTheory.DisplayCalculus.Rules
public import PaperLib.Order.Lattice.CanonicalExtension.NormalResiduals

/-!
# Algebraic Semantics, Canonical Extensions, and Conservativity for Display Calculi

Algebraic semantics for basic normal lattice-expansion logics ($\mathbf{L}_{\mathrm{LE}}$) and
proper display calculi ($\mathbf{D.LE}$) over arbitrary LE-signatures `LESig.{u}`, including
normal bounded lattice expansions, complete normal lattice expansions with derived structural
residuals, surjective homomorphism preservation (Birkhoff's H-preservation), soundness,
Lindenbaum–Tarski completeness, the canonical extension functor built on
`Order.CanonicalExtension`, and conservativity / completeness bridges.

All constructions are universe-polymorphic over arbitrary signatures `LESig.{u}` and atomic
proposition carriers `α : Type w`. All theorems are proved under standard Lean axioms.
-/

public section

universe u v w

namespace DisplayCalculus

open Order.CanonicalExtension

/-! ### Sort-Oriented Order and Normal Lattice Expansions -/

/-- Sort-oriented inequality: `x ≤ y` for $\mathcal{F}$-sort and `y ≤ x` for $\mathcal{G}$-sort. -/
def orientedLe {L : Type v} [LE L] : SortTag → L → L → Prop
  | .fSort, x, y => x ≤ y
  | .gSort, x, y => y ≤ x

@[simp] theorem orientedLe_fSort {L : Type v} [LE L] (x y : L) :
    orientedLe .fSort x y ↔ x ≤ y := by rfl

@[simp] theorem orientedLe_gSort {L : Type v} [LE L] (x y : L) :
    orientedLe .gSort x y ↔ y ≤ x := by rfl

@[simp] theorem orientedLe_flip {L : Type v} [LE L] (s : SortTag) (x y : L) :
    orientedLe s.flip x y ↔ orientedLe s y x := by cases s <;> rfl

/-- A normal bounded lattice expansion for an LE-signature `sig`: a bounded lattice equipped with
`F`-normal and `G`-normal operations matching `sig.ot` and validating all primitive residuations
`sig.primRes`. -/
structure LEAlgebra (sig : LESig.{u}) : Type (max u (v + 1)) where
  /-- Underlying carrier type. -/
  Carrier : Type v
  /-- Lattice structure on `Carrier`. -/
  lattice : Lattice Carrier
  /-- Bounded order structure on `Carrier`. -/
  boundedOrder : BoundedOrder Carrier
  /-- Interpretation of primitive connectives. -/
  interp : {s : SortTag} → (o : sig.Op s) → (Fin (sig.arity o) → Carrier) → Carrier
  /-- Normality of $\mathcal{F}$-connectives. -/
  normalF : ∀ (f : sig.Op .fSort), IsNormalF (fun i => (sig.ot f i).toBool) (interp f)
  /-- Normality of $\mathcal{G}$-connectives. -/
  normalG : ∀ (g : sig.Op .gSort), IsNormalG (fun i => (sig.ot g i).toBool) (interp g)
  /-- Primitive residuation / Galois adjunction for every `sig.primRes o k = some o'`. -/
  primRes_adj :
    ∀ {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
      {o' : sig.Op (OrderType.resSort s (sig.ot o k))} (h : sig.primRes o k = some o')
      (v : Fin (sig.arity o) → Carrier) (y : Carrier),
      orientedLe s (interp o v) y ↔
        orientedLe (s.act (sig.ot o k)) (v k)
          (interp o' fun i =>
            let j : Fin (sig.arity o) := i.cast (sig.primRes_arity o k o' h)
            if j = k then y else v j)

namespace LEAlgebra

variable {sig : LESig.{u}}

instance instLattice (A : LEAlgebra.{u, v} sig) : Lattice A.Carrier := A.lattice

instance instBoundedOrder (A : LEAlgebra.{u, v} sig) : BoundedOrder A.Carrier := A.boundedOrder

/-- Every primitive operation of an `LEAlgebra` is order-type monotone of type `sig.ot o`. -/
theorem interp_isOrderType (A : LEAlgebra.{u, v} sig) {s : SortTag} (o : sig.Op s) :
    IsOrderType (fun i => (sig.ot o i).toBool) (A.interp o) := by
  cases s with
  | fSort => exact (A.normalF o).isOrderType
  | gSort => exact (A.normalG o).isOrderType

/-- Coordinatewise monotonicity/antitonicity of `A.interp o` in coordinate `k`. -/
theorem interp_mono_coord (A : LEAlgebra.{u, v} sig) {s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o)) (v : Fin (sig.arity o) → A.Carrier) {x y : A.Carrier}
    (hxy : orientedLe (SortTag.fSort.act (sig.ot o k)) x y) :
    A.interp o (Function.update v k x) ≤ A.interp o (Function.update v k y) := by
  refine isOrderType_iff.mp (A.interp_isOrderType o) _ _ fun i => ?_
  by_cases hik : i = k
  · subst hik; cases hot : sig.ot o i <;> simp_all
  · cases (sig.ot o i).toBool <;> simp [Function.update_of_ne hik]

end LEAlgebra

/-- A complete normal lattice expansion for an LE-signature `sig`: a complete lattice whose
$\mathcal{F}$-operations preserve arbitrary joins (converting meets to joins in dual coordinates),
whose $\mathcal{G}$-operations preserve arbitrary meets (converting joins to meets in dual
coordinates), and which validates all primitive residuations `sig.primRes`. -/
structure CompleteLEAlgebra (sig : LESig.{u}) : Type (max u (v + 1)) where
  /-- Underlying carrier type. -/
  Carrier : Type v
  /-- Complete lattice structure on `Carrier`. -/
  completeLattice : CompleteLattice Carrier
  /-- Interpretation of primitive connectives. -/
  interp : {s : SortTag} → (o : sig.Op s) → (Fin (sig.arity o) → Carrier) → Carrier
  /-- Complete join-preservation / meet-to-join conversion for $\mathcal{F}$-connectives. -/
  completeF : ∀ (f : sig.Op .fSort) (k : Fin (sig.arity f))
    (v : Fin (sig.arity f) → Carrier) (S : Set Carrier),
    match sig.ot f k with
    | .pos =>
      interp f (Function.update v k (sSup S)) = ⨆ x ∈ S, interp f (Function.update v k x)
    | .dual =>
      interp f (Function.update v k (sInf S)) = ⨆ x ∈ S, interp f (Function.update v k x)
  /-- Complete meet-preservation / join-to-meet conversion for $\mathcal{G}$-connectives. -/
  completeG : ∀ (g : sig.Op .gSort) (k : Fin (sig.arity g))
    (v : Fin (sig.arity g) → Carrier) (S : Set Carrier),
    match sig.ot g k with
    | .pos =>
      interp g (Function.update v k (sInf S)) = ⨅ x ∈ S, interp g (Function.update v k x)
    | .dual =>
      interp g (Function.update v k (sSup S)) = ⨅ x ∈ S, interp g (Function.update v k x)
  /-- Primitive residuation / Galois adjunction for every `sig.primRes o k = some o'`. -/
  primRes_adj :
    ∀ {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
      {o' : sig.Op (OrderType.resSort s (sig.ot o k))} (h : sig.primRes o k = some o')
      (v : Fin (sig.arity o) → Carrier) (y : Carrier),
      orientedLe s (interp o v) y ↔
        orientedLe (s.act (sig.ot o k)) (v k)
          (interp o' fun i =>
            let j : Fin (sig.arity o) := i.cast (sig.primRes_arity o k o' h)
            if j = k then y else v j)

namespace CompleteLEAlgebra

variable {sig : LESig.{u}}

instance instCompleteLattice (C : CompleteLEAlgebra.{u, v} sig) :
    CompleteLattice C.Carrier := C.completeLattice

/-- Every $\mathcal{F}$-operation of a `CompleteLEAlgebra` is `F`-normal. -/
theorem normalF (C : CompleteLEAlgebra.{u, v} sig) (f : sig.Op .fSort) :
    IsNormalF (fun i => (sig.ot f i).toBool) (C.interp f) := by
  rw [isNormalF_iff]; intro k v
  cases hot : sig.ot f k <;> simp only [OrderType.toBool_pos, OrderType.toBool_dual,
    Bool.false_eq_true, ↓reduceIte] <;>
    refine ⟨by have h := C.completeF f k v ∅; rw [hot] at h; simpa using h, fun a b => ?_⟩ <;>
    (have h := C.completeF f k v {a, b};
     simpa only [hot, sSup_pair, sInf_pair, iSup_insert, iSup_singleton] using h)

/-- Every $\mathcal{G}$-operation of a `CompleteLEAlgebra` is `G`-normal. -/
theorem normalG (C : CompleteLEAlgebra.{u, v} sig) (g : sig.Op .gSort) :
    IsNormalG (fun i => (sig.ot g i).toBool) (C.interp g) := by
  rw [isNormalG_iff]; intro k v
  cases hot : sig.ot g k <;> simp only [OrderType.toBool_pos, OrderType.toBool_dual,
    Bool.false_eq_true, ↓reduceIte] <;>
    refine ⟨by have h := C.completeG g k v ∅; rw [hot] at h; simpa using h, fun a b => ?_⟩ <;>
    (have h := C.completeG g k v {a, b};
     simpa only [hot, sSup_pair, sInf_pair, iInf_insert, iInf_singleton] using h)

/-- Forgetful map from a `CompleteLEAlgebra` to its underlying `LEAlgebra`. -/
@[expose] def toLEAlgebra (C : CompleteLEAlgebra.{u, v} sig) : LEAlgebra.{u, v} sig where
  Carrier := C.Carrier
  lattice := C.completeLattice.toLattice
  boundedOrder := C.completeLattice.toBoundedOrder
  interp := C.interp
  normalF := C.normalF
  normalG := C.normalG
  primRes_adj := C.primRes_adj

/-- Every primitive operation of a `CompleteLEAlgebra` is order-type monotone. -/
theorem interp_isOrderType (C : CompleteLEAlgebra.{u, v} sig) {s : SortTag} (o : sig.Op s) :
    IsOrderType (fun i => (sig.ot o i).toBool) (C.interp o) := C.toLEAlgebra.interp_isOrderType o

/-- Coordinatewise monotonicity/antitonicity of `C.interp o` in coordinate `k`. -/
theorem interp_mono_coord (C : CompleteLEAlgebra.{u, v} sig) {s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o)) (v : Fin (sig.arity o) → C.Carrier) {x y : C.Carrier}
    (hxy : orientedLe (SortTag.fSort.act (sig.ot o k)) x y) :
    C.interp o (Function.update v k x) ≤ C.interp o (Function.update v k y) :=
  C.toLEAlgebra.interp_mono_coord o k v hxy

/-- Derived residual of any primitive connective `o` in coordinate `k` on a `CompleteLEAlgebra`. -/
def resOp (C : CompleteLEAlgebra.{u, v} sig) {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (v : Fin (sig.arity o) → C.Carrier) (y : C.Carrier) : C.Carrier :=
  match s, o, k, v, sig.ot o k with
  | .fSort, f, k, v, .pos => sSup {x : C.Carrier | C.interp f (Function.update v k x) ≤ y}
  | .fSort, f, k, v, .dual => sInf {x : C.Carrier | C.interp f (Function.update v k x) ≤ y}
  | .gSort, g, k, v, .pos => sInf {x : C.Carrier | y ≤ C.interp g (Function.update v k x)}
  | .gSort, g, k, v, .dual => sSup {x : C.Carrier | y ≤ C.interp g (Function.update v k x)}

/-- `resOp` does not depend on the `k`-th coordinate of its argument tuple `v`. -/
theorem resOp_congr (C : CompleteLEAlgebra.{u, v} sig) {s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o)) {v₁ v₂ : Fin (sig.arity o) → C.Carrier}
    (hv : ∀ i, i ≠ k → v₁ i = v₂ i) (y : C.Carrier) :
    C.resOp o k v₁ y = C.resOp o k v₂ y := by
  have hupd : ∀ x, Function.update v₁ k x = Function.update v₂ k x := fun x => funext fun i => by
    by_cases hik : i = k <;> simp [hik, hv]
  cases s <;> dsimp only [resOp] <;> cases sig.ot o k <;> simp [hupd]

/-- Unified residuation / Galois equivalence for `CompleteLEAlgebra.resOp`. -/
theorem orientedLe_interp_iff_resOp (C : CompleteLEAlgebra.{u, v} sig) {s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o)) (v : Fin (sig.arity o) → C.Carrier) (y : C.Carrier) :
    orientedLe s (C.interp o v) y ↔
      orientedLe (s.act (sig.ot o k)) (v k) (C.resOp o k v y) := by
  have hupd : Function.update v k (v k) = v := Function.update_eq_self k v
  cases s <;> cases hot : sig.ot o k <;>
    (simp only [SortTag.act_pos, SortTag.act_dual, SortTag.flip_fSort, SortTag.flip_gSort,
      orientedLe_fSort, orientedLe_gSort, resOp, hot];
     refine ⟨fun h => by first | exact le_sSup (by simpa [hupd] using h)
                                | exact sInf_le (by simpa [hupd] using h), fun h => ?_⟩;
     have hm := C.interp_mono_coord o k v (by simpa [hot] using h);
     rw [hupd] at hm;
     first
     | (have hc := C.completeF o k v {x | C.interp o (Function.update v k x) ≤ y};
        rw [hot] at hc; rw [hc] at hm; exact hm.trans (iSup₂_le fun _ hx => hx))
     | (have hc := C.completeG o k v {x | y ≤ C.interp o (Function.update v k x)};
        rw [hot] at hc; rw [hc] at hm; refine le_trans ?_ hm; exact le_iInf₂ fun _ hx => hx))

/-- Interpretation of every structural connective `so : StructOp sig s` on a `CompleteLEAlgebra`. -/
def interpStructOp (C : CompleteLEAlgebra.{u, v} sig) :
    {s : SortTag} → (so : StructOp sig s) → (Fin so.arity → C.Carrier) → C.Carrier
  | _, .prim o, v => C.interp o v
  | _, .res o k _, v => C.resOp o k v (v k)

@[simp] theorem interpStructOp_prim (C : CompleteLEAlgebra.{u, v} sig)
    {s : SortTag} (o : sig.Op s) (v : Fin (sig.arity o) → C.Carrier) :
    C.interpStructOp (.prim o) v = C.interp o v := by rfl

@[simp] theorem interpStructOp_res (C : CompleteLEAlgebra.{u, v} sig) {s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o)) (hnone : sig.primRes o k = none) (v : Fin (sig.arity o) → C.Carrier) :
    C.interpStructOp (.res o k hnone) v = C.resOp o k v (v k) := by rfl

/-- Unified residuation equivalence for `sig.resStructOp o k` on a `CompleteLEAlgebra`. -/
theorem orientedLe_interp_iff_resStructOp (C : CompleteLEAlgebra.{u, v} sig)
    {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (v : Fin (sig.arity o) → C.Carrier) (y : C.Carrier) :
    orientedLe s (C.interp o v) y ↔
      orientedLe (s.act (sig.ot o k)) (v k)
        (C.interpStructOp (sig.resStructOp o k) fun i =>
          let j : Fin (sig.arity o) := i.cast (sig.resStructOp_arity o k)
          if j = k then y else v j) := by
  cases h : sig.primRes o k with
  | some o' =>
    have aux : ∀ (so : StructOp sig (OrderType.resSort s (sig.ot o k)))
        (har : so.arity = sig.arity o), so = .prim o' →
        C.interpStructOp so (fun i =>
          let j : Fin (sig.arity o) := i.cast har; if j = k then y else v j) =
        C.interp o' (fun i =>
          let j : Fin (sig.arity o) := i.cast (sig.primRes_arity o k o' h)
          if j = k then y else v j) := by intro _ _ hEq; subst hEq; rfl
    rw [aux _ _ (sig.resStructOp_of_some o k h)]; exact C.primRes_adj o k h v y
  | none =>
    have aux : ∀ (so : StructOp sig (OrderType.resSort s (sig.ot o k)))
        (har : so.arity = sig.arity o), so = .res o k h →
        C.interpStructOp so (fun i =>
          let j : Fin (sig.arity o) := i.cast har; if j = k then y else v j) =
        C.resOp o k v y := by
      intro _ har hEq; subst hEq
      change C.resOp o k _ _ = C.resOp o k v y
      dsimp only
      have hk : (if k.cast har = k then y else v (k.cast har)) = y := by simp
      rw [hk]; exact C.resOp_congr o k (fun i hi => by simp [hi]) y
    rw [aux _ _ (sig.resStructOp_of_none o k h)]; exact C.orientedLe_interp_iff_resOp o k v y

private theorem resOp_adj_iff (C : CompleteLEAlgebra.{u, v} sig) {s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o)) (w : Fin (sig.arity o) → C.Carrier) (y u : C.Carrier) :
    orientedLe (OrderType.resSort s (sig.ot o k)) (C.resOp o k w y) u ↔
      orientedLe s (C.interp o (Function.update w k u)) y := by
  have h := C.orientedLe_interp_iff_resOp o k (Function.update w k u) y
  rw [← orientedLe_flip, OrderType.resSort_flip]
  rw [Function.update_self,
    C.resOp_congr o k (fun i hi => Function.update_of_ne hi u w) y] at h
  exact h.symm

private theorem orientedLe_eq_of_iff {L : Type v} [PartialOrder L] (t : SortTag) {a b : L}
    (h : ∀ u, orientedLe t a u ↔ orientedLe t b u) : a = b := by
  cases t
  · exact le_antisymm ((h b).mpr le_rfl) ((h a).mp le_rfl)
  · exact le_antisymm ((h a).mp le_rfl) ((h b).mpr le_rfl)

private theorem resOp_complete_self (C : CompleteLEAlgebra.{u, v} sig) {s : SortTag}
    (o : sig.Op s) (k : Fin (sig.arity o)) (ε : OrderType) (hε : sig.ot o k = ε)
    (v : Fin (sig.arity o) → C.Carrier) (S : Set C.Carrier) :
    match OrderType.resSort s ε with
    | .fSort => match ε with
      | .pos => C.resOp o k (Function.update v k (sSup S)) (sSup S) =
          ⨆ x ∈ S, C.resOp o k (Function.update v k x) x
      | .dual => C.resOp o k (Function.update v k (sInf S)) (sInf S) =
          ⨆ x ∈ S, C.resOp o k (Function.update v k x) x
    | .gSort => match ε with
      | .pos => C.resOp o k (Function.update v k (sInf S)) (sInf S) =
          ⨅ x ∈ S, C.resOp o k (Function.update v k x) x
      | .dual => C.resOp o k (Function.update v k (sSup S)) (sSup S) =
          ⨅ x ∈ S, C.resOp o k (Function.update v k x) x := by
  have hadj : ∀ w y u, orientedLe (OrderType.resSort s ε) (C.resOp o k w y) u ↔
      orientedLe s (C.interp o (Function.update w k u)) y := fun w y u => by
    rw [← hε]; exact C.resOp_adj_iff o k w y u
  cases s <;> cases ε <;>
    (simp only [OrderType.resSort_eq_act_opp, OrderType.opp_pos, OrderType.opp_dual,
      SortTag.act_pos, SortTag.act_dual, SortTag.flip_fSort, SortTag.flip_gSort] at hadj ⊢;
     first
     | (refine orientedLe_eq_of_iff .fSort fun u => ?_; rw [hadj, Function.update_idem])
     | (refine orientedLe_eq_of_iff .gSort fun u => ?_; rw [hadj, Function.update_idem]);
     simp only [orientedLe_fSort, orientedLe_gSort, le_sInf_iff, sSup_le_iff,
       iSup_le_iff, le_iInf_iff];
     exact ⟨fun h x hx => (hadj _ _ _).mpr (by simpa [Function.update_idem] using h x hx),
       fun h x hx => by simpa [Function.update_idem] using (hadj _ _ _).mp (h x hx)⟩)

private theorem resOp_complete_ne (C : CompleteLEAlgebra.{u, v} sig) {s : SortTag}
    (o : sig.Op s) {k j : Fin (sig.arity o)} (hjk : j ≠ k) (εk εj : OrderType)
    (hεk : sig.ot o k = εk) (hεj : sig.ot o j = εj)
    (v : Fin (sig.arity o) → C.Carrier) (S : Set C.Carrier) :
    match OrderType.resSort s εk with
    | .fSort => match εj.mul εk.opp with
      | .pos => C.resOp o k (Function.update v j (sSup S)) (v k) =
          ⨆ x ∈ S, C.resOp o k (Function.update v j x) (v k)
      | .dual => C.resOp o k (Function.update v j (sInf S)) (v k) =
          ⨆ x ∈ S, C.resOp o k (Function.update v j x) (v k)
    | .gSort => match εj.mul εk.opp with
      | .pos => C.resOp o k (Function.update v j (sInf S)) (v k) =
          ⨅ x ∈ S, C.resOp o k (Function.update v j x) (v k)
      | .dual => C.resOp o k (Function.update v j (sSup S)) (v k) =
          ⨅ x ∈ S, C.resOp o k (Function.update v j x) (v k) := by
  have hadj : ∀ w y u, orientedLe (OrderType.resSort s εk) (C.resOp o k w y) u ↔
      orientedLe s (C.interp o (Function.update w k u)) y := fun w y u => by
    rw [← hεk]; exact C.resOp_adj_iff o k w y u
  have hkj : k ≠ j := Ne.symm hjk
  cases s <;> cases εk <;> cases εj <;>
    (simp only [OrderType.resSort_eq_act_opp, OrderType.opp_pos, OrderType.opp_dual,
      OrderType.pos_mul, OrderType.dual_mul, SortTag.act_pos, SortTag.act_dual,
      SortTag.flip_fSort, SortTag.flip_gSort] at hadj ⊢;
     first
     | (refine orientedLe_eq_of_iff .fSort fun u => ?_; rw [hadj, Function.update_comm hjk])
     | (refine orientedLe_eq_of_iff .gSort fun u => ?_; rw [hadj, Function.update_comm hjk]);
     first
     | (have hc := C.completeF o j (Function.update v k u) S; rw [hεj] at hc; rw [hc])
     | (have hc := C.completeG o j (Function.update v k u) S; rw [hεj] at hc; rw [hc]);
     simp only [orientedLe_fSort, orientedLe_gSort, iSup_le_iff, le_iInf_iff];
     exact ⟨fun h x hx => (hadj _ _ _).mpr (by rw [Function.update_comm hjk]; exact h x hx),
       fun h x hx => by
         have hx' := (hadj _ _ _).mp (h x hx)
         rw [Function.update_comm hjk] at hx'; exact hx'⟩)

/-- Every structural operation `so : StructOp sig s` on a `CompleteLEAlgebra` is completely
join-preserving (for $\mathcal{F}$-sort) or completely meet-preserving (for $\mathcal{G}$-sort). -/
theorem interpStructOp_complete (C : CompleteLEAlgebra.{u, v} sig) {s : SortTag}
    (so : StructOp sig s) (j : Fin so.arity) (v : Fin so.arity → C.Carrier) (S : Set C.Carrier) :
    (s = .fSort → match so.ot j with
      | .pos => C.interpStructOp so (Function.update v j (sSup S)) =
          ⨆ x ∈ S, C.interpStructOp so (Function.update v j x)
      | .dual => C.interpStructOp so (Function.update v j (sInf S)) =
          ⨆ x ∈ S, C.interpStructOp so (Function.update v j x)) ∧
    (s = .gSort → match so.ot j with
      | .pos => C.interpStructOp so (Function.update v j (sInf S)) =
          ⨅ x ∈ S, C.interpStructOp so (Function.update v j x)
      | .dual => C.interpStructOp so (Function.update v j (sSup S)) =
          ⨅ x ∈ S, C.interpStructOp so (Function.update v j x)) := by
  cases so with
  | prim o =>
    exact ⟨fun hs => by subst hs; exact C.completeF o j v S,
           fun hs => by subst hs; exact C.completeG o j v S⟩
  | res o k hnone =>
    rename_i s₀
    let j' : Fin (sig.arity o) := j
    let v' : Fin (sig.arity o) → C.Carrier := v
    let f : C.Carrier → C.Carrier := fun x => C.resOp o k (Function.update v' j' x)
      (Function.update v' j' x k)
    constructor <;> intro hs <;>
      (first
      | change match OrderType.resOT (sig.ot o) k j' with
          | .pos => f (sSup S) = ⨆ x ∈ S, f x
          | .dual => f (sInf S) = ⨆ x ∈ S, f x
      | change match OrderType.resOT (sig.ot o) k j' with
          | .pos => f (sInf S) = ⨅ x ∈ S, f x
          | .dual => f (sSup S) = ⨅ x ∈ S, f x) <;>
      (dsimp only [f]; by_cases hjk : j' = k
       · rw [hjk, OrderType.resOT_self]
         cases hot : sig.ot o k <;>
           (have h := C.resOp_complete_self o k _ hot v' S; rw [hot] at hs; rw [hs] at h;
            simpa only [Function.update_self] using h)
       · have h := C.resOp_complete_ne o hjk (sig.ot o k) (sig.ot o j') rfl rfl v' S
         rw [hs] at h; rw [OrderType.resOT_ne _ hjk]
         cases hot : (sig.ot o j').mul (sig.ot o k).opp <;>
           (rw [hot] at h; simpa only [Function.update_of_ne (Ne.symm hjk)] using h))

/-- Unified residuation adjunction for `LESig.starPrimRes` on `C.interpStructOp`. -/
theorem interpStructOp_starPrimRes_adj (C : CompleteLEAlgebra.{u, v} sig) {s : SortTag}
    (so : StructOp sig s) (k : Fin (sig.star.arity so))
    {so' : sig.star.Op (OrderType.resSort s (sig.star.ot so k))}
    (h : sig.star.primRes so k = some so')
    (v : Fin (sig.star.arity so) → C.Carrier) (y : C.Carrier) :
    orientedLe s (C.interpStructOp so v) y ↔
      orientedLe (s.act (sig.star.ot so k)) (v k)
        (C.interpStructOp so' fun i =>
          let j : Fin (sig.star.arity so) := i.cast (sig.star.primRes_arity so k so' h)
          if j = k then y else v j) := by
  cases so with
  | prim o =>
    have hso' : so' = sig.resStructOp o k := by
      change some (sig.resStructOp o k) = some so' at h; exact (Option.some.inj h).symm
    subst hso'; exact C.orientedLe_interp_iff_resStructOp o k v y
  | res o k₀ hnone =>
    rename_i s₀
    have h0 := h
    let k₁ : Fin (sig.arity o) := k
    change (if hk : k₁ = k₀ then some _ else none) = some so' at h
    split_ifs at h with hk
    have hso' := (Option.some.inj h).symm
    have hcast : ∀ (s' : SortTag) (hs : s₀ = s')
        (har : (cast (congrArg (StructOp sig) hs) (.prim o)).arity =
          sig.star.arity (.res o k₀ hnone)),
        C.interpStructOp (cast (congrArg (StructOp sig) hs) (.prim o))
          (fun i => let j : Fin (sig.star.arity (.res o k₀ hnone)) := i.cast har
            if j = k then y else v j) =
        C.interp o (Function.update v k₀ y) := by
      intro _ hs har; subst hs; congr 1; funext j
      let j₀ : Fin (sig.arity o) := j; let v₀ : Fin (sig.arity o) → C.Carrier := v
      change (if j.cast har = k₁ then y else v (j.cast har)) = Function.update v₀ k₀ y j₀
      rw [show j.cast har = j₀ from Fin.ext rfl]
      split_ifs with h'
      · rw [h', hk, Function.update_self]
      · exact (Function.update_of_ne (show j₀ ≠ k₀ from fun h => h' (h.trans hk.symm)) y v₀).symm
    have hval : C.interpStructOp so' (fun i : Fin so'.arity =>
          let j : Fin (sig.star.arity (.res o k₀ hnone)) :=
            i.cast (sig.star.primRes_arity (.res o k₀ hnone) k so' h0)
          if j = k then y else v j) = C.interp o (Function.update v k₀ y) := by
      subst hso'
      refine hcast _ (by
        change s₀ = OrderType.resSort (OrderType.resSort s₀ (sig.ot o k₀))
          (OrderType.resOT (sig.ot o) k₀ k₁)
        rw [hk, OrderType.resOT_self, OrderType.resSort_resSort]) _
    rw [hval]
    have hk1 : ∀ (k' : Fin (sig.arity o)), k' = k₀ →
        (orientedLe (OrderType.resSort s₀ (sig.ot o k₀)) (C.resOp o k₀ v (v k₀)) y ↔
          orientedLe ((OrderType.resSort s₀ (sig.ot o k₀)).act
            ((StructOp.res o k₀ hnone).ot k')) (v k') (C.interp o (Function.update v k₀ y))) := by
      intro k' hk'; subst hk'
      let v' : Fin (sig.arity o) → C.Carrier := v
      have h1 := C.orientedLe_interp_iff_resOp o k' (Function.update v' k' y) (v' k')
      rw [Function.update_self,
        C.resOp_congr o k' (fun i hi => Function.update_of_ne hi y v') (v' k')] at h1
      change orientedLe (OrderType.resSort s₀ (sig.ot o k')) (C.resOp o k' v' (v' k')) y ↔
        orientedLe ((OrderType.resSort s₀ (sig.ot o k')).act
          ((StructOp.res o k' hnone).ot k')) (v' k') (C.interp o (Function.update v' k' y))
      rw [StructOp.ot_res, OrderType.act_resOT_self, orientedLe_flip,
        ← orientedLe_flip (OrderType.resSort s₀ (sig.ot o k')), OrderType.resSort_flip]
      exact h1.symm
    exact hk1 k₁ hk

/-- Canonical expansion of a `CompleteLEAlgebra sig` to a `CompleteLEAlgebra sig.star` by
interpreting every structural connective `StructOp sig` via `interpStructOp`. -/
@[expose] def toStar (C : CompleteLEAlgebra.{u, v} sig) : CompleteLEAlgebra.{u, v} sig.star where
  Carrier := C.Carrier
  completeLattice := C.completeLattice
  interp := C.interpStructOp
  completeF := fun f k v S => (C.interpStructOp_complete f k v S).1 rfl
  completeG := fun g k v S => (C.interpStructOp_complete g k v S).2 rfl
  primRes_adj := fun {_} so k {_} h v y => C.interpStructOp_starPrimRes_adj so k h v y

end CompleteLEAlgebra

/-! ### Valuation, Structural Evaluation, and Semantic Validity -/

section Semantics

variable {sig : LESig.{u}} {α β : Type w}

/-- Evaluation of a formula `φ : Formula sig α` in an `LEAlgebra sig` under valuation `val`. -/
def evalFormula (A : LEAlgebra.{u, v} sig) (val : α → A.Carrier) : Formula sig α → A.Carrier
  | .atom a => val a
  | .bot => ⊥
  | .top => ⊤
  | .and φ ψ => evalFormula A val φ ⊓ evalFormula A val ψ
  | .or φ ψ => evalFormula A val φ ⊔ evalFormula A val ψ
  | .app o args => A.interp o fun i => evalFormula A val (args i)

@[simp] theorem evalFormula_atom (A : LEAlgebra.{u, v} sig) (val : α → A.Carrier) (a : α) :
    evalFormula A val (.atom a) = val a := by rfl

@[simp] theorem evalFormula_bot (A : LEAlgebra.{u, v} sig) (val : α → A.Carrier) :
    evalFormula A val .bot = ⊥ := by rfl

@[simp] theorem evalFormula_top (A : LEAlgebra.{u, v} sig) (val : α → A.Carrier) :
    evalFormula A val .top = ⊤ := by rfl

@[simp] theorem evalFormula_and (A : LEAlgebra.{u, v} sig) (val : α → A.Carrier) (φ ψ) :
    evalFormula A val (.and φ ψ) = evalFormula A val φ ⊓ evalFormula A val ψ := by rfl

@[simp] theorem evalFormula_or (A : LEAlgebra.{u, v} sig) (val : α → A.Carrier) (φ ψ) :
    evalFormula A val (.or φ ψ) = evalFormula A val φ ⊔ evalFormula A val ψ := by rfl

@[simp] theorem evalFormula_app (A : LEAlgebra.{u, v} sig) (val : α → A.Carrier)
    {s : SortTag} (o : sig.Op s) (args : Fin (sig.arity o) → Formula sig α) :
    evalFormula A val (.app o args) = A.interp o (fun i => evalFormula A val (args i)) := by rfl

/-- Evaluation commutes with uniform formula substitution. -/
theorem evalFormula_subst (A : LEAlgebra.{u, v} sig) (val : β → A.Carrier)
    (σ : α → Formula sig β) (φ : Formula sig α) :
    evalFormula A val (φ.subst σ) = evalFormula A (fun a => evalFormula A val (σ a)) φ := by
  induction φ with
  | atom _ | bot | top => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | app _ _ ih => simp [ih]

/-- Evaluating `φ.toStar` in `C.toStar` coincides with evaluating `φ` in `C`. -/
theorem evalFormula_toStar (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.Carrier)
    (φ : Formula sig α) :
    evalFormula C.toStar.toLEAlgebra val φ.toStar = evalFormula C.toLEAlgebra val φ := by
  induction φ with
  | atom _ | bot | top =>
    simp only [Formula.toStar_atom, Formula.toStar_bot, Formula.toStar_top]; rfl
  | and _ _ ih₁ ih₂ => rw [Formula.toStar_and]; exact congrArg₂ (· ⊓ ·) ih₁ ih₂
  | or _ _ ih₁ ih₂ => rw [Formula.toStar_or]; exact congrArg₂ (· ⊔ ·) ih₁ ih₂
  | app o args ih => rw [Formula.toStar_app]; exact congrArg (C.interp o) (funext ih)

/-- Evaluation of a structure `X : Struct sig α s` in a `CompleteLEAlgebra sig`. -/
def evalStruct (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.Carrier) :
    {s : SortTag} → Struct sig α s → C.Carrier
  | _, .form _ A => evalFormula C.toLEAlgebra val A
  | _, .topHat => ⊤
  | _, .botCheck => ⊥
  | _, .op so args => C.interpStructOp so fun i => evalStruct C val (args i)

@[simp] theorem evalStruct_form (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.Carrier) (s A) :
    evalStruct C val (.form s A) = evalFormula C.toLEAlgebra val A := by rfl

@[simp] theorem evalStruct_topHat (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.Carrier) :
    evalStruct C val .topHat = ⊤ := by rfl

@[simp] theorem evalStruct_botCheck (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.Carrier) :
    evalStruct C val .botCheck = ⊥ := by rfl

@[simp] theorem evalStruct_op (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.Carrier)
    {s : SortTag} (so : StructOp sig s) (args) :
    evalStruct C val (.op so args) = C.interpStructOp so (fun i => evalStruct C val (args i)) := by
  rfl

@[simp] theorem evalStruct_cast (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.Carrier)
    {s₁ s₂ : SortTag} (h : s₁ = s₂) (X : Struct sig α s₁) :
    evalStruct C val (cast (congrArg (Struct sig α) h) X) = evalStruct C val X := by subst h; rfl

/-- Evaluation of a metastructure `M : MStruct sig s` in a `CompleteLEAlgebra sig`. -/
def evalMStruct (C : CompleteLEAlgebra.{u, v} sig) (ρ : (t : SortTag) → ℕ → C.Carrier) :
    {s : SortTag} → MStruct sig s → C.Carrier
  | _, .mvar s id => ρ s id
  | _, .op so args => C.interpStructOp so fun i => evalMStruct C ρ (args i)

@[simp] theorem evalMStruct_mvar (C : CompleteLEAlgebra.{u, v} sig) (ρ) (s : SortTag) (id : ℕ) :
    evalMStruct C ρ (.mvar s id) = ρ s id := by rfl

@[simp] theorem evalMStruct_op (C : CompleteLEAlgebra.{u, v} sig) (ρ) {s : SortTag}
    (so : StructOp sig s) (args) :
    evalMStruct C ρ (.op so args) = C.interpStructOp so (fun i => evalMStruct C ρ (args i)) := by
  rfl

/-- Evaluating an instantiated metastructure `M.inst ρ` agrees with `evalMStruct`. -/
theorem evalStruct_inst (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.Carrier)
    (ρ : (t : SortTag) → ℕ → Struct sig α t) {s : SortTag} (M : MStruct sig s) :
    evalStruct C val (M.inst ρ) = evalMStruct C (fun t id => evalStruct C val (ρ t id)) M := by
  induction M with
  | mvar _ _ => simp [MStruct.inst_mvar]
  | op _ _ ih => simp [MStruct.inst_op, ih]

/-- Formula-sequent validity `A ⊨ φ ≤ ψ` in an `LEAlgebra`. -/
def ValidFormula (A : LEAlgebra.{u, v} sig) (φ ψ : Formula sig α) : Prop :=
  ∀ val : α → A.Carrier, evalFormula A val φ ≤ evalFormula A val ψ

theorem validFormula_def (A : LEAlgebra.{u, v} sig) (φ ψ : Formula sig α) :
    ValidFormula A φ ψ = (∀ val, evalFormula A val φ ≤ evalFormula A val ψ) := by rfl

@[simp] theorem validFormula_iff {A : LEAlgebra.{u, v} sig} {φ ψ : Formula sig α} :
    ValidFormula A φ ψ ↔ ∀ val, evalFormula A val φ ≤ evalFormula A val ψ := by rfl

/-- Validity of a set of formula-sequent axioms `ax` in an `LEAlgebra`. -/
def ValidAxioms (A : LEAlgebra.{u, v} sig) (ax : Set (Formula sig α × Formula sig α)) : Prop :=
  ∀ p ∈ ax, ValidFormula A p.1 p.2

theorem validAxioms_def (A : LEAlgebra.{u, v} sig) (ax : Set (Formula sig α × Formula sig α)) :
    ValidAxioms A ax = (∀ p ∈ ax, ValidFormula A p.1 p.2) := by rfl

@[simp] theorem validAxioms_iff {A : LEAlgebra.{u, v} sig}
    {ax : Set (Formula sig α × Formula sig α)} :
    ValidAxioms A ax ↔ ∀ p ∈ ax, ValidFormula A p.1 p.2 := by rfl

/-- Structural sequent validity `C ⊨ Γ ≤ Δ` in a `CompleteLEAlgebra`. -/
def ValidSequent (C : CompleteLEAlgebra.{u, v} sig) (S : Sequent sig α) : Prop :=
  ∀ val : α → C.Carrier, evalStruct C val S.1 ≤ evalStruct C val S.2

theorem validSequent_def (C : CompleteLEAlgebra.{u, v} sig) (S : Sequent sig α) :
    ValidSequent C S = (∀ val, evalStruct C val S.1 ≤ evalStruct C val S.2) := by rfl

@[simp] theorem validSequent_iff {C : CompleteLEAlgebra.{u, v} sig} {S : Sequent sig α} :
    ValidSequent C S ↔ ∀ val, evalStruct C val S.1 ≤ evalStruct C val S.2 := by rfl

/-- Validity of an analytic structural rule `r` (quasi-inequality) in a `CompleteLEAlgebra`. -/
def ValidRule (C : CompleteLEAlgebra.{u, v} sig) (r : AnalyticStructuralRule sig) : Prop :=
  ∀ ρ : (t : SortTag) → ℕ → C.Carrier,
    (∀ i : Fin r.numPrem, evalMStruct C ρ (r.premises i).1 ≤ evalMStruct C ρ (r.premises i).2) →
    evalMStruct C ρ r.concl.1 ≤ evalMStruct C ρ r.concl.2

theorem validRule_def (C : CompleteLEAlgebra.{u, v} sig) (r : AnalyticStructuralRule sig) :
    ValidRule C r = (∀ ρ : (t : SortTag) → ℕ → C.Carrier,
      (∀ i : Fin r.numPrem, evalMStruct C ρ (r.premises i).1 ≤ evalMStruct C ρ (r.premises i).2) →
      evalMStruct C ρ r.concl.1 ≤ evalMStruct C ρ r.concl.2) := by rfl

@[simp] theorem validRule_iff {C : CompleteLEAlgebra.{u, v} sig} {r : AnalyticStructuralRule sig} :
    ValidRule C r ↔ ∀ ρ : (t : SortTag) → ℕ → C.Carrier,
      (∀ i : Fin r.numPrem, evalMStruct C ρ (r.premises i).1 ≤ evalMStruct C ρ (r.premises i).2) →
      evalMStruct C ρ r.concl.1 ≤ evalMStruct C ρ r.concl.2 := by rfl

/-- Validity of a set of analytic structural rules `RSet` in a `CompleteLEAlgebra`. -/
def ValidRuleSet (C : CompleteLEAlgebra.{u, v} sig) (RSet : Set (AnalyticStructuralRule sig)) :
    Prop := ∀ r ∈ RSet, ValidRule C r

theorem validRuleSet_def (C : CompleteLEAlgebra.{u, v} sig)
    (RSet : Set (AnalyticStructuralRule sig)) :
    ValidRuleSet C RSet = (∀ r ∈ RSet, ValidRule C r) := by rfl

@[simp] theorem validRuleSet_iff {C : CompleteLEAlgebra.{u, v} sig}
    {RSet : Set (AnalyticStructuralRule sig)} :
    ValidRuleSet C RSet ↔ ∀ r ∈ RSet, ValidRule C r := by rfl

end Semantics

/-! ### Homomorphisms and Birkhoff's H-Preservation -/

/-- A homomorphism of normal bounded lattice expansions (`LEAlgebraHom`). -/
structure LEAlgebraHom {sig : LESig.{u}} (A : LEAlgebra.{u, v} sig) (B : LEAlgebra.{u, w} sig) :
    Type (max u v w) where
  /-- Underlying carrier map. -/
  toFun : A.Carrier → B.Carrier
  /-- Preservation of binary joins. -/
  map_sup' : ∀ x y, toFun (x ⊔ y) = toFun x ⊔ toFun y
  /-- Preservation of binary meets. -/
  map_inf' : ∀ x y, toFun (x ⊓ y) = toFun x ⊓ toFun y
  /-- Preservation of bottom. -/
  map_bot' : toFun ⊥ = ⊥
  /-- Preservation of top. -/
  map_top' : toFun ⊤ = ⊤
  /-- Preservation of primitive connective interpretations. -/
  map_interp' : ∀ {s : SortTag} (o : sig.Op s) (v : Fin (sig.arity o) → A.Carrier),
    toFun (A.interp o v) = B.interp o (toFun ∘ v)

namespace LEAlgebraHom

variable {sig : LESig.{u}} {A : LEAlgebra.{u, v} sig} {B : LEAlgebra.{u, w} sig}

instance instFunLike : FunLike (LEAlgebraHom A B) A.Carrier B.Carrier where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem map_sup (h : LEAlgebraHom A B) (x y : A.Carrier) : h (x ⊔ y) = h x ⊔ h y :=
  h.map_sup' x y

@[simp] theorem map_inf (h : LEAlgebraHom A B) (x y : A.Carrier) : h (x ⊓ y) = h x ⊓ h y :=
  h.map_inf' x y

@[simp] theorem map_bot (h : LEAlgebraHom A B) : h ⊥ = ⊥ := h.map_bot'

@[simp] theorem map_top (h : LEAlgebraHom A B) : h ⊤ = ⊤ := h.map_top'

@[simp] theorem map_interp (h : LEAlgebraHom A B) {s : SortTag} (o : sig.Op s)
    (v : Fin (sig.arity o) → A.Carrier) : h (A.interp o v) = B.interp o (h ∘ v) := h.map_interp' o v

/-- Every `LEAlgebraHom` is order-preserving. -/
theorem map_le (h : LEAlgebraHom A B) {x y : A.Carrier} (hxy : x ≤ y) : h x ≤ h y := by
  rw [← inf_eq_left] at hxy ⊢; rw [← h.map_inf, hxy]

/-- Every `LEAlgebraHom` commutes with formula evaluation. -/
theorem map_evalFormula {α : Type*} (h : LEAlgebraHom A B) (val : α → A.Carrier)
    (φ : Formula sig α) : h (evalFormula A val φ) = evalFormula B (h ∘ val) φ := by
  induction φ with
  | atom _ => rfl
  | bot => exact h.map_bot
  | top => exact h.map_top
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | app _ _ ih => simp only [evalFormula_app, h.map_interp]; congr 1; funext i; exact ih i

/-- Birkhoff's H-preservation: surjective `LEAlgebra` homomorphisms preserve validity of formula
inequalities. -/
theorem validFormula_of_surjective {α : Type*} (h : LEAlgebraHom A B)
    (hsurj : Function.Surjective h) {φ ψ : Formula sig α} (hval : ValidFormula A φ ψ) :
    ValidFormula B φ ψ := by
  intro valB
  choose valA hvalA using fun a => hsurj (valB a)
  have hcomp : (h ∘ valA) = valB := funext hvalA
  rw [← hcomp, ← h.map_evalFormula valA φ, ← h.map_evalFormula valA ψ]
  exact h.map_le (hval valA)

/-- Surjective `LEAlgebra` homomorphisms preserve validity of axiom sets. -/
theorem validAxioms_of_surjective {α : Type*} (h : LEAlgebraHom A B)
    (hsurj : Function.Surjective h) {ax : Set (Formula sig α × Formula sig α)}
    (hval : ValidAxioms A ax) : ValidAxioms B ax :=
  fun p hp => h.validFormula_of_surjective hsurj (hval p hp)

end LEAlgebraHom

/-! ### Soundness of $\mathbf{L}_{\mathrm{LE}}$ and $\mathbf{D.LE}$ -/

section Soundness

variable {sig : LESig.{u}} {α : Type w}

private theorem evalFormula_ite_eq_update (A : LEAlgebra.{u, v} sig) (val : α → A.Carrier)
    {n : ℕ} (k : Fin n) (args : Fin n → Formula sig α) (χ : Formula sig α) :
    (fun i => evalFormula A val (if i = k then χ else args i)) =
      Function.update (fun i => evalFormula A val (args i)) k (evalFormula A val χ) :=
  funext fun i => by by_cases hik : i = k <;> simp [hik]

private theorem evalFormula_cast_ite (A : LEAlgebra.{u, v} sig) (val : α → A.Carrier)
    {n m : ℕ} (h : m = n) (k : Fin n) (args : Fin n → Formula sig α) (ψ : Formula sig α) :
    (fun i : Fin m =>
      let j : Fin n := i.cast h
      if j = k then evalFormula A val ψ else evalFormula A val (args j)) =
    (fun i : Fin m =>
      evalFormula A val (let j : Fin n := i.cast h; if j = k then ψ else args j)) :=
  funext fun i => by dsimp only; split_ifs <;> rfl

/-- Algebraic soundness of $\mathbf{L}_{\mathrm{LE}}$: every derivable sequent `φ ⊢ ψ` in
`LELogicDeriv sig ax` is valid in every `LEAlgebra sig` validating `ax`. -/
theorem leLogicDeriv_sound {ax : Set (Formula sig α × Formula sig α)} {φ ψ : Formula sig α}
    (hd : LELogicDeriv sig ax φ ψ) (A : LEAlgebra.{u, v} sig) (hax : ValidAxioms A ax) :
    ValidFormula A φ ψ := by
  induction hd with
  | axMem hmem => exact hax _ hmem
  | subst σ _ ih =>
    intro val; simpa only [evalFormula_subst] using ih (fun a => evalFormula A val (σ a))
  | refl _ => intro _; exact le_rfl
  | trans _ _ ih₁ ih₂ => intro val; exact (ih₁ val).trans (ih₂ val)
  | botL _ => intro _; exact bot_le
  | topR _ => intro _; exact le_top
  | andL₁ _ _ => intro _; exact inf_le_left
  | andL₂ _ _ => intro _; exact inf_le_right
  | andR _ _ ih₁ ih₂ => intro val; exact le_inf (ih₁ val) (ih₂ val)
  | orR₁ _ _ => intro _; exact le_sup_left
  | orR₂ _ _ => intro _; exact le_sup_right
  | orL _ _ ih₁ ih₂ => intro val; exact sup_le (ih₁ val) (ih₂ val)
  | appBot f k args =>
    intro val; simp only [evalFormula_app, evalFormula_bot, evalFormula_ite_eq_update]
    cases hot : sig.ot f k <;> exact le_of_eq (by
      first | exact (A.normalF f).map_bot_pos (k := k) (by simp [hot]) _
            | exact (A.normalF f).map_top_neg (k := k) (by simp [hot]) _)
  | appOr f k args φ ψ =>
    intro val; simp only [evalFormula_app, evalFormula_or, evalFormula_ite_eq_update]
    cases hot : sig.ot f k <;> exact le_of_eq (by
      first | exact (A.normalF f).map_sup_pos (k := k) (by simp [hot]) _ _ _
            | exact (A.normalF f).map_inf_neg (k := k) (by simp [hot]) _ _ _)
  | appTop g k args =>
    intro val; simp only [evalFormula_app, evalFormula_top, evalFormula_ite_eq_update]
    cases hot : sig.ot g k <;> exact Eq.ge (by
      first | exact (A.normalG g).map_top_pos (k := k) (by simp [hot]) _
            | exact (A.normalG g).map_bot_neg (k := k) (by simp [hot]) _)
  | appAnd g k args φ ψ =>
    intro val; simp only [evalFormula_app, evalFormula_and, evalFormula_ite_eq_update]
    cases hot : sig.ot g k <;> exact Eq.ge (by
      first | exact (A.normalG g).map_inf_pos (k := k) (by simp [hot]) _ _ _
            | exact (A.normalG g).map_sup_neg (k := k) (by simp [hot]) _ _ _)
  | appMono o k args _ ih =>
    intro val; simp only [evalFormula_app, evalFormula_ite_eq_update]
    refine A.interp_mono_coord o k (fun i => evalFormula A val (args i)) ?_
    cases hot : sig.ot o k <;> simpa [hot] using ih val
  | @resFwd s o k o' hres args ψ _ ih =>
    intro val
    have hconcl := (A.primRes_adj o k hres (fun i => evalFormula A val (args i))
      (evalFormula A val ψ)).mp (by cases s <;> simpa using ih val)
    rw [evalFormula_cast_ite A val (sig.primRes_arity o k o' hres) k args ψ] at hconcl
    cases hst : s.act (sig.ot o k) <;> simpa [hst] using hconcl
  | @resBwd s o k o' hres args ψ _ ih =>
    intro val
    have hprem : orientedLe (s.act (sig.ot o k)) (evalFormula A val (args k))
        (A.interp o' fun i : Fin (sig.arity o') =>
          let j : Fin (sig.arity o) := i.cast (sig.primRes_arity o k o' hres)
          if j = k then evalFormula A val ψ else evalFormula A val (args j)) := by
      rw [evalFormula_cast_ite A val (sig.primRes_arity o k o' hres) k args ψ]
      cases hst : s.act (sig.ot o k) <;> simpa [hst] using ih val
    have hconcl := (A.primRes_adj o k hres (fun i => evalFormula A val (args i))
      (evalFormula A val ψ)).mpr hprem
    cases s <;> simpa using hconcl

private theorem evalStruct_mkOrientedSeq_le (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.Carrier)
    {h : SortTag} (X : Struct sig α h) (Y : Struct sig α h.flip) :
    evalStruct C val (mkOrientedSeq X Y).1 ≤ evalStruct C val (mkOrientedSeq X Y).2 ↔
      orientedLe h (evalStruct C val X) (evalStruct C val Y) := by cases h <;> rfl

private theorem evalStruct_resArgs (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.Carrier)
    {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (Y : Struct sig α s.flip) (i : Fin (sig.resStructOp o k).arity) :
    evalStruct C val (resArgs o k args Y i) =
      (let j : Fin (sig.arity o) := i.cast (sig.resStructOp_arity o k)
       if j = k then evalStruct C val Y else evalStruct C val (args j)) := by
  dsimp only
  have hot := sig.resStructOp_ot o k (i.cast (sig.resStructOp_arity o k))
  rw [Fin.cast_cast, Fin.cast_eq_self] at hot
  by_cases h : i.cast (sig.resStructOp_arity o k) = k
  · have hty : (OrderType.resSort s (sig.ot o k)).act ((sig.resStructOp o k).ot i) = s.flip := by
      rw [hot, h, OrderType.act_resOT_self]
    have heq : resArgs o k args Y i = cast (congrArg (Struct sig α) hty.symm) Y :=
      eq_of_heq ((resArgs_heq_self o k args Y i (congrArg Fin.val h)).trans (cast_heq _ Y).symm)
    rw [heq, evalStruct_cast C val hty.symm Y, ite_eq_left_iff.mpr fun hc => absurd h hc]
  · have hty : (OrderType.resSort s (sig.ot o k)).act ((sig.resStructOp o k).ot i) =
        s.act (sig.ot o (i.cast (sig.resStructOp_arity o k))) := by
      rw [hot, OrderType.act_resOT_ne s (sig.ot o) h]
    have heq : resArgs o k args Y i =
        cast (congrArg (Struct sig α) hty.symm) (args (i.cast (sig.resStructOp_arity o k))) :=
      eq_of_heq ((resArgs_heq_ne o k args Y i (fun hv => h (Fin.ext hv))).trans (cast_heq _ _).symm)
    rw [heq, evalStruct_cast C val hty.symm _, ite_eq_right_iff.mpr fun hc => absurd hc h]

/-- Every single display step preserves and reflects sequent satisfaction in any
`CompleteLEAlgebra`. -/
theorem displayStep_sound (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.Carrier)
    {S₁ S₂ : Sequent sig α} (h : DisplayStep sig α S₁ S₂) :
    evalStruct C val S₁.1 ≤ evalStruct C val S₁.2 ↔
      evalStruct C val S₂.1 ≤ evalStruct C val S₂.2 := by
  have hstep : ∀ {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
      (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
      (Y : Struct sig α s.flip),
      orientedLe s (C.interp o fun i => evalStruct C val (args i)) (evalStruct C val Y) ↔
        orientedLe (s.act (sig.ot o k)) (evalStruct C val (args k))
          (evalStruct C val (.op (sig.resStructOp o k) (resArgs o k args Y))) := by
    intro _ o k args Y
    have h2 : evalStruct C val (.op (sig.resStructOp o k) (resArgs o k args Y)) =
        C.interpStructOp (sig.resStructOp o k) (fun i =>
          let j : Fin (sig.arity o) := i.cast (sig.resStructOp_arity o k)
          if j = k then evalStruct C val Y else evalStruct C val (args j)) := by
      rw [evalStruct_op]; congr 1; funext i; exact evalStruct_resArgs C val o k args Y i
    exact (C.orientedLe_interp_iff_resStructOp o k _ _).trans
      (iff_of_eq (congrArg (orientedLe _ _) h2.symm))
  cases h with
  | fwd o k args Y =>
    rw [evalStruct_mkOrientedSeq_le, evalStruct_mkOrientedSeq_le]; exact hstep o k args Y
  | bwd o k args Y =>
    rw [evalStruct_mkOrientedSeq_le, evalStruct_mkOrientedSeq_le]; exact (hstep o k args Y).symm

/-- Display equivalence preserves and reflects sequent satisfaction in any `CompleteLEAlgebra`. -/
theorem displayEquiv_sound (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.Carrier)
    {S₁ S₂ : Sequent sig α} (h : DisplayEquiv sig α S₁ S₂) :
    evalStruct C val S₁.1 ≤ evalStruct C val S₁.2 ↔
      evalStruct C val S₂.1 ≤ evalStruct C val S₂.2 := by
  rw [displayEquiv_def] at h
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans (displayStep_sound C val hstep)

private theorem orientedLe_fSort_act_iff {β : Type*} [LE β] (ε : OrderType) (a b : β) :
    orientedLe (SortTag.fSort.act ε) a b ↔ (if ε.toBool = true then a ≤ b else b ≤ a) := by
  cases ε <;> simp

private theorem orientedLe_gSort_act_iff {β : Type*} [LE β] (ε : OrderType) (a b : β) :
    orientedLe (SortTag.gSort.act ε) a b ↔ (if ε.toBool = true then b ≤ a else a ≤ b) := by
  cases ε <;> simp

/-- Algebraic soundness of $\mathbf{D.LE} + R$: every derivable sequent in `DisplayDeriv sig RSet`
is valid in every `CompleteLEAlgebra sig` validating `RSet`. -/
theorem displayDeriv_sound {RSet : Set (AnalyticStructuralRule sig)} {S : Sequent sig α}
    (d : DisplayDeriv sig RSet α S) (C : CompleteLEAlgebra.{u, v} sig) (hR : ValidRuleSet C RSet) :
    ValidSequent C S := by
  induction d with
  | idAtom _ => intro _; exact le_rfl
  | display h _ ih => intro val; exact (displayStep_sound C val h).mp (ih val)
  | topHatW _ _ ih => intro val; exact le_top.trans (ih val)
  | botCheckW _ _ ih => intro val; exact (ih val).trans bot_le
  | topL _ ih | botR _ ih | fL _ _ _ ih | gR _ _ _ ih => intro val; exact ih val
  | topR _ => intro _; exact le_top
  | botL _ => intro _; exact bot_le
  | andL₁ _ _ ih => intro val; exact inf_le_left.trans (ih val)
  | andL₂ _ _ ih => intro val; exact inf_le_right.trans (ih val)
  | andR _ _ ih₁ ih₂ => intro val; exact le_inf (ih₁ val) (ih₂ val)
  | orL _ _ ih₁ ih₂ => intro val; exact sup_le (ih₁ val) (ih₂ val)
  | orR₁ _ _ ih => intro val; exact (ih val).trans le_sup_left
  | orR₂ _ _ ih => intro val; exact (ih val).trans le_sup_right
  | fR f A Ξ _ ih =>
    intro val; dsimp only [evalStruct, evalFormula, CompleteLEAlgebra.interpStructOp]
    refine isOrderType_iff.mp (C.interp_isOrderType f) _ _ fun i => ?_
    exact (orientedLe_fSort_act_iff (sig.ot f i) _ _).mp
      ((evalStruct_mkOrientedSeq_le C val (Ξ i) (.form _ (A i))).mp (ih i val))
  | gL g A Ξ _ ih =>
    intro val; dsimp only [evalStruct, evalFormula, CompleteLEAlgebra.interpStructOp]
    refine isOrderType_iff.mp (C.interp_isOrderType g) _ _ fun i => ?_
    exact (orientedLe_gSort_act_iff (sig.ot g i) _ _).mp
      ((evalStruct_mkOrientedSeq_le C val (Ξ i) (.form _ (A i))).mp (ih i val))
  | rule r hr ρ _ ih =>
    intro val; rcases hc : r.concl with ⟨c₁, c₂⟩
    simp only [MSequent.inst_mk, evalStruct_inst]
    have hprem : ∀ i : Fin r.numPrem,
        evalMStruct C (fun t id => evalStruct C val (ρ t id)) (r.premises i).1 ≤
          evalMStruct C (fun t id => evalStruct C val (ρ t id)) (r.premises i).2 := fun i => by
      have hi := ih i val; rcases hp : r.premises i with ⟨p₁, p₂⟩
      rw [hp, MSequent.inst_mk] at hi; simpa only [evalStruct_inst] using hi
    have hr' := hR r hr (fun t id => evalStruct C val (ρ t id)) hprem
    rwa [hc] at hr'
  | cut _ _ _ ih₁ ih₂ => intro val; exact (ih₁ val).trans (ih₂ val)

/-- Soundness of `Provable` in every `CompleteLEAlgebra` validating `RSet`. -/
theorem provable_sound {RSet : Set (AnalyticStructuralRule sig)} {S : Sequent sig α}
    (h : Provable sig RSet α S) (C : CompleteLEAlgebra.{u, v} sig) (hR : ValidRuleSet C RSet) :
    ValidSequent C S := by rcases h with ⟨d⟩; exact displayDeriv_sound d C hR

/-- Soundness of cut-free derivations in every `CompleteLEAlgebra` validating `RSet`. -/
theorem cutFreeDeriv_sound {RSet : Set (AnalyticStructuralRule sig)} {S : Sequent sig α}
    (d : CutFreeDeriv sig RSet α S) (C : CompleteLEAlgebra.{u, v} sig) (hR : ValidRuleSet C RSet) :
    ValidSequent C S := displayDeriv_sound d.toDisplayDeriv C hR

end Soundness

/-! ### Lindenbaum–Tarski Algebra and Completeness of $\mathbf{L}_{\mathrm{LE}}$ -/

section Lindenbaum

variable {sig : LESig.{u}} {α : Type w}

/-- Provable interderivability setoid on `Formula sig α` for `LELogicDeriv sig ax`. -/
def lindenbaumSetoid (sig : LESig.{u}) {α : Type w}
    (ax : Set (Formula sig α × Formula sig α)) : Setoid (Formula sig α) where
  r φ ψ := LELogicDeriv sig ax φ ψ ∧ LELogicDeriv sig ax ψ φ
  iseqv := ⟨fun φ => ⟨.refl φ, .refl φ⟩, fun h => ⟨h.2, h.1⟩,
    fun h₁ h₂ => ⟨.trans h₁.1 h₂.1, .trans h₂.2 h₁.2⟩⟩

private theorem leLogicDeriv_app_mono_all {ax : Set (Formula sig α × Formula sig α)}
    {s : SortTag} (o : sig.Op s) {φs ψs : Fin (sig.arity o) → Formula sig α}
    (h : ∀ i, orientedFormulaDeriv (LELogicDeriv sig ax) (SortTag.fSort.act (sig.ot o i))
      (φs i) (ψs i)) : LELogicDeriv sig ax (.app o φs) (.app o ψs) := by
  let mix : ℕ → Fin (sig.arity o) → Formula sig α := fun m i => if i.val < m then ψs i else φs i
  have hstep : ∀ m ≤ sig.arity o, LELogicDeriv sig ax (.app o φs) (.app o (mix m)) := by
    intro m hm
    induction m with
    | zero => rw [show mix 0 = φs from funext fun i => by simp [mix]]; exact .refl _
    | succ m ih =>
      let k : Fin (sig.arity o) := ⟨m, Nat.lt_of_succ_le hm⟩
      have hm1 : (fun i => if i = k then φs k else mix m i) = mix m := funext fun i => by
        by_cases hik : i = k
        · subst hik; simp [mix, k]
        · simp [hik]
      have hm2 : (fun i => if i = k then ψs k else mix m i) = mix (m + 1) := funext fun i => by
        by_cases hik : i = k
        · subst hik; simp [mix, k]
        · have hne : i.val ≠ m := fun hv => hik (Fin.ext hv)
          simp [hik, mix, Nat.lt_succ_iff, le_iff_lt_or_eq, hne]
      refine .trans (ih (Nat.le_of_succ_le hm)) ?_
      rw [← hm1, ← hm2]; exact .appMono o k (mix m) (h k)
  rw [← show mix (sig.arity o) = ψs from funext fun i => by simp [mix, i.isLt]]
  exact hstep (sig.arity o) le_rfl

private abbrev LindQ (sig : LESig.{u}) {α : Type w} (ax : Set (Formula sig α × Formula sig α)) :=
  Quotient (lindenbaumSetoid sig ax)

private def lindMk {ax : Set (Formula sig α × Formula sig α)} (φ : Formula sig α) :
    LindQ sig ax := Quotient.mk (lindenbaumSetoid sig ax) φ

private noncomputable def lindOut {ax : Set (Formula sig α × Formula sig α)} (x : LindQ sig ax) :
    Formula sig α := Quotient.out (s := lindenbaumSetoid sig ax) x

private theorem lindMk_out {ax : Set (Formula sig α × Formula sig α)} (x : LindQ sig ax) :
    lindMk (ax := ax) (lindOut x) = x := Quotient.out_eq x

private def lindLe {ax : Set (Formula sig α × Formula sig α)} :
    LindQ sig ax → LindQ sig ax → Prop :=
  Quotient.lift₂ (LELogicDeriv sig ax) fun _ _ _ _ h₁ h₂ =>
    propext ⟨fun h => .trans h₁.2 (.trans h h₂.1), fun h => .trans h₁.1 (.trans h h₂.2)⟩

private def lindSup {ax : Set (Formula sig α × Formula sig α)} :
    LindQ sig ax → LindQ sig ax → LindQ sig ax :=
  Quotient.lift₂ (fun φ ψ => lindMk (.or φ ψ)) fun _ _ _ _ h₁ h₂ => Quotient.sound
    ⟨.orL (.trans h₁.1 (.orR₁ _ _)) (.trans h₂.1 (.orR₂ _ _)),
     .orL (.trans h₁.2 (.orR₁ _ _)) (.trans h₂.2 (.orR₂ _ _))⟩

private def lindInf {ax : Set (Formula sig α × Formula sig α)} :
    LindQ sig ax → LindQ sig ax → LindQ sig ax :=
  Quotient.lift₂ (fun φ ψ => lindMk (.and φ ψ)) fun _ _ _ _ h₁ h₂ => Quotient.sound
    ⟨.andR (.trans (.andL₁ _ _) h₁.1) (.trans (.andL₂ _ _) h₂.1),
     .andR (.trans (.andL₁ _ _) h₁.2) (.trans (.andL₂ _ _) h₂.2)⟩

@[instance_reducible] private def lindLattice (sig : LESig.{u}) {α : Type w}
    (ax : Set (Formula sig α × Formula sig α)) : Lattice (LindQ sig ax) where
  le := lindLe
  le_refl x := Quotient.inductionOn x fun φ => .refl φ
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ h₁ h₂ => .trans h₁ h₂
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h₁ h₂ => Quotient.sound ⟨h₁, h₂⟩
  sup := lindSup
  le_sup_left x y := Quotient.inductionOn₂ x y fun φ ψ => .orR₁ φ ψ
  le_sup_right x y := Quotient.inductionOn₂ x y fun φ ψ => .orR₂ φ ψ
  sup_le x y z := Quotient.inductionOn₃ x y z fun _ _ _ h₁ h₂ => .orL h₁ h₂
  inf := lindInf
  inf_le_left x y := Quotient.inductionOn₂ x y fun φ ψ => .andL₁ φ ψ
  inf_le_right x y := Quotient.inductionOn₂ x y fun φ ψ => .andL₂ φ ψ
  le_inf x y z := Quotient.inductionOn₃ x y z fun _ _ _ h₁ h₂ => .andR h₁ h₂

@[instance_reducible] private def lindBoundedOrder (sig : LESig.{u}) {α : Type w}
    (ax : Set (Formula sig α × Formula sig α)) :
    @BoundedOrder (LindQ sig ax) (lindLattice sig ax).toLE :=
  let _ := lindLattice sig ax
  { bot := lindMk .bot, bot_le := fun x => Quotient.inductionOn x fun φ => .botL φ,
    top := lindMk .top, le_top := fun x => Quotient.inductionOn x fun φ => .topR φ }

private noncomputable def lindInterp {ax : Set (Formula sig α × Formula sig α)}
    {s : SortTag} (o : sig.Op s) (v : Fin (sig.arity o) → LindQ sig ax) : LindQ sig ax :=
  lindMk (.app o fun i => lindOut (v i))

private theorem lindInterp_mk {ax : Set (Formula sig α × Formula sig α)}
    {s : SortTag} (o : sig.Op s) (φs : Fin (sig.arity o) → Formula sig α) :
    lindInterp (ax := ax) o (fun i => lindMk (φs i)) = lindMk (.app o φs) :=
  Quotient.sound
    ⟨leLogicDeriv_app_mono_all o fun i => by
       have hi := Quotient.exact (lindMk_out (lindMk (ax := ax) (φs i)))
       cases sig.ot o i <;> [exact hi.1; exact hi.2],
     leLogicDeriv_app_mono_all o fun i => by
       have hi := Quotient.exact (lindMk_out (lindMk (ax := ax) (φs i)))
       cases sig.ot o i <;> [exact hi.2; exact hi.1]⟩

private theorem lindInterp_update_mk {ax : Set (Formula sig α × Formula sig α)}
    {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (v : Fin (sig.arity o) → LindQ sig ax) (χ : Formula sig α) :
    lindInterp (ax := ax) o (Function.update v k (lindMk χ)) =
      lindMk (.app o fun i => if i = k then χ else lindOut (v i)) := by
  have h : Function.update v k (lindMk χ) = fun i => lindMk (if i = k then χ else lindOut (v i)) :=
    funext fun i => by by_cases hik : i = k <;> simp [hik, lindMk_out]
  rw [h, lindInterp_mk]

/-- The Lindenbaum–Tarski `LEAlgebra` of `LELogicDeriv sig ax`. -/
noncomputable def LindenbaumAlg (sig : LESig.{u}) {α : Type w}
    (ax : Set (Formula sig α × Formula sig α)) : LEAlgebra.{u, max u w} sig where
  Carrier := LindQ sig ax
  lattice := lindLattice sig ax
  boundedOrder := lindBoundedOrder sig ax
  interp := lindInterp
  normalF := fun f => by
    let _ := lindLattice sig ax; let _ := lindBoundedOrder sig ax
    rw [isNormalF_iff]; intro k v
    let φs : Fin (sig.arity f) → Formula sig α := fun i => lindOut (v i)
    cases hot : sig.ot f k <;>
      simp only [OrderType.toBool_pos, OrderType.toBool_dual, Bool.false_eq_true, ↓reduceIte] <;>
      refine ⟨?_, fun a b => ?_⟩
    all_goals first
    | (change lindInterp f (Function.update v k (lindMk _)) = lindMk .bot
       rw [lindInterp_update_mk]
       have h := LELogicDeriv.appBot (ax := ax) f k φs; rw [hot] at h
       exact Quotient.sound ⟨h, .botL _⟩)
    | (rw [← lindMk_out a, ← lindMk_out b]
       change lindInterp f (Function.update v k (lindMk _)) = lindSup _ _
       rw [lindInterp_update_mk, lindInterp_update_mk, lindInterp_update_mk]
       have h := LELogicDeriv.appOr (ax := ax) f k φs (lindOut a) (lindOut b); rw [hot] at h
       exact Quotient.sound ⟨h,
         .orL (.appMono f k φs (by first | simpa [hot] using LELogicDeriv.orR₁ _ _
                                         | simpa [hot] using LELogicDeriv.andL₁ _ _))
              (.appMono f k φs (by first | simpa [hot] using LELogicDeriv.orR₂ _ _
                                         | simpa [hot] using LELogicDeriv.andL₂ _ _))⟩)
  normalG := fun g => by
    let _ := lindLattice sig ax; let _ := lindBoundedOrder sig ax
    rw [isNormalG_iff]; intro k v
    let φs : Fin (sig.arity g) → Formula sig α := fun i => lindOut (v i)
    cases hot : sig.ot g k <;>
      simp only [OrderType.toBool_pos, OrderType.toBool_dual, Bool.false_eq_true, ↓reduceIte] <;>
      refine ⟨?_, fun a b => ?_⟩
    all_goals first
    | (change lindInterp g (Function.update v k (lindMk _)) = lindMk .top
       rw [lindInterp_update_mk]
       have h := LELogicDeriv.appTop (ax := ax) g k φs; rw [hot] at h
       exact Quotient.sound ⟨.topR _, h⟩)
    | (rw [← lindMk_out a, ← lindMk_out b]
       change lindInterp g (Function.update v k (lindMk _)) = lindInf _ _
       rw [lindInterp_update_mk, lindInterp_update_mk, lindInterp_update_mk]
       have h := LELogicDeriv.appAnd (ax := ax) g k φs (lindOut a) (lindOut b); rw [hot] at h
       exact Quotient.sound
         ⟨.andR (.appMono g k φs (by first | simpa [hot] using LELogicDeriv.andL₁ _ _
                                           | simpa [hot] using LELogicDeriv.orR₁ _ _))
                (.appMono g k φs (by first | simpa [hot] using LELogicDeriv.andL₂ _ _
                                           | simpa [hot] using LELogicDeriv.orR₂ _ _)), h⟩)
  primRes_adj := by
    intro s o k o' h v y
    let _ := lindLattice sig ax
    let φs : Fin (sig.arity o) → Formula sig α := fun i => lindOut (v i)
    let ψ : Formula sig α := lindOut y
    have hv : v = fun i => lindMk (φs i) := funext fun i => (lindMk_out (v i)).symm
    have hfun : (fun i : Fin (sig.arity o') =>
        let j : Fin (sig.arity o) := i.cast (sig.primRes_arity o k o' h);
        if j = k then y else v j) =
      (fun i : Fin (sig.arity o') =>
        lindMk (let j : Fin (sig.arity o) := i.cast (sig.primRes_arity o k o' h);
          if j = k then ψ else φs j)) := by
      funext i; dsimp only; split_ifs <;> simp [hv, ψ, lindMk_out]
    rw [hfun, lindInterp_mk, ← lindMk_out y, hv, lindInterp_mk]
    refine ⟨fun hle => ?_, fun hle => ?_⟩
    · have hres := LELogicDeriv.resFwd o k h φs ψ (by cases s <;> exact hle)
      cases hst : s.act (sig.ot o k) <;> (rw [hst] at hres; exact hres)
    · have hres := LELogicDeriv.resBwd o k h φs ψ
        (by cases hst : s.act (sig.ot o k) <;> (rw [hst] at hle; exact hle))
      cases s <;> exact hres

/-- Canonical quotient map `Formula sig α → (LindenbaumAlg sig ax).Carrier`. -/
def lindenbaumMk {ax : Set (Formula sig α × Formula sig α)} (φ : Formula sig α) :
    (LindenbaumAlg sig ax).Carrier := lindMk φ

/-- Order on `LindenbaumAlg sig ax` coincides with derivability in `LELogicDeriv sig ax`. -/
@[simp] theorem lindenbaumMk_le_iff {ax : Set (Formula sig α × Formula sig α)}
    {φ ψ : Formula sig α} :
    lindenbaumMk (ax := ax) φ ≤ lindenbaumMk (ax := ax) ψ ↔ LELogicDeriv sig ax φ ψ := by rfl

/-- Canonical atomic valuation into `LindenbaumAlg sig ax`. -/
def lindenbaumVal (sig : LESig.{u}) {α : Type w}
    (ax : Set (Formula sig α × Formula sig α)) : α → (LindenbaumAlg sig ax).Carrier :=
  fun a => lindenbaumMk (.atom a)

/-- Evaluating a formula under `lindenbaumVal` returns its equivalence class `lindenbaumMk φ`. -/
theorem evalFormula_lindenbaumVal (ax : Set (Formula sig α × Formula sig α)) (φ : Formula sig α) :
    evalFormula (LindenbaumAlg sig ax) (lindenbaumVal sig ax) φ = lindenbaumMk φ := by
  induction φ with
  | atom _ | bot | top => rfl
  | and _ _ ih₁ ih₂ => rw [evalFormula_and, ih₁, ih₂]; rfl
  | or _ _ ih₁ ih₂ => rw [evalFormula_or, ih₁, ih₂]; rfl
  | app o args ih =>
    rw [evalFormula_app, show (fun i => evalFormula (LindenbaumAlg sig ax) (lindenbaumVal sig ax)
      (args i)) = (fun i => lindenbaumMk (args i)) from funext ih]; exact lindInterp_mk o args

/-- `LindenbaumAlg sig ax` validates every axiom in `ax` under all valuations. -/
theorem validAxioms_lindenbaumAlg (sig : LESig.{u}) {α : Type w}
    (ax : Set (Formula sig α × Formula sig α)) : ValidAxioms (LindenbaumAlg sig ax) ax := by
  intro p hp val
  let σ : α → Formula sig α := fun a => lindOut (val a)
  have hval : val = fun a => evalFormula (LindenbaumAlg sig ax) (lindenbaumVal sig ax) (σ a) :=
    funext fun a => by rw [evalFormula_lindenbaumVal]; exact (lindMk_out (val a)).symm
  rw [hval, ← evalFormula_subst, ← evalFormula_subst,
    evalFormula_lindenbaumVal, evalFormula_lindenbaumVal, lindenbaumMk_le_iff]
  exact .subst σ (.axMem hp)

/-- Algebraic soundness and completeness of `LELogicDeriv sig ax` with respect to `LEAlgebra`. -/
theorem leLogicDeriv_iff_validFormula {ax : Set (Formula sig α × Formula sig α)}
    {φ ψ : Formula sig α} :
    LELogicDeriv sig ax φ ψ ↔
      ∀ (A : LEAlgebra.{u, max u w} sig), ValidAxioms A ax → ValidFormula A φ ψ := by
  refine ⟨fun hd A hax => leLogicDeriv_sound hd A hax, fun h => ?_⟩
  have hval := h (LindenbaumAlg sig ax) (validAxioms_lindenbaumAlg sig ax) (lindenbaumVal sig ax)
  simpa only [evalFormula_lindenbaumVal, lindenbaumMk_le_iff] using hval

end Lindenbaum

/-! ### Canonical Extension Functor on Normal LE-Algebras -/

section CanonicalExt

variable {sig : LESig.{u}}

private theorem sigmaExt_cast {L : Type v} [Lattice L] {n m : ℕ} (h : n = m)
    (ε : Fin n → Bool) (f : (Fin n → L) → L) (v : Fin n → Order.CanonicalExtension L) :
    sigmaExt ε f v = sigmaExt (fun i : Fin m => ε (i.cast h.symm))
      (fun w => f (fun i => w (i.cast h))) (fun i : Fin m => v (i.cast h.symm)) := by subst h; rfl

private theorem piExt_cast {L : Type v} [Lattice L] {n m : ℕ} (h : n = m)
    (ε : Fin n → Bool) (g : (Fin n → L) → L) (v : Fin n → Order.CanonicalExtension L) :
    piExt ε g v = piExt (fun i : Fin m => ε (i.cast h.symm))
      (fun w => g (fun i => w (i.cast h))) (fun i : Fin m => v (i.cast h.symm)) := by subst h; rfl

private theorem isOrderType_cast {L : Type v} [LE L] {n m : ℕ} (h : n = m)
    {ε : Fin n → Bool} {f : (Fin n → L) → L} (hf : IsOrderType ε f) :
    IsOrderType (fun i : Fin m => ε (i.cast h.symm)) (fun w => f (fun i => w (i.cast h))) := by
  subst h; exact hf

/-- Canonical extension operation interpretation: $\sigma$-extension for $\mathcal{F}$-connectives
and $\pi$-extension for $\mathcal{G}$-connectives. -/
@[expose] def LEAlgebra.canonicalExtInterp (A : LEAlgebra.{u, v} sig) :
    {s : SortTag} → (o : sig.Op s) → (Fin (sig.arity o) → Order.CanonicalExtension A.Carrier) →
      Order.CanonicalExtension A.Carrier
  | .fSort, f, v => sigmaExt (fun i => (sig.ot f i).toBool) (A.interp f) v
  | .gSort, g, v => piExt (fun i => (sig.ot g i).toBool) (A.interp g) v

/-- Primitive residuation / Galois adjunctions lift from any `LEAlgebra` to its canonical
extension via `sigmaExt` and `piExt`. -/
theorem LEAlgebra.canonicalExtInterp_primRes_adj (A : LEAlgebra.{u, v} sig) {s : SortTag}
    (o : sig.Op s) (k : Fin (sig.arity o))
    {o' : sig.Op (OrderType.resSort s (sig.ot o k))} (h : sig.primRes o k = some o')
    (v : Fin (sig.arity o) → Order.CanonicalExtension A.Carrier)
    (y : Order.CanonicalExtension A.Carrier) :
    orientedLe s (A.canonicalExtInterp o v) y ↔
      orientedLe (s.act (sig.ot o k)) (v k)
        (A.canonicalExtInterp o' fun i : Fin (sig.arity o') =>
          let j : Fin (sig.arity o) := i.cast (sig.primRes_arity o k o' h)
          if j = k then y else v j) := by
  have aux : ∀ {t : SortTag} (o' : sig.Op t) (ε : OrderType) (hε : sig.ot o k = ε)
      (ht : t = OrderType.resSort s ε) (har : sig.arity o' = sig.arity o)
      (hot' : ∀ j, sig.ot o' (j.cast har.symm) = OrderType.resOT (sig.ot o) k j)
      (hb : ∀ (a : Fin (sig.arity o) → A.Carrier) (x z : A.Carrier),
        orientedLe s (A.interp o (Function.update a k x)) z ↔
          orientedLe (s.act ε) x (A.interp o' fun i => Function.update a k z (i.cast har))),
      orientedLe s (A.canonicalExtInterp o v) y ↔
        orientedLe (s.act ε) (v k)
          (A.canonicalExtInterp o' fun i : Fin (sig.arity o') =>
            let j : Fin (sig.arity o) := i.cast har; if j = k then y else v j) := by
    intro t o' ε hε ht har hot' hb
    have hupd_v : Function.update v k (v k) = v := Function.update_eq_self k v
    have hupd_y : (fun i : Fin (sig.arity o) =>
        let j : Fin (sig.arity o) := (i.cast har.symm).cast har; if j = k then y else v j) =
        Function.update v k y := funext fun i => by by_cases hik : i = k <;> simp [hik]
    have hdual : ε = .dual → (fun i : Fin (sig.arity o) =>
        (sig.ot o' (i.cast har.symm)).toBool) = (fun i => (sig.ot o i).toBool) := fun hd =>
      funext fun i => by
        rw [hot']; by_cases hik : i = k
        · subst hik; simp
        · rw [OrderType.resOT_ne _ hik, hε, hd]; cases sig.ot o i <;> rfl
    cases s <;> cases ε <;> cases t <;>
      simp only [OrderType.resSort_eq_act_opp, OrderType.opp_pos, OrderType.opp_dual,
        SortTag.act_pos, SortTag.act_dual, SortTag.flip_fSort, SortTag.flip_gSort,
        reduceCtorEq] at ht
    all_goals
      dsimp only [LEAlgebra.canonicalExtInterp]
      simp only [SortTag.act_pos, SortTag.act_dual, SortTag.flip_fSort, SortTag.flip_gSort,
        orientedLe_fSort, orientedLe_gSort]
      conv_lhs => rw [← hupd_v]
    · rw [piExt_cast har, hupd_y]
      exact sigmaExt_le_iff_le_piExt (A.interp_isOrderType o)
        (isOrderType_cast har (A.interp_isOrderType o')) (by rw [hε]; rfl)
        (by rw [hot', OrderType.resOT_self, hε]; rfl)
        (fun i hi => by rw [hot', OrderType.resOT_ne _ hi, hε]; cases sig.ot o i <;> rfl)
        (fun a x z => by simpa using hb a x z) v (v k) y
    · have hε' := hdual rfl; rw [sigmaExt_cast har, hε', hupd_y]
      exact sigmaExt_le_iff_sigmaExt_le (A.interp_isOrderType o)
        (hε' ▸ isOrderType_cast har (A.interp_isOrderType o')) (by rw [hε]; rfl)
        (fun a x z => by simpa using hb a x z) v (v k) y
    · rw [sigmaExt_cast har, hupd_y]
      exact le_piExt_iff_sigmaExt_le (A.interp_isOrderType o)
        (isOrderType_cast har (A.interp_isOrderType o')) (by rw [hε]; rfl)
        (by rw [hot', OrderType.resOT_self, hε]; rfl)
        (fun i hi => by rw [hot', OrderType.resOT_ne _ hi, hε]; cases sig.ot o i <;> rfl)
        (fun a x z => by simpa using hb a z x) v y (v k)
    · have hε' := hdual rfl; rw [piExt_cast har, hε', hupd_y]
      exact le_piExt_iff_le_piExt (A.interp_isOrderType o)
        (hε' ▸ isOrderType_cast har (A.interp_isOrderType o')) (by rw [hε]; rfl)
        (fun a x z => by simpa using hb a x z) v (v k) y
  exact aux o' (sig.ot o k) rfl rfl (sig.primRes_arity o k o' h) (sig.primRes_ot o k o' h)
    (fun a x z => by
      have h1 := A.primRes_adj o k h (Function.update a k x) z; rw [Function.update_self] at h1
      have hfn : (fun i : Fin (sig.arity o') =>
          let j : Fin (sig.arity o) := i.cast (sig.primRes_arity o k o' h)
          if j = k then z else Function.update a k x j) =
        (fun i : Fin (sig.arity o') =>
          Function.update a k z (i.cast (sig.primRes_arity o k o' h))) := funext fun i => by
        dsimp only; by_cases hik : i.cast (sig.primRes_arity o k o' h) = k <;> simp [hik]
      rwa [hfn] at h1)

/-- The canonical extension functor sending a normal bounded lattice expansion `A : LEAlgebra sig`
to the complete normal lattice expansion `A.canonicalExt : CompleteLEAlgebra sig`. -/
@[expose] def LEAlgebra.canonicalExt (A : LEAlgebra.{u, v} sig) :
    CompleteLEAlgebra.{u, v} sig where
  Carrier := Order.CanonicalExtension A.Carrier
  completeLattice := Order.CanonicalExtension.instCompleteLattice A.Carrier
  interp := A.canonicalExtInterp
  completeF := fun f k v S => by
    cases hot : sig.ot f k <;> dsimp only [LEAlgebra.canonicalExtInterp]
    · rw [sSup_eq_iSup', sigmaExt_iSup_pos (A.normalF f) (by rw [hot]; rfl) v
        (fun x : S => (x : Order.CanonicalExtension A.Carrier)), iSup_subtype']
    · rw [sInf_eq_iInf', sigmaExt_iInf_neg (A.normalF f) (by rw [hot]; rfl) v
        (fun x : S => (x : Order.CanonicalExtension A.Carrier)), iSup_subtype']
  completeG := fun g k v S => by
    cases hot : sig.ot g k <;> dsimp only [LEAlgebra.canonicalExtInterp]
    · rw [sInf_eq_iInf', piExt_iInf_pos (A.normalG g) (by rw [hot]; rfl) v
        (fun x : S => (x : Order.CanonicalExtension A.Carrier)), iInf_subtype']
    · rw [sSup_eq_iSup', piExt_iSup_neg (A.normalG g) (by rw [hot]; rfl) v
        (fun x : S => (x : Order.CanonicalExtension A.Carrier)), iInf_subtype']
  primRes_adj := fun {_} o k {_} h v y => A.canonicalExtInterp_primRes_adj o k h v y

/-- The canonical embedding `toCE : A → A.canonicalExt` as an `LEAlgebraHom`. -/
@[expose] def LEAlgebra.toCEHom (A : LEAlgebra.{u, v} sig) :
    LEAlgebraHom A A.canonicalExt.toLEAlgebra where
  toFun := toCE
  map_sup' := toCE_sup
  map_inf' := toCE_inf
  map_bot' := toCE_bot
  map_top' := toCE_top
  map_interp' := fun {s} o v => by
    dsimp only [LEAlgebra.canonicalExt, CompleteLEAlgebra.toLEAlgebra, LEAlgebra.canonicalExtInterp]
    cases s with
    | fSort => exact (sigmaExt_toCE (A.normalF o) v).symm
    | gSort => exact (piExt_toCE (A.normalG o) v).symm

/-- Formula evaluation in `A.canonicalExt` extends formula evaluation in `A` along `toCE`. -/
theorem evalFormula_canonicalExt_toCE {α : Type w} (A : LEAlgebra.{u, v} sig)
    (val : α → A.Carrier) (φ : Formula sig α) :
    evalFormula A.canonicalExt.toLEAlgebra (toCE ∘ val) φ = toCE (evalFormula A val φ) :=
  (A.toCEHom.map_evalFormula val φ).symm

/-- Formula validity in `A.canonicalExt` reflects back to `A`. -/
theorem validFormula_of_validFormula_canonicalExt {α : Type w} {A : LEAlgebra.{u, v} sig}
    {φ ψ : Formula sig α} (h : ValidFormula A.canonicalExt.toLEAlgebra φ ψ) :
    ValidFormula A φ ψ := by
  intro val
  have hce := h (toCE ∘ val)
  rw [evalFormula_canonicalExt_toCE, evalFormula_canonicalExt_toCE] at hce
  exact toCE_le_toCE_iff.mp hce

end CanonicalExt

/-! ### Conservativity and Completeness Bridges -/

section Conservativity

variable {sig : LESig.{u}} {α : Type w}

private theorem provable_appMono {RSet : Set (AnalyticStructuralRule sig)}
    {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (args : Fin (sig.arity o) → Formula sig α) {φ ψ : Formula sig α}
    (ih : Provable sig RSet α
      (.form .fSort (orientedLeft (SortTag.fSort.act (sig.ot o k)) φ ψ),
       .form .gSort (orientedRight (SortTag.fSort.act (sig.ot o k)) φ ψ))) :
    Provable sig RSet α
      (.form .fSort (.app o (fun i => if i = k then φ else args i)),
       .form .gSort (.app o (fun i => if i = k then ψ else args i))) := by
  rcases ih with ⟨d⟩
  cases s <;>
    (first
     | refine ⟨.fL o _ (.fR o _ (fun i => .form _ (if i = k then φ else args i)) fun i => ?_)⟩
     | refine ⟨.gR o _ (.gL o _ (fun i => .form _ (if i = k then ψ else args i)) fun i => ?_)⟩;
     by_cases hik : i = k
     · subst hik; simp only [ite_true]; cases hot : sig.ot o i <;> (revert d; rw [hot]; exact id)
     · simp only [hik, ite_false]
       first
       | (cases SortTag.fSort.act (sig.ot o i) <;> exact DisplayDeriv.idFormula (args i))
       | (cases SortTag.gSort.act (sig.ot o i) <;> exact DisplayDeriv.idFormula (args i)))

private theorem provable_cut {RSet : Set (AnalyticStructuralRule sig)} {A B C : Formula sig α}
    (h₁ : Provable sig RSet α (.form .fSort A, .form .gSort B))
    (h₂ : Provable sig RSet α (.form .fSort B, .form .gSort C)) :
    Provable sig RSet α (.form .fSort A, .form .gSort C) := by
  rcases h₁ with ⟨d₁⟩; rcases h₂ with ⟨d₂⟩; exact ⟨.cut B d₁ d₂⟩

private theorem provable_resFwd_step {RSet : Set (AnalyticStructuralRule sig)}
    {s t : SortTag} (ε : OrderType) (o' : sig.Op t) (k' : Fin (sig.arity o'))
    (hot : sig.ot o' k' = ε) (base : Fin (sig.arity o') → Formula sig α) (a b c : Formula sig α)
    (hunit : Provable sig RSet α
      (.form .fSort (orientedLeft (s.act ε) a (.app o' fun i => if i = k' then b else base i)),
       .form .gSort (orientedRight (s.act ε) a (.app o' fun i => if i = k' then b else base i))))
    (ih : Provable sig RSet α
      (.form .fSort (orientedLeft s b c), .form .gSort (orientedRight s b c))) :
    Provable sig RSet α
      (.form .fSort (orientedLeft (s.act ε) a (.app o' fun i => if i = k' then c else base i)),
       .form .gSort (orientedRight (s.act ε) a
         (.app o' fun i => if i = k' then c else base i))) := by
  cases s <;> cases ε <;>
    simp only [SortTag.act_pos, SortTag.act_dual, SortTag.flip_fSort, SortTag.flip_gSort,
      orientedLeft_fSort, orientedRight_fSort, orientedLeft_gSort,
      orientedRight_gSort] at hunit ih ⊢ <;>
    first
    | exact provable_cut hunit (provable_appMono o' k' base (by simpa [hot] using ih))
    | exact provable_cut (provable_appMono o' k' base (by simpa [hot] using ih)) hunit

private theorem provable_resBwd_step {RSet : Set (AnalyticStructuralRule sig)}
    {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (args : Fin (sig.arity o) → Formula sig α) (resF ψ : Formula sig α)
    (hcounit : Provable sig RSet α
      (.form .fSort (orientedLeft s (.app o fun i => if i = k then resF else args i) ψ),
       .form .gSort (orientedRight s (.app o fun i => if i = k then resF else args i) ψ)))
    (ih : Provable sig RSet α
      (.form .fSort (orientedLeft (s.act (sig.ot o k)) (args k) resF),
       .form .gSort (orientedRight (s.act (sig.ot o k)) (args k) resF))) :
    Provable sig RSet α
      (.form .fSort (orientedLeft s (.app o args) ψ),
       .form .gSort (orientedRight s (.app o args) ψ)) := by
  have hargs : (fun i => if i = k then args k else args i) = args :=
    funext fun i => by by_cases hik : i = k <;> simp [hik]
  cases s <;> cases hot : sig.ot o k <;>
    (rw [hot] at ih
     simp only [SortTag.act_pos, SortTag.act_dual, SortTag.flip_fSort, SortTag.flip_gSort,
       orientedLeft_fSort, orientedRight_fSort, orientedLeft_gSort,
       orientedRight_gSort] at hcounit ih ⊢
     have hm := provable_appMono o k args (by simpa [hot] using ih)
     rw [hargs] at hm
     first | exact provable_cut hm hcounit | exact provable_cut hcounit hm)

/-- Every formula sequent derivable in `LELogicDeriv sig ax` is provable in `DisplayDeriv sig RSet`
whenever every axiom in `ax` is provable in `DisplayDeriv sig RSet`. -/
theorem LELogicDeriv.toDisplayDeriv_of_axioms {RSet : Set (AnalyticStructuralRule sig)}
    {ax : Set (Formula sig α × Formula sig α)}
    (hax : ∀ p ∈ ax, Provable sig RSet α (.form .fSort p.1, .form .gSort p.2))
    {φ ψ : Formula sig α} (h : LELogicDeriv sig ax φ ψ) :
    Provable sig RSet α (.form .fSort φ, .form .gSort ψ) := by
  induction h with
  | axMem hmem => exact hax _ hmem
  | subst σ _ ih =>
    rcases ih with ⟨d⟩; exact ⟨by simpa only [Sequent.subst_mk, Struct.subst_form] using d.subst σ⟩
  | refl φ => exact ⟨DisplayDeriv.idFormula φ⟩
  | trans _ _ ih₁ ih₂ => exact provable_cut ih₁ ih₂
  | botL _ => exact ⟨.botL _⟩
  | topR _ => exact ⟨.topR _⟩
  | andL₁ φ ψ => exact ⟨.andL₁ ψ (DisplayDeriv.idFormula φ)⟩
  | andL₂ φ ψ => exact ⟨.andL₂ φ (DisplayDeriv.idFormula ψ)⟩
  | andR _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.andR d₁ d₂⟩
  | orR₁ φ ψ => exact ⟨.orR₁ ψ (DisplayDeriv.idFormula φ)⟩
  | orR₂ φ ψ => exact ⟨.orR₂ φ (DisplayDeriv.idFormula ψ)⟩
  | orL _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.orL d₁ d₂⟩
  | appBot f k args => exact (LELogicDeriv.appBot f k args).toDisplayDeriv
  | appOr f k args φ ψ => exact (LELogicDeriv.appOr f k args φ ψ).toDisplayDeriv
  | appTop g k args => exact (LELogicDeriv.appTop g k args).toDisplayDeriv
  | appAnd g k args φ ψ => exact (LELogicDeriv.appAnd g k args φ ψ).toDisplayDeriv
  | appMono o k args _ ih => exact provable_appMono o k args ih
  | @resFwd s o k o' hres args ψ _ ih =>
    let k' : Fin (sig.arity o') := k.cast (sig.primRes_arity o k o' hres).symm
    let base : Fin (sig.arity o') → Formula sig α :=
      fun i => args (i.cast (sig.primRes_arity o k o' hres))
    have heq : ∀ χ, (fun i : Fin (sig.arity o') =>
        let j : Fin (sig.arity o) := i.cast (sig.primRes_arity o k o' hres);
        if j = k then χ else args j) = (fun i => if i = k' then χ else base i) := fun χ =>
      funext fun i => by
        dsimp only [base, k']
        simp [show i.cast (sig.primRes_arity o k o' hres) = k ↔
          i = k.cast (sig.primRes_arity o k o' hres).symm by simp [Fin.ext_iff]]
    have hunit := (LELogicDeriv.resFwd o k hres args (.app o args)
      (by cases s <;> exact .refl _)).toDisplayDeriv (RSet := RSet)
    rw [heq] at hunit ⊢
    exact provable_resFwd_step (sig.ot o k) o' k'
      (by simpa [k'] using sig.primRes_ot o k o' hres k) base (args k) (.app o args) ψ hunit ih
  | @resBwd s o k o' hres args ψ _ ih =>
    let resF : Formula sig α := .app o' fun i =>
      let j : Fin (sig.arity o) := i.cast (sig.primRes_arity o k o' hres);
      if j = k then ψ else args j
    let args₁ : Fin (sig.arity o) → Formula sig α := fun i => if i = k then resF else args i
    have hargs₁ : (fun i : Fin (sig.arity o') =>
        let j : Fin (sig.arity o) := i.cast (sig.primRes_arity o k o' hres);
        if j = k then ψ else args₁ j) = (fun i : Fin (sig.arity o') =>
        let j : Fin (sig.arity o) := i.cast (sig.primRes_arity o k o' hres);
        if j = k then ψ else args j) :=
      funext fun i => by dsimp only [args₁]; split_ifs <;> simp_all
    have hcounit := (LELogicDeriv.resBwd o k hres args₁ ψ (by
      rw [hargs₁]; simp only [args₁, ↓reduceIte]
      cases s.act (sig.ot o k) <;> exact .refl resF)).toDisplayDeriv (RSet := RSet)
    exact provable_resBwd_step o k args resF ψ hcounit ih

/-- General completeness and conservativity bridge for any axiomatic extension `(ax, RSet)`:
if every axiom in `ax` is provable in `DisplayDeriv sig RSet`, `RSet` is sound on every complete
LE-algebra validating `ax`, and `(LindenbaumAlg sig ax).canonicalExt` validates `ax`, then
provability of formula sequents in `DisplayDeriv sig RSet` coincides with `LELogicDeriv sig ax`. -/
theorem provable_iff_leLogicDeriv_of_canonical (ax : Set (Formula sig α × Formula sig α))
    (RSet : Set (AnalyticStructuralRule sig))
    (hax_prov : ∀ p ∈ ax, Provable sig RSet α (.form .fSort p.1, .form .gSort p.2))
    (hR_sound : ∀ C : CompleteLEAlgebra.{u, max u w} sig,
      ValidAxioms C.toLEAlgebra ax → ValidRuleSet C RSet)
    (hax_canon : ValidAxioms (LindenbaumAlg sig ax).canonicalExt.toLEAlgebra ax)
    {φ ψ : Formula sig α} :
    Provable sig RSet α (.form .fSort φ, .form .gSort ψ) ↔ LELogicDeriv sig ax φ ψ := by
  refine ⟨fun hp => ?_, fun hd => hd.toDisplayDeriv_of_axioms hax_prov⟩
  let C := (LindenbaumAlg sig ax).canonicalExt
  have hvalL := validFormula_of_validFormula_canonicalExt
    (provable_sound hp C (hR_sound C hax_canon)) (lindenbaumVal sig ax)
  simpa only [evalFormula_lindenbaumVal, lindenbaumMk_le_iff] using hvalL

/-- Exact soundness and completeness of the basic proper display calculus $\mathbf{D.LE}$ over the
basic normal lattice-expansion logic $\mathbf{L}_{\mathrm{LE}}$. -/
theorem provable_iff_leLogicDeriv_empty {φ ψ : Formula sig α} :
    Provable sig ∅ α (.form .fSort φ, .form .gSort ψ) ↔ LELogicDeriv sig ∅ φ ψ :=
  provable_iff_leLogicDeriv_of_canonical ∅ ∅
    (fun _ h => False.elim h) (fun _ _ _ h => False.elim h) (fun _ h => False.elim h)

private def restrictFromStar (A : LEAlgebra.{u, v} sig.star) : LEAlgebra.{u, v} sig where
  Carrier := A.Carrier
  lattice := A.lattice
  boundedOrder := A.boundedOrder
  interp := fun o v => A.interp (.prim o) v
  normalF := fun f => A.normalF (.prim f)
  normalG := fun g => A.normalG (.prim g)
  primRes_adj := fun {s} o k {o'} h v y => by
    have hstar : sig.star.primRes (.prim o) k = some (.prim o') := by
      change some (sig.resStructOp o k) = some (.prim o'); rw [sig.resStructOp_of_some o k h]
    exact A.primRes_adj (.prim o) k hstar v y

private theorem evalFormula_restrictFromStar (A : LEAlgebra.{u, v} sig.star)
    (val : α → A.Carrier) (φ : Formula sig α) :
    evalFormula A val φ.toStar = evalFormula (restrictFromStar A) val φ := by
  induction φ with
  | atom _ | bot | top =>
    simp only [Formula.toStar_atom, Formula.toStar_bot, Formula.toStar_top]; rfl
  | and _ _ ih₁ ih₂ => rw [Formula.toStar_and]; exact congrArg₂ (· ⊓ ·) ih₁ ih₂
  | or _ _ ih₁ ih₂ => rw [Formula.toStar_or]; exact congrArg₂ (· ⊔ ·) ih₁ ih₂
  | app o args ih => rw [Formula.toStar_app]; exact congrArg (A.interp (.prim o)) (funext ih)

/-- Conservativity of the residuated expansion $\mathbf{L}_{\mathrm{LE}}^*$ (`sig.star`) over
the basic normal lattice-expansion logic $\mathbf{L}_{\mathrm{LE}}$ (`sig`). -/
theorem leLogicDeriv_star_conservative {φ ψ : Formula sig α} :
    LELogicDeriv sig.star ∅ φ.toStar ψ.toStar ↔ LELogicDeriv sig ∅ φ ψ := by
  refine ⟨fun hd => ?_, fun hd => leLogicDeriv_iff_validFormula.mpr fun A _ val => ?_⟩
  · let C := (LindenbaumAlg sig (α := α) ∅).canonicalExt
    have hvalC : ValidFormula C.toLEAlgebra φ ψ := fun val => by
      have h := leLogicDeriv_sound hd C.toStar.toLEAlgebra (fun _ h => False.elim h) val
      rwa [evalFormula_toStar C val φ, evalFormula_toStar C val ψ] at h
    have hvalL := validFormula_of_validFormula_canonicalExt hvalC (lindenbaumVal sig ∅)
    simpa only [evalFormula_lindenbaumVal, lindenbaumMk_le_iff] using hvalL
  · have h := leLogicDeriv_sound hd (restrictFromStar A) (fun _ h => False.elim h) val
    rwa [← evalFormula_restrictFromStar, ← evalFormula_restrictFromStar] at h

end Conservativity

end DisplayCalculus

end
