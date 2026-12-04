module

public import PaperLib.Algebra.ClusterScattering.SpeciesTilting

/-!
# Bricks of Support Tilting Tuples, Exact Duality, and Sign Compatibility

This module constructs the canonical bricks associated to a support tilting tuple `T` for an
acyclic species `(B₀, d)` and proves the exact duality and sign-compatibility identities needed
to match support-tilting mutation with tropical `c`-vector mutation:

1. **Minimal right `add(U)`-approximations** (`MinRightApprox U X`): existence via `Nat.find` on
   `totalDim`, identification `range g = trace U X`, and injectivity of a minimal right
   `add(U_i)`-approximation of `X_B(i) = bongartzComp T i`.
2. **Bricks and signed bricks** (`brick`, `sign`, `signedBrick`):
   `brick T i := (Subrep.trace (T.restRep i) (bongartzComp T i)).quotRep`, sitting in a short
   exact sequence `0 → U''_i → X_B(i) → brick T i → 0` with `U''_i ∈ add(U_i)`. We prove
   `Hom(U_i, B_i) = 0`, `Ext1(U_i, B_i) = 0`, `Ext1(B_i, B_i) = 0`,
   `dim End(B_i) = d i`, `eulerOp(B_i, B_i) = d i`, and invariance under agreement off `i`.
3. **Exact `g`-vector / signed-brick duality** (`gVec_mul_d_mul_signedBrick`):
   `∑ p, T.gVec j p * d p * signedBrick T i p = if j = i then d j else 0`.
4. **Sign-compatibility theorems (B1), (B2), (B3)** for `i ≠ j`:
   - (B3): green `i`, red `j` ⟹ `Hom(B_i, B_j) = 0` and `Ext1(B_i, B_j) = 0`.
   - (B1): green `i`, green `j` ⟹ `Hom(B_i, B_j) = 0` and
     `Ext1(B_i, B_j) = 0 ∨ Ext1(B_j, B_i) = 0`.
   - (B2): red `i`, red `j` ⟹ `Hom(B_i, B_j) = 0` and
     `Ext1(B_i, B_j) = 0 ∨ Ext1(B_j, B_i) = 0`.

## Main declarations

- `TauCeti.SpeciesRep.rigid_hom_zero_or_swap`, `TauCeti.SpeciesRep.eulerOp_zero_of_subsingleton`,
  `TauCeti.SpeciesRep.eulerOp_eq_finrank_hom_of_ext1_subsingleton`,
  `TauCeti.SpeciesRep.eulerOp_eq_neg_finrank_ext1_of_hom_subsingleton`,
  `TauCeti.SpeciesRep.eulerOp_add_left`, `TauCeti.SpeciesRep.eulerOp_shortExact_left`,
  `TauCeti.SpeciesRep.subrepTraceIsoQuotRep`: homological, Euler-form, and trace-quotient
  isomorphism helpers.
- `TauCeti.SpeciesRep.IsRightApprox`, `TauCeti.SpeciesRep.MinRightApprox`,
  `TauCeti.SpeciesRep.exists_minRightApprox`, `TauCeti.SpeciesRep.isRightApprox_range_eq_trace`:
  minimal right `add(U)`-approximations and trace-image identification.
- `TauCeti.SpeciesRep.SupportTilt.brick`, `TauCeti.SpeciesRep.SupportTilt.sign`,
  `TauCeti.SpeciesRep.SupportTilt.signedBrick`,
  `TauCeti.SpeciesRep.SupportTilt.exists_brick_shortExact`,
  `TauCeti.SpeciesRep.SupportTilt.brick_inSubcat`,
  `TauCeti.SpeciesRep.SupportTilt.hom_restRep_brick_subsingleton`,
  `TauCeti.SpeciesRep.SupportTilt.ext1_restRep_brick_subsingleton`,
  `TauCeti.SpeciesRep.SupportTilt.ext1_bongartzComp_brick_subsingleton`,
  `TauCeti.SpeciesRep.SupportTilt.ext1_brick_self_subsingleton`,
  `TauCeti.SpeciesRep.SupportTilt.finrank_hom_bongartzComp_brick`,
  `TauCeti.SpeciesRep.SupportTilt.finrank_end_brick`,
  `TauCeti.SpeciesRep.SupportTilt.brick_totalDim_ne_zero`,
  `TauCeti.SpeciesRep.SupportTilt.brick_dimVec_ne_zero`,
  `TauCeti.SpeciesRep.SupportTilt.brick_dimVec_nonneg`,
  `TauCeti.SpeciesRep.SupportTilt.eulerOp_brick_self`,
  `TauCeti.SpeciesRep.SupportTilt.brick_iso_of_agree_ne`,
  `TauCeti.SpeciesRep.SupportTilt.brick_dimVec_eq_of_agree_ne`: canonical bricks, signs, short exact
  sequences, endomorphism dimensions, and agreement invariance.
- `TauCeti.SpeciesRep.SupportTilt.gVec_mul_d_mul_signedBrick`: exact duality between `g`-vectors
  and signed brick dimension vectors.
- `TauCeti.SpeciesRep.SupportTilt.hom_restRep_brick_zero_of_ne_red`,
  `TauCeti.SpeciesRep.SupportTilt.brick_hom_ext1_zero_of_green_red`,
  `TauCeti.SpeciesRep.SupportTilt.brick_green_green`,
  `TauCeti.SpeciesRep.SupportTilt.brick_red_red`: brick orthogonality and sign-compatibility
  theorems (B1), (B2), and (B3).
-/

@[expose] public section

noncomputable section

open Matrix

namespace TauCeti

namespace SpeciesRep

variable {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
variable {hB₀ : B₀.IsSkewSymmetrizer d}

/-! ### 0. Elementary Homological and Euler-Form Helpers -/

section BrickHelpers

/-- For two non-isomorphic mutually rigid indecomposable representations, at least one of
`Hom(X, Y)` or `Hom(Y, X)` vanishes. -/
theorem rigid_hom_zero_or_swap {X Y : SpeciesRep hB₀}
    (hX : IsIndec X) (hY : IsIndec Y) (hne : IsEmpty (RepIso X Y))
    (hXX : Subsingleton (RepExt1 X X)) (hXY : Subsingleton (RepExt1 X Y))
    (hYX : Subsingleton (RepExt1 Y X)) (hYY : Subsingleton (RepExt1 Y Y)) :
    Subsingleton (RepHom X Y) ∨ Subsingleton (RepHom Y X) := by
  by_contra h
  push Not at h
  have hex : ∀ {A B : SpeciesRep hB₀},
      Nontrivial (RepHom A B) → ∃ f : RepHom A B, f ≠ 0 := by
    intro A B hnt
    by_contra hall
    push Not at hall
    exact not_subsingleton_iff_nontrivial.mpr hnt ⟨fun f g ↦ (hall f).trans (hall g).symm⟩
  rcases hex h.1 with ⟨f, hf⟩
  rcases hex h.2 with ⟨g, hg⟩
  have hgf : g.comp f = 0 := rigid_comp_two_eq_zero hX hY hne hXX f g
  have hfg : f.comp g = 0 :=
    rigid_comp_two_eq_zero hY hX ⟨fun e ↦ hne.false e.symm⟩ hYY g f
  have hf_mono : f.IsMono := by
    refine (happelRingel_mono_or_epi hX hY hYX f hf).resolve_right fun hepi ↦ ?_
    apply hg
    ext i y
    rcases hepi i y with ⟨x, rfl⟩
    exact congr_arg (fun φ : RepHom X X ↦ φ.apply i x) hgf
  have hg_mono : g.IsMono := by
    refine (happelRingel_mono_or_epi hY hX hXY g hg).resolve_right fun hepi ↦ ?_
    apply hf
    ext i x
    rcases hepi i x with ⟨y, rfl⟩
    exact congr_arg (fun φ : RepHom Y Y ↦ φ.apply i y) hfg
  apply hf
  ext i x
  apply hg_mono i
  have h0 := congr_arg (fun φ : RepHom X X ↦ φ.apply i x) hgf
  exact h0.trans (map_zero _).symm

/-- If both `RepHom V W` and `RepExt1 V W` are subsingletons, then
`eulerOp B₀ d V.dimVec W.dimVec = 0`. -/
theorem eulerOp_zero_of_subsingleton {V W : SpeciesRep hB₀}
    (hH : Subsingleton (RepHom V W)) (hE : Subsingleton (RepExt1 V W)) :
    eulerOp B₀ d V.dimVec W.dimVec = 0 := by
  rw [← finrank_hom_sub_finrank_ext1 V W,
    @Module.finrank_zero_of_subsingleton _ _ _ _ _ _ hH,
    @Module.finrank_zero_of_subsingleton _ _ _ _ _ _ hE]
  simp

/-- When `RepExt1 V W` vanishes, `eulerOp B₀ d V.dimVec W.dimVec` equals the `ZMod 2`-finrank of
`RepHom V W`. -/
theorem eulerOp_eq_finrank_hom_of_ext1_subsingleton {V W : SpeciesRep hB₀}
    (hE : Subsingleton (RepExt1 V W)) :
    eulerOp B₀ d V.dimVec W.dimVec = (Module.finrank (ZMod 2) (RepHom V W) : ℤ) := by
  rw [← finrank_hom_sub_finrank_ext1 V W,
    @Module.finrank_zero_of_subsingleton _ _ _ _ _ _ hE]
  simp

/-- When `RepHom V W` vanishes, `eulerOp B₀ d V.dimVec W.dimVec` equals minus the `ZMod 2`-finrank
of `RepExt1 V W`. -/
theorem eulerOp_eq_neg_finrank_ext1_of_hom_subsingleton {V W : SpeciesRep hB₀}
    (hH : Subsingleton (RepHom V W)) :
    eulerOp B₀ d V.dimVec W.dimVec = -(Module.finrank (ZMod 2) (RepExt1 V W) : ℤ) := by
  rw [← finrank_hom_sub_finrank_ext1 V W,
    @Module.finrank_zero_of_subsingleton _ _ _ _ _ _ hH]
  simp

/-- The opposite Euler bilinear form `eulerOp B₀ d` is additive in its first vector argument. -/
theorem eulerOp_add_left (B₀ : Matrix (Fin n) (Fin n) ℤ) (d u₁ u₂ v : Fin n → ℤ) :
    eulerOp B₀ d (u₁ + u₂) v = eulerOp B₀ d u₁ v + eulerOp B₀ d u₂ v := by
  simp only [eulerOp_def, Pi.add_apply]
  have h1 : ∑ i : Fin n, d i * (u₁ i + u₂ i) * v i =
      ∑ i : Fin n, d i * u₁ i * v i + ∑ i : Fin n, d i * u₂ i * v i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ i : Fin n, ∑ j : Fin n, d j * (B₀ j i)⁺ * (u₁ i + u₂ i) * v j =
      (∑ i : Fin n, ∑ j : Fin n, d j * (B₀ j i)⁺ * u₁ i * v j) +
        ∑ i : Fin n, ∑ j : Fin n, d j * (B₀ j i)⁺ * u₂ i * v j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- The opposite Euler bilinear form `eulerOp B₀ d` is additive in its first argument along a short
exact sequence. -/
theorem eulerOp_shortExact_left {A B C W : SpeciesRep hB₀} {f : RepHom A B} {g : RepHom B C}
    (hse : ShortExact f g) :
    eulerOp B₀ d B.dimVec W.dimVec =
      eulerOp B₀ d A.dimVec W.dimVec + eulerOp B₀ d C.dimVec W.dimVec := by
  rw [hse.dimVec_eq, eulerOp_add_left]

/-- Functorial isomorphism `(V' / trace U' V') ≅ (V / trace U V)` induced by `U' ≅ U` and
`V' ≅ V`. -/
def subrepTraceIsoQuotRep {U' U V' V : SpeciesRep hB₀}
    (eU : RepIso U' U) (eV : RepIso V' V) :
    RepIso (Subrep.trace U' V').quotRep (Subrep.trace U V).quotRep := by
  have hmap : ∀ {A' A B' B : SpeciesRep hB₀} (eA : RepIso A' A) (eB : RepIso B' B) (i : Fin n),
      (Subrep.trace A' B').sub i ≤
        LinearMap.ker (((Subrep.trace A B).quotMk.comp eB.toHom).apply i) := by
    intro A' A B' B eA eB i v hv
    change Submodule.Quotient.mk (eB.toHom.apply i v) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    rcases (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hv with ⟨c, hc, rfl⟩
    rw [Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun f _ ↦ ?_
    rcases hc f with ⟨a, ha⟩
    rw [← ha]
    let g : RepHom A B := eB.toHom.comp (f.comp eA.invHom)
    refine Submodule.mem_iSup_of_mem g ⟨eA.toHom.apply i a, ?_⟩
    change eB.toHom.apply i (f.apply i ((eA.invHom.comp eA.toHom).apply i a)) = _
    rw [eA.inv_comp]; rfl
  let φ := (Subrep.trace U' V').liftQ ((Subrep.trace U V).quotMk.comp eV.toHom) (hmap eU eV)
  let ψ := (Subrep.trace U V).liftQ ((Subrep.trace U' V').quotMk.comp eV.invHom)
    (hmap eU.symm eV.symm)
  exact
    { toHom := φ
      invHom := ψ
      inv_comp := by
        ext i q
        induction q using Submodule.Quotient.induction_on with
        | _ v =>
          change Submodule.Quotient.mk ((eV.invHom.comp eV.toHom).apply i v) =
            Submodule.Quotient.mk v
          rw [eV.inv_comp]; rfl
      comp_inv := by
        ext i q
        induction q using Submodule.Quotient.induction_on with
        | _ v =>
          change Submodule.Quotient.mk ((eV.toHom.comp eV.invHom).apply i v) =
            Submodule.Quotient.mk v
          rw [eV.comp_inv]; rfl }

end BrickHelpers

/-! ### 1. Minimal Right `add(U)`-Approximations -/

section RightApprox

/-- A morphism `g : U'' → X` is a right `add(U)`-approximation of `X` if `U'' ∈ add(U)` and
every morphism `U → X` factors through `g`. -/
def IsRightApprox (U X U'' : SpeciesRep hB₀) (g : RepHom U'' X) : Prop :=
  InAdd U U'' ∧ Function.Surjective (RepHom.postComp (U := U) g)

/-- Witness of a minimal right `add(U)`-approximation of `X` (minimizing `src.totalDim`). -/
structure MinRightApprox (U X : SpeciesRep hB₀) where
  /-- Source representation in `add(U)`. -/
  src : SpeciesRep hB₀
  /-- Minimal right `add(U)`-approximation morphism. -/
  hom : RepHom src X
  /-- Proof that `hom : src → X` is a right `add(U)`-approximation of `X`. -/
  approx : IsRightApprox U X src hom
  /-- Minimality of `src.totalDim` among all right `add(U)`-approximations of `X`. -/
  minimal : ∀ (V : SpeciesRep hB₀) (g : RepHom V X),
    IsRightApprox U X V g → src.totalDim ≤ V.totalDim

/-- Every pair of representations `U, X` admits a minimal right `add(U)`-approximation of `X`. -/
theorem exists_minRightApprox (U X : SpeciesRep hB₀) : Nonempty (MinRightApprox U X) := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ (V : SpeciesRep hB₀) (g : RepHom V X),
    IsRightApprox U X V g ∧ V.totalDim = m
  have hex : ∃ m, P m := by
    let b := Module.finBasis (ZMod 2) (RepHom U X)
    let r := Module.finrank (ZMod 2) (RepHom U X)
    let g : RepHom (powRep U r) X := piCoprod fun t ↦ b t
    refine ⟨(powRep U r).totalDim, powRep U r, g,
      ⟨inAdd_powRep (inAdd_self U) r, fun h ↦ ?_⟩, rfl⟩
    let f : RepHom U (powRep U r) :=
      piMk fun t : Fin r ↦ if b.repr h t = 0 then 0 else RepHom.id U
    refine ⟨f, ?_⟩
    change g.comp f = h
    have hsum : g.comp f = ∑ t : Fin r, (b.repr h t) • b t := by
      rw [piCoprod_comp_piMk]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      generalize b.repr h t = c
      have h01 : c = 0 ∨ c = 1 := match c with
        | ⟨0, _⟩ => Or.inl rfl
        | ⟨1, _⟩ => Or.inr rfl
      rcases h01 with rfl | rfl
      · simp only [↓reduceIte, zero_smul, RepHom.comp_zero]
      · simp only [one_ne_zero, ↓reduceIte, one_smul, RepHom.comp_id]
    rw [hsum]
    exact b.sum_repr h
  rcases Nat.find_spec hex with ⟨V, g, hg, hVdim⟩
  refine ⟨⟨V, g, hg, fun W h hW ↦ ?_⟩⟩
  rw [hVdim]
  exact Nat.find_min' hex ⟨W, h, hW, rfl⟩

/-- Any right `add(U)`-approximation `g : U'' → X` has image equal to `Subrep.trace U X`. -/
theorem isRightApprox_range_eq_trace {U X U'' : SpeciesRep hB₀} {g : RepHom U'' X}
    (hg : IsRightApprox U X U'' g) (i : Fin n) :
    LinearMap.range (g.apply i) = (Subrep.trace U X).sub i := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    rcases hg.1 with ⟨m, K, ⟨e⟩⟩
    let φ : RepHom (powRep U m) X := g.comp ((prodSnd K U'').comp e.invHom)
    let z : (powRep U m).space i := e.toHom.apply i (0, y)
    have hgy : g.apply i y = φ.apply i z := by
      change g.apply i y =
        g.apply i ((prodSnd K U'').apply i ((e.invHom.comp e.toHom).apply i (0, y)))
      rw [e.inv_comp]; rfl
    have hz : z = ∑ t : Fin m, (piIncl (fun _ : Fin m ↦ U) t).apply i (z t) := by
      let z' : Fin m → U.space i := z
      let f : Fin m → Fin m → U.space i := fun t ↦ (piIncl (fun _ : Fin m ↦ U) t).apply i (z' t)
      have hz' : z' = ∑ t : Fin m, f t := by
        funext s
        rw [Finset.sum_apply]
        have hterm : ∀ t : Fin m, f t s = if s = t then z' s else 0 := by
          intro t
          change Pi.single (M := fun _ : Fin m ↦ U.space i) t (z' t) s = _
          by_cases hst : s = t
          · subst hst; simp
          · simp [hst]
        simp_rw [hterm]
        simp
      exact hz'
    rw [hgy, hz, map_sum]
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    exact Submodule.mem_iSup_of_mem (φ.comp (piIncl (fun _ : Fin m ↦ U) t)) ⟨z t, rfl⟩
  · refine iSup_le fun f ↦ ?_
    rcases hg.2 f with ⟨u, hu⟩
    rintro _ ⟨x, rfl⟩
    refine ⟨u.apply i x, ?_⟩
    exact congr_arg (fun ψ : RepHom U X ↦ ψ.apply i x) hu

end RightApprox

/-! ### 2. Bricks of Support Tilting Tuples -/

namespace SupportTilt

/-- The canonical brick `B_i = X_B(i) / trace_{U_i}(X_B(i))` of a support tilting tuple `T`
at index `i`. -/
def brick (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (i : Fin n) : SpeciesRep hB₀ :=
  (Subrep.trace (T.restRep i) (bongartzComp hB₀ hacyc T i)).quotRep

/-- The green/red sign `ε_i ∈ {1, -1}` of `T` at index `i`. -/
def sign (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (i : Fin n) : ℤ :=
  @ite ℤ (T.isGreen hB₀ hacyc i) (Classical.propDecidable _) 1 (-1)

/-- A green index `i` of `T` has sign `1`. -/
@[simp]
theorem sign_of_isGreen (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) {i : Fin n} (hG : T.isGreen hB₀ hacyc i) :
    sign hB₀ hacyc T i = 1 := by
  unfold sign; split_ifs; rfl

/-- A red (non-green) index `i` of `T` has sign `-1`. -/
@[simp]
theorem sign_of_not_isGreen (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) {i : Fin n} (hG : ¬ T.isGreen hB₀ hacyc i) :
    sign hB₀ hacyc T i = -1 := by
  unfold sign; split_ifs; rfl

/-- The signed brick dimension vector `ε_i • dimVec (brick T i) ∈ ℤ^n`. -/
def signedBrick (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (i : Fin n) : Fin n → ℤ :=
  sign hB₀ hacyc T i • (brick hB₀ hacyc T i).dimVec

/-- Definitional unfolding of `SupportTilt.signedBrick`. -/
theorem signedBrick_def (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (i : Fin n) :
    signedBrick hB₀ hacyc T i = sign hB₀ hacyc T i • (brick hB₀ hacyc T i).dimVec := rfl

/-- Every index sign `SupportTilt.sign hB₀ hacyc T i` equals `1` or `-1`. -/
theorem sign_eq_one_or_neg_one (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (i : Fin n) :
    sign hB₀ hacyc T i = 1 ∨ sign hB₀ hacyc T i = -1 := by
  unfold sign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every minimal right `add(U_i)`-approximation of `X_B(i)` is injective, yielding a short exact
sequence `0 → U''_i → X_B(i) → brick T i → 0` with `U''_i ∈ add(U_i)`. -/
theorem exists_brick_shortExact (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (i : Fin n) :
    ∃ (U'' : SpeciesRep hB₀) (g : RepHom U'' (bongartzComp hB₀ hacyc T i)),
      IsRightApprox (T.restRep i) (bongartzComp hB₀ hacyc T i) U'' g ∧
        ShortExact g (Subrep.trace (T.restRep i) (bongartzComp hB₀ hacyc T i)).quotMk := by
  let Q := T.restQ i
  let U := T.restRep i
  let X_B := bongartzComp hB₀ hacyc T i
  have hXB : IsIndec X_B := bongartzComp_indec hB₀ hacyc T i
  have hXB_Q : InSubcat Q X_B := bongartzComp_inSubcat hB₀ hacyc T i
  have hXB_not : ¬ InAdd U X_B := bongartzComp_not_inAdd hB₀ hacyc T i
  have hUXB : Subsingleton (RepExt1 U X_B) := restRep_ext1_bongartzComp hB₀ hacyc T i
  have hXBU : Subsingleton (RepExt1 X_B U) := bongartzComp_ext1_restRep hB₀ hacyc T i
  have hXBXB : Subsingleton (RepExt1 X_B X_B) := bongartzComp_ext1_self hB₀ hacyc T i
  have hUU : Subsingleton (RepExt1 U U) := T.restRep_rigid i
  rcases exists_minRightApprox U X_B with ⟨M⟩
  let U'' := M.src
  let g := M.hom
  have hnot_epi : ¬ g.IsEpi := by
    intro hepi
    let K := (Subrep.ker g).toRep
    let hse_K : ShortExact (Subrep.ker g).incl g :=
      { mono := (Subrep.ker g).incl_isMono
        epi := hepi
        exact := fun v ↦ by
          change LinearMap.range (LinearMap.ker (g.apply v)).subtype = LinearMap.ker (g.apply v)
          exact Submodule.range_subtype _ }
    have hKQ : InSubcat Q K :=
      inSubcat_of_mono hse_K.mono (inAdd_inSubcat (T.restRep_inSubcat i) M.approx.1)
    have hUK : Subsingleton (RepExt1 U K) := by
      refine ⟨fun η₁ η₂ ↦ ?_⟩
      have hUU'' : Subsingleton (RepExt1 U U'') := inAdd_ext1_right hUU M.approx.1
      have hmem : η₁ - η₂ ∈ LinearMap.range (hse_K.connCov U) := by
        rw [hse_K.range_connCov_eq_ker_postComp U]
        exact hUU''.elim _ _
      rcases hmem with ⟨h, hh⟩
      rcases M.approx.2 h with ⟨u, hu⟩
      have h0 : hse_K.connCov U h = 0 := by
        have hker : h ∈ LinearMap.ker (hse_K.connCov U) := by
          rw [← hse_K.range_postComp_hom_eq_ker_connCov U]
          exact ⟨u, hu⟩
        exact LinearMap.mem_ker.mp hker
      rw [h0] at hh
      exact sub_eq_zero.mp hh.symm
    have hXBK : Subsingleton (RepExt1 X_B K) :=
      bongartzComp_ext1_of_inSubcat hB₀ hacyc T i hKQ hUK
    have hmem_id : RepHom.id X_B ∈ LinearMap.range (RepHom.postComp (U := X_B) g) := by
      rw [hse_K.range_postComp_hom_eq_ker_connCov X_B]
      exact hXBK.elim _ _
    rcases hmem_id with ⟨s, hs⟩
    exact hXB_not (inAdd_trans M.approx.1 (inAdd_of_splitMono hs))
  let I := (Subrep.im g).toRep
  let p := Subrep.toIm g
  let j := (Subrep.im g).incl
  have hI_Q : InSubcat Q I := inSubcat_of_mono (Subrep.im g).incl_isMono hXB_Q
  have hUI : Subsingleton (RepExt1 U I) :=
    ShortExact.ext1_subsingleton_of_epi p (Subrep.toIm_isEpi g) U (inAdd_ext1_right hUU M.approx.1)
  have hIU : Subsingleton (RepExt1 I U) :=
    ShortExact.ext1_subsingleton_of_mono j (Subrep.im g).incl_isMono U hXBU
  have hXBI : Subsingleton (RepExt1 X_B I) :=
    ShortExact.ext1_subsingleton_of_epi p (Subrep.toIm_isEpi g) X_B
      (inAdd_ext1_right hXBU M.approx.1)
  have hIXB : Subsingleton (RepExt1 I X_B) :=
    ShortExact.ext1_subsingleton_of_mono j (Subrep.im g).incl_isMono X_B hXBXB
  have hII : Subsingleton (RepExt1 I I) :=
    ShortExact.ext1_subsingleton_of_epi p (Subrep.toIm_isEpi g) I
      (inAdd_ext1_right hIU M.approx.1)
  have hI_add : InAdd U I := by
    rcases exists_indec_decomp I with ⟨m, F, hF, ⟨eF⟩⟩
    refine inAdd_of_iso eF.symm (inAdd_piRep fun t ↦ ?_)
    by_contra ht_not
    cases m with
    | zero => exact Fin.elim0 t
    | succ m' =>
      let K := piRep fun u : Fin m' ↦ F (t.succAbove u)
      have eSplit : RepIso (prodRep (F t) K) I :=
        (RepIso.piSplitAt F t).symm.trans eF.symm
      have hSub : InAdd I (F t) :=
        inAdd_directSummand ((RepIso.prodComm K (F t)).trans eSplit) (inAdd_self I)
      rcases T.rigid_complement_iso_of_mutual i (hF t) hXB
          (inAdd_inSubcat hI_Q hSub) hXB_Q ht_not hXB_not
          (inAdd_ext1_right hUI hSub) (inAdd_ext1_left hIU hSub)
          hUXB hXBU (inAdd_ext1_left (inAdd_ext1_right hII hSub) hSub) hXBXB
          (inAdd_ext1_left hIXB hSub) (inAdd_ext1_right hXBI hSub) with ⟨eFt⟩
      have hdim_le : X_B.totalDim ≤ I.totalDim := by
        rw [← eFt.totalDim_eq, ← eSplit.totalDim_eq, totalDim_prodRep]
        omega
      have hse_I : ShortExact j (Subrep.im g).quotMk := ShortExact.ofSubrep (Subrep.im g)
      have hdim_eq : X_B.totalDim = I.totalDim + (Subrep.im g).quotRep.totalDim :=
        hse_I.totalDim_eq
      have hQ0 : (Subrep.im g).quotRep.totalDim = 0 := by omega
      have hQs := (totalDim_eq_zero_iff (Subrep.im g).quotRep).mp hQ0
      apply hnot_epi
      intro v y
      have hy : y ∈ LinearMap.range (j.apply v) := by
        rw [hse_I.exact v]; exact (hQs v).elim _ _
      rcases hy with ⟨w, hw⟩
      rcases Subrep.toIm_isEpi g v w with ⟨u, hu⟩
      exact ⟨u, by change j.apply v ((Subrep.toIm g).apply v u) = y; rw [hu, hw]⟩
  have hI_approx : IsRightApprox U X_B I j := ⟨hI_add, fun h ↦ by
    rcases M.approx.2 h with ⟨u, hu⟩
    refine ⟨p.comp u, ?_⟩
    change j.comp (p.comp u) = h
    rw [← RepHom.comp_assoc, Subrep.incl_comp_toIm g]
    exact hu⟩
  have hle : U''.totalDim ≤ I.totalDim := M.minimal I j hI_approx
  have hse_p : ShortExact (Subrep.ker p).incl p :=
    { mono := (Subrep.ker p).incl_isMono
      epi := Subrep.toIm_isEpi g
      exact := fun v ↦ by
        change LinearMap.range (LinearMap.ker (p.apply v)).subtype = LinearMap.ker (p.apply v)
        exact Submodule.range_subtype _ }
  have hKer0 : (Subrep.ker p).toRep.totalDim = 0 := by
    have hdim : U''.totalDim = (Subrep.ker p).toRep.totalDim + I.totalDim := hse_p.totalDim_eq
    omega
  have hKs := (totalDim_eq_zero_iff (Subrep.ker p).toRep).mp hKer0
  have hp_mono : p.IsMono := fun v x y hxy ↦ by
    have hmem : x - y ∈ (Subrep.ker p).sub v := by
      change p.apply v (x - y) = 0; rw [map_sub, hxy, sub_self]
    have hz : (⟨x - y, hmem⟩ : (Subrep.ker p).toRep.space v) = 0 := (hKs v).elim _ _
    exact sub_eq_zero.mp (congr_arg Subtype.val hz)
  have hg_mono : g.IsMono := by
    rw [← Subrep.incl_comp_toIm g]
    exact RepHom.isMono_comp (Subrep.im g).incl_isMono hp_mono
  refine ⟨U'', g, M.approx,
    { mono := hg_mono
      epi := (Subrep.trace U X_B).quotMk_isEpi
      exact := fun v ↦ by
        rw [isRightApprox_range_eq_trace M.approx v]
        change (Subrep.trace U X_B).sub v = LinearMap.ker ((Subrep.trace U X_B).sub v).mkQ
        rw [Submodule.ker_mkQ] }⟩

/-- The brick `brick hB₀ hacyc T i` lies in the vanishing subcategory `InSubcat (T.restQ i)`. -/
theorem brick_inSubcat (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (i : Fin n) :
    InSubcat (T.restQ i) (brick hB₀ hacyc T i) :=
  inSubcat_of_epi (Subrep.trace (T.restRep i) (bongartzComp hB₀ hacyc T i)).quotMk_isEpi
    (bongartzComp_inSubcat hB₀ hacyc T i)

/-- There are no nonzero morphisms from `T.restRep i` to `brick hB₀ hacyc T i`. -/
theorem hom_restRep_brick_subsingleton (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (T : SupportTilt hB₀) (i : Fin n) :
    Subsingleton (RepHom (T.restRep i) (brick hB₀ hacyc T i)) := by
  rcases exists_brick_shortExact hB₀ hacyc T i with ⟨U'', g, hg, hse⟩
  refine ⟨fun φ₁ φ₂ ↦ ?_⟩
  have hUU'' : Subsingleton (RepExt1 (T.restRep i) U'') :=
    inAdd_ext1_right (T.restRep_rigid i) hg.1
  have hmem : φ₁ - φ₂ ∈ LinearMap.range (RepHom.postComp (U := T.restRep i)
      (Subrep.trace (T.restRep i) (bongartzComp hB₀ hacyc T i)).quotMk) := by
    rw [hse.range_postComp_hom_eq_ker_connCov (T.restRep i)]
    exact hUU''.elim _ _
  rcases hmem with ⟨h, hh⟩
  rcases hg.2 h with ⟨u, hu⟩
  have hgu : g.comp u = h := hu
  have hqh : (Subrep.trace (T.restRep i) (bongartzComp hB₀ hacyc T i)).quotMk.comp h =
      φ₁ - φ₂ := hh
  have h0 : (Subrep.trace (T.restRep i) (bongartzComp hB₀ hacyc T i)).quotMk.comp h = 0 := by
    rw [← hgu, ← RepHom.comp_assoc, hse.comp_eq_zero, RepHom.zero_comp]
  rw [h0] at hqh
  exact sub_eq_zero.mp hqh.symm

/-- Extensions `RepExt1 (T.restRep i) (brick hB₀ hacyc T i)` vanish. -/
theorem ext1_restRep_brick_subsingleton (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (T : SupportTilt hB₀) (i : Fin n) :
    Subsingleton (RepExt1 (T.restRep i) (brick hB₀ hacyc T i)) :=
  ShortExact.ext1_subsingleton_of_epi
    (Subrep.trace (T.restRep i) (bongartzComp hB₀ hacyc T i)).quotMk
    (Subrep.trace (T.restRep i) (bongartzComp hB₀ hacyc T i)).quotMk_isEpi
    (T.restRep i) (restRep_ext1_bongartzComp hB₀ hacyc T i)

/-- Extensions `RepExt1 (bongartzComp hB₀ hacyc T i) (brick hB₀ hacyc T i)` vanish. -/
theorem ext1_bongartzComp_brick_subsingleton (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (T : SupportTilt hB₀) (i : Fin n) :
    Subsingleton (RepExt1 (bongartzComp hB₀ hacyc T i) (brick hB₀ hacyc T i)) :=
  ShortExact.ext1_subsingleton_of_epi
    (Subrep.trace (T.restRep i) (bongartzComp hB₀ hacyc T i)).quotMk
    (Subrep.trace (T.restRep i) (bongartzComp hB₀ hacyc T i)).quotMk_isEpi
    (bongartzComp hB₀ hacyc T i) (bongartzComp_ext1_self hB₀ hacyc T i)

/-- Every support-tilting brick `brick hB₀ hacyc T i` is rigid (`RepExt1` vanishes). -/
theorem ext1_brick_self_subsingleton (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (T : SupportTilt hB₀) (i : Fin n) :
    Subsingleton (RepExt1 (brick hB₀ hacyc T i) (brick hB₀ hacyc T i)) := by
  rcases exists_brick_shortExact hB₀ hacyc T i with ⟨U'', g, hg, hse⟩
  refine ⟨fun η₁ η₂ ↦ ?_⟩
  have hXBB : Subsingleton (RepExt1 (bongartzComp hB₀ hacyc T i) (brick hB₀ hacyc T i)) :=
    ext1_bongartzComp_brick_subsingleton hB₀ hacyc T i
  have hmem : η₁ - η₂ ∈ LinearMap.range (hse.connContra (brick hB₀ hacyc T i)) := by
    rw [hse.range_connContra_eq_ker_preComp (brick hB₀ hacyc T i)]
    exact hXBB.elim _ _
  rcases hmem with ⟨h, hh⟩
  have hU''B : Subsingleton (RepHom U'' (brick hB₀ hacyc T i)) :=
    inAdd_hom_left (hom_restRep_brick_subsingleton hB₀ hacyc T i) hg.1
  have hh0 : h = 0 := hU''B.elim h 0
  rw [hh0, map_zero] at hh
  exact sub_eq_zero.mp hh.symm

/-- The morphism space `RepHom (bongartzComp hB₀ hacyc T i) (brick hB₀ hacyc T i)` has
`ZMod 2`-dimension `(d i).toNat`. -/
theorem finrank_hom_bongartzComp_brick (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (T : SupportTilt hB₀) (i : Fin n) :
    Module.finrank (ZMod 2)
      (RepHom (bongartzComp hB₀ hacyc T i) (brick hB₀ hacyc T i)) = (d i).toNat := by
  let U := T.restRep i
  let X_B := bongartzComp hB₀ hacyc T i
  let B := brick hB₀ hacyc T i
  let q := (Subrep.trace U X_B).quotMk
  rcases exists_brick_shortExact hB₀ hacyc T i with ⟨U'', g, hg, hse⟩
  have hHomXBU'' : Subsingleton (RepHom X_B U'') := by
    refine ⟨fun φ₁ φ₂ ↦ sub_eq_zero.mp ?_⟩
    by_contra hne0
    have hcomp_ne : g.comp (φ₁ - φ₂) ≠ 0 := by
      intro h0
      apply hne0
      ext v x
      exact hse.mono v ((congr_arg (fun ψ : RepHom X_B X_B ↦ ψ.apply v x) h0).trans
        (map_zero _).symm)
    have hiso := (bongartzComp_indec hB₀ hacyc T i).end_isIso_of_ne_zero
      (bongartzComp_ext1_self hB₀ hacyc T i) hcomp_ne
    let s : RepHom X_B U'' := (φ₁ - φ₂).comp hiso.toRepIso.invHom
    have hgs : g.comp s = RepHom.id X_B := by
      rw [← RepHom.comp_assoc]; exact hiso.toRepIso.comp_inv
    exact bongartzComp_not_inAdd hB₀ hacyc T i (inAdd_trans hg.1 (inAdd_of_splitMono hgs))
  have hExtXBU'' : Subsingleton (RepExt1 X_B U'') :=
    inAdd_ext1_right (bongartzComp_ext1_restRep hB₀ hacyc T i) hg.1
  have hpost_bij : Function.Bijective (RepHom.postComp (U := X_B) q) := by
    refine ⟨?_, fun ψ ↦ ?_⟩
    · rw [← LinearMap.ker_eq_bot, ← hse.range_postComp_hom_eq_ker X_B, Submodule.eq_bot_iff]
      rintro _ ⟨h, rfl⟩
      rw [hHomXBU''.elim h 0, map_zero]
    · have hmem : ψ ∈ LinearMap.range (RepHom.postComp (U := X_B) q) := by
        rw [hse.range_postComp_hom_eq_ker_connCov X_B]
        exact hExtXBU''.elim _ _
      exact hmem
  change Module.finrank (ZMod 2) (RepHom X_B (Subrep.trace U X_B).quotRep) = (d i).toNat
  rw [← (LinearEquiv.ofBijective _ hpost_bij).finrank_eq,
    T.bongartzComp_end_dim hB₀ hacyc i]

/-- The endomorphism space of `brick hB₀ hacyc T i` has `ZMod 2`-dimension `(d i).toNat`. -/
theorem finrank_end_brick (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (i : Fin n) :
    Module.finrank (ZMod 2) (RepHom (brick hB₀ hacyc T i) (brick hB₀ hacyc T i)) =
      (d i).toNat := by
  let U := T.restRep i
  let X_B := bongartzComp hB₀ hacyc T i
  let B := brick hB₀ hacyc T i
  let q := (Subrep.trace U X_B).quotMk
  rcases exists_brick_shortExact hB₀ hacyc T i with ⟨U'', g, hg, hse⟩
  have hU''B : Subsingleton (RepHom U'' B) :=
    inAdd_hom_left (hom_restRep_brick_subsingleton hB₀ hacyc T i) hg.1
  have hpre_bij : Function.Bijective (RepHom.preComp (W := B) q) := by
    refine ⟨hse.preComp_hom_injective B, fun ψ ↦ ?_⟩
    have hmem : ψ ∈ LinearMap.range (RepHom.preComp (W := B) q) := by
      rw [hse.range_preComp_hom_eq_ker B]
      exact hU''B.elim _ _
    exact hmem
  change Module.finrank (ZMod 2) (RepHom (Subrep.trace U X_B).quotRep B) = (d i).toNat
  rw [(LinearEquiv.ofBijective _ hpre_bij).finrank_eq,
    finrank_hom_bongartzComp_brick hB₀ hacyc T i]

/-- Every support-tilting brick `brick hB₀ hacyc T i` has nonzero total dimension. -/
theorem brick_totalDim_ne_zero (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (i : Fin n) :
    (brick hB₀ hacyc T i).totalDim ≠ 0 := by
  intro h0
  have hs := (totalDim_eq_zero_iff (brick hB₀ hacyc T i)).mp h0
  have hEnd0 : Subsingleton (RepHom (brick hB₀ hacyc T i) (brick hB₀ hacyc T i)) :=
    ⟨fun f g ↦ by ext v x; exact (hs v).elim _ _⟩
  have hfr0 : Module.finrank (ZMod 2)
      (RepHom (brick hB₀ hacyc T i) (brick hB₀ hacyc T i)) = 0 :=
    @Module.finrank_zero_of_subsingleton _ _ _ _ _ _ hEnd0
  rw [finrank_end_brick hB₀ hacyc T i] at hfr0
  have hpos := hB₀.pos i
  omega

/-- Every support-tilting brick `brick hB₀ hacyc T i` has nonzero dimension vector. -/
theorem brick_dimVec_ne_zero (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (i : Fin n) :
    (brick hB₀ hacyc T i).dimVec ≠ 0 := by
  intro h0
  apply brick_totalDim_ne_zero hB₀ hacyc T i
  rw [totalDim_eq_zero_iff]
  intro v
  have hv :
      ((Module.finrank (VertexField d v) ((brick hB₀ hacyc T i).space v) : ℕ) : ℤ) = 0 :=
    congr_fun h0 v
  have hfr : Module.finrank (VertexField d v) ((brick hB₀ hacyc T i).space v) = 0 := by
    exact_mod_cast hv
  exact Module.finrank_zero_iff.mp hfr

/-- Every coordinate of the dimension vector of `brick hB₀ hacyc T i` is nonnegative. -/
theorem brick_dimVec_nonneg (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (i v : Fin n) :
    0 ≤ (brick hB₀ hacyc T i).dimVec v :=
  Nat.cast_nonneg _

/-- The opposite Euler self-pairing of `brick hB₀ hacyc T i` equals `d i`. -/
theorem eulerOp_brick_self (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (i : Fin n) :
    eulerOp B₀ d (brick hB₀ hacyc T i).dimVec (brick hB₀ hacyc T i).dimVec = d i := by
  rw [eulerOp_eq_finrank_hom_of_ext1_subsingleton (ext1_brick_self_subsingleton hB₀ hacyc T i),
    finrank_end_brick hB₀ hacyc T i, Int.toNat_of_nonneg (hB₀.pos i).le]

/-- Support-tilting tuples agreeing away from `i` have isomorphic `i`-th bricks. -/
theorem brick_iso_of_agree_ne (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    {T T' : SupportTilt hB₀} {i : Fin n} (hagree : ∀ j ≠ i, T'.item j = T.item j) :
    Nonempty (RepIso (brick hB₀ hacyc T' i) (brick hB₀ hacyc T i)) := by
  rcases bongartzComp_iso_of_agree_ne hB₀ hacyc hagree with ⟨eB⟩
  exact ⟨subrepTraceIsoQuotRep (restRepIsoOfAgreeNe hagree) eB⟩

/-- Support-tilting tuples agreeing away from `i` have equal `i`-th brick dimension vectors. -/
theorem brick_dimVec_eq_of_agree_ne (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) {T T' : SupportTilt hB₀} {i : Fin n}
    (hagree : ∀ j ≠ i, T'.item j = T.item j) :
    (brick hB₀ hacyc T' i).dimVec = (brick hB₀ hacyc T i).dimVec := by
  rcases brick_iso_of_agree_ne hB₀ hacyc hagree with ⟨e⟩
  exact e.dimVec_eq

/-! ### 3. Exact `g`-Vector / Signed-Brick Duality -/

/-- Exact duality between the `g`-vectors and signed brick dimension vectors of any support
tilting tuple `T`:
`∑ p, T.gVec j p * d p * signedBrick T i p = if j = i then d j else 0`. -/
theorem gVec_mul_d_mul_signedBrick (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (T : SupportTilt hB₀) (j i : Fin n) :
    ∑ p : Fin n, T.gVec j p * d p * signedBrick hB₀ hacyc T i p =
      if j = i then d j else 0 := by
  let B := brick hB₀ hacyc T i
  let ε := sign hB₀ hacyc T i
  have hfactor : ∑ p : Fin n, T.gVec j p * d p * signedBrick hB₀ hacyc T i p =
      ε * ∑ p : Fin n, T.gVec j p * d p * B.dimVec p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [signedBrick, Pi.smul_apply, smul_eq_mul, B, ε]
    ring
  rw [hfactor]
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte]
    have hE_XB_B : eulerOp B₀ d (bongartzComp hB₀ hacyc T j).dimVec B.dimVec = d j := by
      rw [eulerOp_eq_finrank_hom_of_ext1_subsingleton
          (ext1_bongartzComp_brick_subsingleton hB₀ hacyc T j),
        finrank_hom_bongartzComp_brick hB₀ hacyc T j, Int.toNat_of_nonneg (hB₀.pos j).le]
    by_cases hG : T.isGreen hB₀ hacyc j
    · have hε : ε = 1 := sign_of_isGreen hB₀ hacyc T hG
      rw [isGreen_iff] at hG
      cases hTj : T.item j with
      | inl X =>
        rw [hTj] at hG
        rcases hG with ⟨e⟩
        have hg : T.gVec j = dimVecToGVec B₀ (bongartzComp hB₀ hacyc T j).dimVec := by
          rw [gVec_of_item_inl hTj]; exact dimVecToGVec_of_iso e
        rw [hε, one_mul, hg, sum_dimVecToGVec_mul_d_eq_eulerOp, hE_XB_B]
      | inr _ => rw [hTj] at hG; exact hG.elim
    · have hε : ε = -1 := sign_of_not_isGreen hB₀ hacyc T hG
      cases hTj : T.item j with
      | inl X_R =>
        rcases T.exists_exchange_seq_inl hB₀ hacyc j hTj hG with ⟨U', f, q, hU'_add, hse⟩
        have hEU' : eulerOp B₀ d U'.dimVec B.dimVec = 0 :=
          eulerOp_zero_of_subsingleton
            (inAdd_hom_left (hom_restRep_brick_subsingleton hB₀ hacyc T j) hU'_add)
            (inAdd_ext1_left (ext1_restRep_brick_subsingleton hB₀ hacyc T j) hU'_add)
        have hE_add := eulerOp_shortExact_left (W := B) hse
        have hEXR : eulerOp B₀ d X_R.dimVec B.dimVec = -d j := by linarith
        have hg : T.gVec j = dimVecToGVec B₀ X_R.dimVec := gVec_of_item_inl hTj
        rw [hε, hg, sum_dimVecToGVec_mul_d_eq_eulerOp, hEXR]
        ring
      | inr v₀ =>
        rcases T.exists_exchange_seq_inr hB₀ hacyc j hTj with ⟨U', ι, f, hU'_add, hse⟩
        have hEU' : eulerOp B₀ d U'.dimVec B.dimVec = 0 :=
          eulerOp_zero_of_subsingleton
            (inAdd_hom_left (hom_restRep_brick_subsingleton hB₀ hacyc T j) hU'_add)
            (inAdd_ext1_left (ext1_restRep_brick_subsingleton hB₀ hacyc T j) hU'_add)
        have hE_add1 := eulerOp_shortExact_left (W := B) hse
        have hEP0 :
            eulerOp B₀ d (relProjRep hB₀ hacyc (T.restQ j) v₀).dimVec B.dimVec = d j := by
          linarith
        have hTr_add : InAdd (projOfFinset hB₀ hacyc (T.restQ j))
            (relProjTrace hB₀ hacyc (T.restQ j) v₀).toRep :=
          relProjTrace_is_directSummand hB₀ hacyc (T.restQ j) v₀
        have hHomPQ_B : Subsingleton (RepHom (projOfFinset hB₀ hacyc (T.restQ j)) B) :=
          (homPiLeft _ B).toEquiv.subsingleton_congr.mpr
            (@Pi.instSubsingleton _ _ fun q ↦
              (homProjEquiv hB₀ hacyc q.1 B).toEquiv.subsingleton_congr.mpr
                (brick_inSubcat hB₀ hacyc T j q.1 q.2))
        have hExtPQ_B : Subsingleton (RepExt1 (projOfFinset hB₀ hacyc (T.restQ j)) B) :=
          (ext1PiLeft _ B).toEquiv.subsingleton_congr.mpr
            (@Pi.instSubsingleton _ _ fun q ↦ ext1_projRep_subsingleton hB₀ hacyc q.1 B)
        have hE_tr : eulerOp B₀ d (relProjTrace hB₀ hacyc (T.restQ j) v₀).toRep.dimVec
            B.dimVec = 0 :=
          eulerOp_zero_of_subsingleton
            (inAdd_hom_left hHomPQ_B hTr_add) (inAdd_ext1_left hExtPQ_B hTr_add)
        have hE_add2 := eulerOp_shortExact_left (W := B)
          (ShortExact.ofSubrep (relProjTrace hB₀ hacyc (T.restQ j) v₀))
        have hEP : d v₀ * B.dimVec v₀ = d j := by
          rw [← eulerOp_projRep hB₀ hacyc v₀ B]; linarith
        have hsum_v0 :
            ∑ p : Fin n, T.gVec j p * d p * B.dimVec p = -(d v₀ * B.dimVec v₀) := by
          have hg : T.gVec j = -Pi.single v₀ (1 : ℤ) := gVec_of_item_inr hTj
          rw [hg, Finset.sum_eq_single v₀
            (fun p _ hp ↦ by simp [Pi.single_eq_of_ne hp])
            (fun h ↦ absurd (Finset.mem_univ v₀) h)]
          simp
        rw [hε, hsum_v0, hEP]
        ring
  · simp only [hji, ↓reduceIte]
    have hzero : ∑ p : Fin n, T.gVec j p * d p * B.dimVec p = 0 := by
      cases hTj : T.item j with
      | inl X =>
        have hg : T.gVec j = dimVecToGVec B₀ X.dimVec := gVec_of_item_inl hTj
        rw [hg, sum_dimVecToGVec_mul_d_eq_eulerOp]
        have hj_mem : j ∈ T.restRepIdx i :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, by simp [hTj]⟩
        have hX_add : InAdd (T.restRep i) X :=
          (T.inAdd_restRep_indec_iff i (T.indec j X hTj)).mpr
            ⟨⟨j, hj_mem⟩, ⟨by
              have heq := Sum.inl.inj
                ((T.item_eq_inl_restRepFamily i ⟨j, hj_mem⟩).symm.trans hTj)
              rw [heq]; exact RepIso.refl X⟩⟩
        exact eulerOp_zero_of_subsingleton
          (inAdd_hom_left (hom_restRep_brick_subsingleton hB₀ hacyc T i) hX_add)
          (inAdd_ext1_left (ext1_restRep_brick_subsingleton hB₀ hacyc T i) hX_add)
      | inr q =>
        have hg : T.gVec j = -Pi.single q (1 : ℤ) := gVec_of_item_inr hTj
        have hq : q ∈ T.restQ i := (T.mem_restQ_iff i q).mpr ⟨j, hji, hTj⟩
        have hBq : Subsingleton (B.space q) := brick_inSubcat hB₀ hacyc T i q hq
        have hdimq : B.dimVec q = 0 := by
          simp only [dimVec_apply, @Module.finrank_zero_of_subsingleton _ _ _ _ _ _ hBq,
            Nat.cast_zero]
        rw [hg, Finset.sum_eq_single q
          (fun p _ hp ↦ by simp [Pi.single_eq_of_ne hp])
          (fun h ↦ absurd (Finset.mem_univ q) h)]
        simp [hdimq]
    rw [hzero, mul_zero]

/-! ### 4. Sign-Compatibility Theorems (B1), (B2), (B3) -/

/-- Helper: if `j` is red (`¬ isGreen j`), then `Hom(U_i, B_j) = 0` for every `i ≠ j`. -/
theorem hom_restRep_brick_zero_of_ne_red (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (T : SupportTilt hB₀) {i j : Fin n}
    (_hij : i ≠ j) (hred : ¬ T.isGreen hB₀ hacyc j) :
    Subsingleton (RepHom (T.restRep i) (brick hB₀ hacyc T j)) := by
  refine (homPiLeft (T.restRepFamily i) (brick hB₀ hacyc T j)).toEquiv.subsingleton_congr.mpr
    (@Pi.instSubsingleton _ _ fun a ↦ ?_)
  by_cases haj : a.1 = j
  · have ha_eq := T.item_eq_inl_restRepFamily i a
    rw [haj] at ha_eq
    rcases T.exists_exchange_seq_inl hB₀ hacyc j ha_eq hred with ⟨U', f, q, hU'_add, hse⟩
    have hU'B : Subsingleton (RepHom U' (brick hB₀ hacyc T j)) :=
      inAdd_hom_left (hom_restRep_brick_subsingleton hB₀ hacyc T j) hU'_add
    refine ⟨fun φ₁ φ₂ ↦ ?_⟩
    exact hse.preComp_hom_injective (brick hB₀ hacyc T j) (hU'B.elim _ _)
  · have ha_mem : a.1 ∈ T.restRepIdx j := by
      have ha' := Finset.mem_filter.mp a.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ a.1, haj, ha'.2.2⟩
    have heq : T.restRepFamily i a = T.restRepFamily j ⟨a.1, ha_mem⟩ :=
      Sum.inl.inj ((T.item_eq_inl_restRepFamily i a).symm.trans
        (T.item_eq_inl_restRepFamily j ⟨a.1, ha_mem⟩))
    have hsub : InAdd (T.restRep j) (T.restRepFamily i a) :=
      (T.inAdd_restRep_indec_iff j (T.restRepFamily_indec i a)).mpr
        ⟨⟨a.1, ha_mem⟩, ⟨heq ▸ RepIso.refl _⟩⟩
    exact inAdd_hom_left (hom_restRep_brick_subsingleton hB₀ hacyc T j) hsub

/-- **(B3)**: If `i` is green and `j` is red (`i ≠ j`), then `Hom(B_i, B_j) = 0` and
`Ext1(B_i, B_j) = 0` (so `eulerOp(B_i, B_j) = 0`). -/
theorem brick_hom_ext1_zero_of_green_red (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (T : SupportTilt hB₀) {i j : Fin n}
    (hij : i ≠ j) (hGi : T.isGreen hB₀ hacyc i) (hRj : ¬ T.isGreen hB₀ hacyc j) :
    Subsingleton (RepHom (brick hB₀ hacyc T i) (brick hB₀ hacyc T j)) ∧
      Subsingleton (RepExt1 (brick hB₀ hacyc T i) (brick hB₀ hacyc T j)) := by
  let B_i := brick hB₀ hacyc T i
  let B_j := brick hB₀ hacyc T j
  let X_Bi := bongartzComp hB₀ hacyc T i
  have hXBi_add : InAdd (T.restRep j) X_Bi := by
    rw [isGreen_iff] at hGi
    cases hTi : T.item i with
    | inl X =>
      rw [hTi] at hGi
      rcases hGi with ⟨e⟩
      have hi_mem : i ∈ T.restRepIdx j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij, by simp [hTi]⟩
      have heq := Sum.inl.inj ((T.item_eq_inl_restRepFamily j ⟨i, hi_mem⟩).symm.trans hTi)
      exact (T.inAdd_restRep_indec_iff j (bongartzComp_indec hB₀ hacyc T i)).mpr
        ⟨⟨i, hi_mem⟩, ⟨e.symm.trans (heq ▸ RepIso.refl X)⟩⟩
    | inr _ => rw [hTi] at hGi; exact hGi.elim
  have hHom_XBi_Bj : Subsingleton (RepHom X_Bi B_j) :=
    inAdd_hom_left (hom_restRep_brick_subsingleton hB₀ hacyc T j) hXBi_add
  have hExt_XBi_Bj : Subsingleton (RepExt1 X_Bi B_j) :=
    inAdd_ext1_left (ext1_restRep_brick_subsingleton hB₀ hacyc T j) hXBi_add
  rcases exists_brick_shortExact hB₀ hacyc T i with ⟨U''_i, g_i, hg_i, hse_i⟩
  have hHom_Bi_Bj : Subsingleton (RepHom B_i B_j) :=
    ⟨fun φ₁ φ₂ ↦ hse_i.preComp_hom_injective B_j (hHom_XBi_Bj.elim _ _)⟩
  have hHom_U''i_Bj : Subsingleton (RepHom U''_i B_j) :=
    inAdd_hom_left (hom_restRep_brick_zero_of_ne_red hB₀ hacyc T hij hRj) hg_i.1
  have hExt_Bi_Bj : Subsingleton (RepExt1 B_i B_j) := by
    refine ⟨fun η₁ η₂ ↦ ?_⟩
    have hmem : η₁ - η₂ ∈ LinearMap.range (hse_i.connContra B_j) := by
      rw [hse_i.range_connContra_eq_ker_preComp B_j]
      exact hExt_XBi_Bj.elim _ _
    rcases hmem with ⟨h, hh⟩
    rw [hHom_U''i_Bj.elim h 0, map_zero] at hh
    exact sub_eq_zero.mp hh.symm
  exact ⟨hHom_Bi_Bj, hExt_Bi_Bj⟩

/-- **(B1)**: If `i ≠ j` are both green, then `Hom(B_i, B_j) = 0` and at least one of
`Ext1(B_i, B_j)` or `Ext1(B_j, B_i)` vanishes. -/
theorem brick_green_green (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) {i j : Fin n}
    (hij : i ≠ j) (hGi : T.isGreen hB₀ hacyc i) (hGj : T.isGreen hB₀ hacyc j) :
    Subsingleton (RepHom (brick hB₀ hacyc T i) (brick hB₀ hacyc T j)) ∧
      (Subsingleton (RepExt1 (brick hB₀ hacyc T i) (brick hB₀ hacyc T j)) ∨
        Subsingleton (RepExt1 (brick hB₀ hacyc T j) (brick hB₀ hacyc T i))) := by
  have hHom_one : ∀ {a b : Fin n}, a ≠ b → T.isGreen hB₀ hacyc a →
      Subsingleton (RepHom (brick hB₀ hacyc T a) (brick hB₀ hacyc T b)) ∧
        Subsingleton (RepExt1 (bongartzComp hB₀ hacyc T a) (brick hB₀ hacyc T b)) := by
    intro a b hab hGa
    have hXBa_add : InAdd (T.restRep b) (bongartzComp hB₀ hacyc T a) := by
      rw [isGreen_iff] at hGa
      cases hTa : T.item a with
      | inl X =>
        rw [hTa] at hGa
        rcases hGa with ⟨e⟩
        have ha_mem : a ∈ T.restRepIdx b :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab, by simp [hTa]⟩
        have heq := Sum.inl.inj ((T.item_eq_inl_restRepFamily b ⟨a, ha_mem⟩).symm.trans hTa)
        exact (T.inAdd_restRep_indec_iff b (bongartzComp_indec hB₀ hacyc T a)).mpr
          ⟨⟨a, ha_mem⟩, ⟨e.symm.trans (heq ▸ RepIso.refl X)⟩⟩
      | inr _ => rw [hTa] at hGa; exact hGa.elim
    have hHomX : Subsingleton (RepHom (bongartzComp hB₀ hacyc T a) (brick hB₀ hacyc T b)) :=
      inAdd_hom_left (hom_restRep_brick_subsingleton hB₀ hacyc T b) hXBa_add
    have hExtX : Subsingleton (RepExt1 (bongartzComp hB₀ hacyc T a) (brick hB₀ hacyc T b)) :=
      inAdd_ext1_left (ext1_restRep_brick_subsingleton hB₀ hacyc T b) hXBa_add
    rcases exists_brick_shortExact hB₀ hacyc T a with ⟨_, _, _, hse_a⟩
    exact ⟨⟨fun φ₁ φ₂ ↦ hse_a.preComp_hom_injective _ (hHomX.elim _ _)⟩, hExtX⟩
  refine ⟨(hHom_one hij hGi).1, ?_⟩
  have hnz_hom : ∀ {a b : Fin n}, a ≠ b → T.isGreen hB₀ hacyc a →
      T.isGreen hB₀ hacyc b →
      ¬ Subsingleton (RepExt1 (brick hB₀ hacyc T a) (brick hB₀ hacyc T b)) →
      ¬ Subsingleton (RepHom (bongartzComp hB₀ hacyc T b) (bongartzComp hB₀ hacyc T a)) := by
    intro a b hab hGa hGb hExt_ne hHomBA
    rcases exists_brick_shortExact hB₀ hacyc T a with ⟨U''_a, g_a, hg_a, hse_a⟩
    have hExtX := (hHom_one hab hGa).2
    have hU''_ne : ¬ Subsingleton (RepHom U''_a (brick hB₀ hacyc T b)) := by
      intro hU''0
      apply hExt_ne
      refine ⟨fun η₁ η₂ ↦ ?_⟩
      have hmem : η₁ - η₂ ∈ LinearMap.range (hse_a.connContra (brick hB₀ hacyc T b)) := by
        rw [hse_a.range_connContra_eq_ker_preComp _]
        exact hExtX.elim _ _
      rcases hmem with ⟨h, hh⟩
      rw [hU''0.elim h 0, map_zero] at hh
      exact sub_eq_zero.mp hh.symm
    rcases exists_indec_decomp U''_a with ⟨m, F, hF, ⟨eF⟩⟩
    have hex_t : ∃ t : Fin m, ¬ Subsingleton (RepHom (F t) (brick hB₀ hacyc T b)) := by
      by_contra hall
      push Not at hall
      apply hU''_ne
      exact (eF.homEquivLeft _).toEquiv.subsingleton_congr.mp
        ((homPiLeft F _).toEquiv.subsingleton_congr.mpr (@Pi.instSubsingleton _ _ hall))
    rcases hex_t with ⟨t, ht⟩
    cases m with
    | zero => exact Fin.elim0 t
    | succ m' =>
      have hFt_add : InAdd (T.restRep a) (F t) := by
        have eSplit : RepIso (prodRep (piRep fun u : Fin m' ↦ F (t.succAbove u)) (F t)) U''_a :=
          (RepIso.prodComm _ _).trans ((RepIso.piSplitAt F t).symm.trans eF.symm)
        exact inAdd_trans hg_a.1 (inAdd_directSummand eSplit (inAdd_self U''_a))
      rcases (T.inAdd_restRep_indec_iff a (hF t)).mp hFt_add with ⟨r, ⟨er⟩⟩
      have hrb : r.1 = b := by
        by_contra hne
        have hr_mem : r.1 ∈ T.restRepIdx b := by
          have hr' := Finset.mem_filter.mp r.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ r.1, hne, hr'.2.2⟩
        have heq := Sum.inl.inj ((T.item_eq_inl_restRepFamily a r).symm.trans
          (T.item_eq_inl_restRepFamily b ⟨r.1, hr_mem⟩))
        have hSubB : InAdd (T.restRep b) (F t) :=
          (T.inAdd_restRep_indec_iff b (hF t)).mpr
            ⟨⟨r.1, hr_mem⟩, ⟨er.trans (heq ▸ RepIso.refl _)⟩⟩
        exact ht (inAdd_hom_left (hom_restRep_brick_subsingleton hB₀ hacyc T b) hSubB)
      have hTb_inl := T.item_eq_inl_restRepFamily a r
      rw [hrb] at hTb_inl
      rw [isGreen_iff] at hGb
      rw [hTb_inl] at hGb
      rcases hGb with ⟨eb⟩
      let eB_Ft : RepIso (bongartzComp hB₀ hacyc T b) (F t) := eb.symm.trans er.symm
      let ι : RepHom (bongartzComp hB₀ hacyc T b) U''_a :=
        eF.invHom.comp ((piIncl F t).comp eB_Ft.toHom)
      have hι_mono : ι.IsMono :=
        RepHom.isMono_comp (fun v ↦ (eF.toLinearEquiv v).symm.injective)
          (RepHom.isMono_comp (piIncl_isMono F t) (fun v ↦ (eB_Ft.toLinearEquiv v).injective))
      have hcomp_mono : (g_a.comp ι).IsMono := RepHom.isMono_comp hse_a.mono hι_mono
      have hcomp_0 : g_a.comp ι = 0 := hHomBA.elim _ _
      apply (bongartzComp_indec hB₀ hacyc T b).1
      rw [totalDim_eq_zero_iff]
      intro v
      refine ⟨fun x y ↦ hcomp_mono v ?_⟩
      have hx := congr_arg (fun φ : RepHom _ _ ↦ φ.apply v x) hcomp_0
      have hy := congr_arg (fun φ : RepHom _ _ ↦ φ.apply v y) hcomp_0
      exact hx.trans hy.symm
  by_contra hboth
  push Not at hboth
  have h1 := hnz_hom hij hGi hGj (not_subsingleton_iff_nontrivial.mpr hboth.1)
  have h2 := hnz_hom hij.symm hGj hGi (not_subsingleton_iff_nontrivial.mpr hboth.2)
  rw [isGreen_iff] at hGi; rw [isGreen_iff] at hGj
  cases hTi : T.item i with
  | inr _ => rw [hTi] at hGi; exact hGi.elim
  | inl X_i =>
    rw [hTi] at hGi; rcases hGi with ⟨ei⟩
    cases hTj : T.item j with
    | inr _ => rw [hTj] at hGj; exact hGj.elim
    | inl X_j =>
      rw [hTj] at hGj; rcases hGj with ⟨ej⟩
      rcases rigid_hom_zero_or_swap (T.indec i X_i hTi) (T.indec j X_j hTj)
          (T.pair_rep i j X_i X_j hij hTi hTj)
          (T.rigid i i X_i X_i hTi hTi) (T.rigid i j X_i X_j hTi hTj)
          (T.rigid j i X_j X_i hTj hTi) (T.rigid j j X_j X_j hTj hTj) with hXY | hYX
      · exact h2
          (((ei.homEquivLeft _).trans (ej.homEquivRight _).symm).toEquiv.subsingleton_congr.mpr
            hXY)
      · exact h1
          (((ej.homEquivLeft _).trans (ei.homEquivRight _).symm).toEquiv.subsingleton_congr.mpr
            hYX)

/-- **(B2)**: If `i ≠ j` are both red, then `Hom(B_i, B_j) = 0` and at least one of
`Ext1(B_i, B_j)` or `Ext1(B_j, B_i)` vanishes. -/
theorem brick_red_red (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) {i j : Fin n}
    (hij : i ≠ j) (hRi : ¬ T.isGreen hB₀ hacyc i) (hRj : ¬ T.isGreen hB₀ hacyc j) :
    Subsingleton (RepHom (brick hB₀ hacyc T i) (brick hB₀ hacyc T j)) ∧
      (Subsingleton (RepExt1 (brick hB₀ hacyc T i) (brick hB₀ hacyc T j)) ∨
        Subsingleton (RepExt1 (brick hB₀ hacyc T j) (brick hB₀ hacyc T i))) := by
  have hHom_one : ∀ {a b : Fin n}, a ≠ b → ¬ T.isGreen hB₀ hacyc a →
      ¬ T.isGreen hB₀ hacyc b →
      Subsingleton (RepHom (brick hB₀ hacyc T a) (brick hB₀ hacyc T b)) := by
    intro a b hab hRa hRb
    let B_b := brick hB₀ hacyc T b
    rcases exists_brick_shortExact hB₀ hacyc T a with ⟨_, _, _, hse_a⟩
    have hHomX : Subsingleton (RepHom (bongartzComp hB₀ hacyc T a) B_b) := by
      cases hTa : T.item a with
      | inl X_Ra =>
        rcases T.exists_exchange_seq_inl hB₀ hacyc a hTa hRa with ⟨U', f, q, hU'_add, hse⟩
        have hHomU' : Subsingleton (RepHom U' B_b) :=
          inAdd_hom_left (hom_restRep_brick_zero_of_ne_red hB₀ hacyc T hab hRb) hU'_add
        have ha_mem : a ∈ T.restRepIdx b :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab, by simp [hTa]⟩
        have heq := Sum.inl.inj ((T.item_eq_inl_restRepFamily b ⟨a, ha_mem⟩).symm.trans hTa)
        have hXRa_add : InAdd (T.restRep b) X_Ra :=
          (T.inAdd_restRep_indec_iff b (T.indec a X_Ra hTa)).mpr
            ⟨⟨a, ha_mem⟩, ⟨heq ▸ RepIso.refl X_Ra⟩⟩
        have hExtXRa : Subsingleton (RepExt1 X_Ra B_b) :=
          inAdd_ext1_left (ext1_restRep_brick_subsingleton hB₀ hacyc T b) hXRa_add
        refine ⟨fun φ₁ φ₂ ↦ ?_⟩
        have hmem : φ₁ - φ₂ ∈ LinearMap.range (RepHom.preComp (W := B_b) f) := by
          rw [hse.range_preComp_hom_eq_ker_connContra B_b]
          exact hExtXRa.elim _ _
        rcases hmem with ⟨h, hh⟩
        rw [hHomU'.elim h 0, map_zero] at hh
        exact sub_eq_zero.mp hh.symm
      | inr v_a =>
        rcases T.exists_exchange_seq_inr hB₀ hacyc a hTa with ⟨U', ι, f, hU'_add, hse⟩
        have hHomU' : Subsingleton (RepHom U' B_b) :=
          inAdd_hom_left (hom_restRep_brick_zero_of_ne_red hB₀ hacyc T hab hRb) hU'_add
        have hva_mem : v_a ∈ T.restQ b := (T.mem_restQ_iff b v_a).mpr ⟨a, hab, hTa⟩
        have hBb_va : Subsingleton (B_b.space v_a) := brick_inSubcat hB₀ hacyc T b v_a hva_mem
        have hHomPa : Subsingleton (RepHom (relProjRep hB₀ hacyc (T.restQ a) v_a) B_b) := by
          have hse_P := ShortExact.ofSubrep (relProjTrace hB₀ hacyc (T.restQ a) v_a)
          have hHomProj : Subsingleton (RepHom (projRep hB₀ hacyc v_a) B_b) :=
            (homProjEquiv hB₀ hacyc v_a B_b).toEquiv.subsingleton_congr.mpr hBb_va
          exact ⟨fun φ₁ φ₂ ↦ hse_P.preComp_hom_injective B_b (hHomProj.elim _ _)⟩
        refine ⟨fun φ₁ φ₂ ↦ ?_⟩
        have hmem : φ₁ - φ₂ ∈ LinearMap.range (RepHom.preComp (W := B_b) f) := by
          rw [hse.range_preComp_hom_eq_ker B_b]
          exact hHomPa.elim _ _
        rcases hmem with ⟨h, hh⟩
        rw [hHomU'.elim h 0, map_zero] at hh
        exact sub_eq_zero.mp hh.symm
    exact ⟨fun φ₁ φ₂ ↦ hse_a.preComp_hom_injective B_b (hHomX.elim _ _)⟩
  refine ⟨hHom_one hij hRi hRj, ?_⟩
  have hExt_lift : ∀ {a b : Fin n}, a ≠ b → ¬ T.isGreen hB₀ hacyc b →
      Subsingleton (RepExt1 (bongartzComp hB₀ hacyc T a) (brick hB₀ hacyc T b)) →
      Subsingleton (RepExt1 (brick hB₀ hacyc T a) (brick hB₀ hacyc T b)) := by
    intro a b hab hRb hExtX
    rcases exists_brick_shortExact hB₀ hacyc T a with ⟨U''_a, _, hg_a, hse_a⟩
    have hHomU'' : Subsingleton (RepHom U''_a (brick hB₀ hacyc T b)) :=
      inAdd_hom_left (hom_restRep_brick_zero_of_ne_red hB₀ hacyc T hab hRb) hg_a.1
    refine ⟨fun η₁ η₂ ↦ ?_⟩
    have hmem : η₁ - η₂ ∈ LinearMap.range (hse_a.connContra (brick hB₀ hacyc T b)) := by
      rw [hse_a.range_connContra_eq_ker_preComp _]
      exact hExtX.elim _ _
    rcases hmem with ⟨h, hh⟩
    rw [hHomU''.elim h 0, map_zero] at hh
    exact sub_eq_zero.mp hh.symm
  have hUa_in_Ub_of_inr : ∀ {a b : Fin n} {v_b : Fin n}, T.item b = Sum.inr v_b →
      InAdd (T.restRep b) (T.restRep a) := by
    intro a b v_b hTb
    refine inAdd_piRep fun r ↦ ?_
    have hrb : r.1 ≠ b := by
      intro h
      have hL := (Finset.mem_filter.mp r.2).2.2
      rw [h, hTb] at hL; simp at hL
    have hr_mem : r.1 ∈ T.restRepIdx b :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r.1, hrb, (Finset.mem_filter.mp r.2).2.2⟩
    have heq := Sum.inl.inj ((T.item_eq_inl_restRepFamily a r).symm.trans
      (T.item_eq_inl_restRepFamily b ⟨r.1, hr_mem⟩))
    exact (T.inAdd_restRep_indec_iff b (T.restRepFamily_indec a r)).mpr
      ⟨⟨r.1, hr_mem⟩, ⟨heq ▸ RepIso.refl _⟩⟩
  cases hTi : T.item i with
  | inr v_i =>
    cases hTj : T.item j with
    | inl X_Rj =>
      right
      apply hExt_lift hij.symm hRi
      rcases T.exists_exchange_seq_inl hB₀ hacyc j hTj hRj with ⟨U', f, _, hU'_add, hse⟩
      have hU'_in : InAdd (T.restRep i) U' := inAdd_trans (hUa_in_Ub_of_inr hTi) hU'_add
      exact ShortExact.ext1_subsingleton_of_mono f hse.mono (brick hB₀ hacyc T i)
        (inAdd_ext1_left (ext1_restRep_brick_subsingleton hB₀ hacyc T i) hU'_in)
    | inr v_j =>
      have hv_ne : v_i ≠ v_j := fun h ↦ T.pair_shift i j v_i v_j hij hTi hTj h
      have hExt_trans : ∀ {a b : Fin n} {v_a v_b : Fin n}, a ≠ b → v_a ≠ v_b →
          T.item a = Sum.inr v_a → T.item b = Sum.inr v_b → ¬ T.isGreen hB₀ hacyc b →
          ¬ Subsingleton (RepExt1 (brick hB₀ hacyc T a) (brick hB₀ hacyc T b)) →
          Relation.TransGen (HasDiagramArrow B₀) v_b v_a := by
        intro a b v_a v_b hab hvn hTa hTb hRb hExt_ne
        by_contra hno
        apply hExt_ne
        apply hExt_lift hab hRb
        rcases T.exists_exchange_seq_inr hB₀ hacyc a hTa with ⟨U', ι, f, hU'_add, hse⟩
        have hU'_in : InAdd (T.restRep b) U' := inAdd_trans (hUa_in_Ub_of_inr hTb) hU'_add
        have hExtU' : Subsingleton (RepExt1 U' (brick hB₀ hacyc T b)) :=
          inAdd_ext1_left (ext1_restRep_brick_subsingleton hB₀ hacyc T b) hU'_in
        have hExtPa : Subsingleton (RepExt1 (relProjRep hB₀ hacyc (T.restQ a) v_a)
            (brick hB₀ hacyc T b)) := by
          have hse_P := ShortExact.ofSubrep (relProjTrace hB₀ hacyc (T.restQ a) v_a)
          have hTr_add := relProjTrace_is_directSummand hB₀ hacyc (T.restQ a) v_a
          have hSub_va_vb : Subsingleton ((projRep hB₀ hacyc v_a).space v_b) :=
            projRep_space_subsingleton_of_not_transGen hB₀ hacyc hvn.symm hno
          have hHom_Pvb_Pva : Subsingleton (RepHom (projRep hB₀ hacyc v_b)
              (projRep hB₀ hacyc v_a)) :=
            (homProjEquiv hB₀ hacyc v_b _).toEquiv.subsingleton_congr.mpr hSub_va_vb
          have hHom_Tr_Bb : Subsingleton (RepHom
              (relProjTrace hB₀ hacyc (T.restQ a) v_a).toRep (brick hB₀ hacyc T b)) := by
            rcases exists_indec_decomp (relProjTrace hB₀ hacyc (T.restQ a) v_a).toRep
              with ⟨m, F, hF, ⟨eF⟩⟩
            refine (eF.homEquivLeft _).toEquiv.subsingleton_congr.mp
              ((homPiLeft F _).toEquiv.subsingleton_congr.mpr
                (@Pi.instSubsingleton _ _ fun t ↦ ?_))
            cases m with
            | zero => exact Fin.elim0 t
            | succ m' =>
              have eSplit : RepIso (prodRep (piRep fun u : Fin m' ↦ F (t.succAbove u)) (F t))
                  (relProjTrace hB₀ hacyc (T.restQ a) v_a).toRep :=
                (RepIso.prodComm _ _).trans ((RepIso.piSplitAt F t).symm.trans eF.symm)
              have hFt_in : InAdd (projOfFinset hB₀ hacyc (T.restQ a)) (F t) :=
                inAdd_trans hTr_add (inAdd_directSummand eSplit (inAdd_self _))
              rcases (inAdd_piRep_indec_iff
                  (fun q : T.restQ a ↦ isIndec_projRep hB₀ hacyc q.1) (hF t)).mp hFt_in
                with ⟨q, ⟨eq⟩⟩
              have hq_ne : q.1 ≠ v_b := by
                intro hqeq
                have e_qv : RepIso (projRep hB₀ hacyc v_b) (projRep hB₀ hacyc q.1) := by
                  rw [hqeq]; exact RepIso.refl _
                let ι_t : RepHom (projRep hB₀ hacyc v_b) (projRep hB₀ hacyc v_a) :=
                  (relProjTrace hB₀ hacyc (T.restQ a) v_a).incl.comp
                    (eF.invHom.comp ((piIncl F t).comp (eq.invHom.comp e_qv.toHom)))
                have hι_mono : ι_t.IsMono :=
                  RepHom.isMono_comp (relProjTrace hB₀ hacyc (T.restQ a) v_a).incl_isMono
                    (RepHom.isMono_comp (fun v ↦ (eF.toLinearEquiv v).symm.injective)
                      (RepHom.isMono_comp (piIncl_isMono F t)
                        (RepHom.isMono_comp (fun v ↦ (eq.toLinearEquiv v).symm.injective)
                          (fun v ↦ (e_qv.toLinearEquiv v).injective))))
                have h0 : ι_t = 0 := hHom_Pvb_Pva.elim _ _
                apply (isIndec_projRep hB₀ hacyc v_b).1
                rw [totalDim_eq_zero_iff]
                intro v
                refine ⟨fun x y ↦ hι_mono v ?_⟩
                have hx := congr_arg (fun φ : RepHom _ _ ↦ φ.apply v x) h0
                have hy := congr_arg (fun φ : RepHom _ _ ↦ φ.apply v y) h0
                exact hx.trans hy.symm
              have hq_mem_b : q.1 ∈ T.restQ b := by
                rcases (T.mem_restQ_iff a q.1).mp q.2 with ⟨r, _, hr⟩
                have hrb : r ≠ b := by
                  intro hrb; subst hrb; rw [hTb] at hr; exact hq_ne (Sum.inr.inj hr).symm
                exact (T.mem_restQ_iff b q.1).mpr ⟨r, hrb, hr⟩
              have hHom_q_Bb : Subsingleton (RepHom (projRep hB₀ hacyc q.1)
                  (brick hB₀ hacyc T b)) :=
                (homProjEquiv hB₀ hacyc q.1 _).toEquiv.subsingleton_congr.mpr
                  (brick_inSubcat hB₀ hacyc T b q.1 hq_mem_b)
              exact (eq.homEquivLeft _).toEquiv.subsingleton_congr.mp hHom_q_Bb
          refine ⟨fun η₁ η₂ ↦ ?_⟩
          have hmem :
              η₁ - η₂ ∈ LinearMap.range (hse_P.connContra (brick hB₀ hacyc T b)) := by
            rw [hse_P.range_connContra_eq_ker_preComp _]
            exact (ext1_projRep_subsingleton hB₀ hacyc v_a _).elim _ _
          rcases hmem with ⟨h, hh⟩
          rw [hHom_Tr_Bb.elim h 0, map_zero] at hh
          exact sub_eq_zero.mp hh.symm
        exact hse.ext1_middle_subsingleton_left (brick hB₀ hacyc T b) hExtPa hExtU'
      by_contra hboth
      push Not at hboth
      have h1 := hExt_trans hij hv_ne hTi hTj hRj
        (not_subsingleton_iff_nontrivial.mpr hboth.1)
      have h2 := hExt_trans hij.symm hv_ne.symm hTj hTi hRi
        (not_subsingleton_iff_nontrivial.mpr hboth.2)
      exact hacyc v_i (Relation.TransGen.trans h2 h1)
  | inl X_Ri =>
    cases hTj : T.item j with
    | inr v_j =>
      left
      apply hExt_lift hij hRj
      rcases T.exists_exchange_seq_inl hB₀ hacyc i hTi hRi with ⟨U', f, _, hU'_add, hse⟩
      have hU'_in : InAdd (T.restRep j) U' := inAdd_trans (hUa_in_Ub_of_inr hTj) hU'_add
      exact ShortExact.ext1_subsingleton_of_mono f hse.mono (brick hB₀ hacyc T j)
        (inAdd_ext1_left (ext1_restRep_brick_subsingleton hB₀ hacyc T j) hU'_in)
    | inl X_Rj =>
      have hnz_hom : ∀ {a b : Fin n} {X_Ra X_Rb : SpeciesRep hB₀}, a ≠ b →
          T.item a = Sum.inl X_Ra → T.item b = Sum.inl X_Rb →
          ¬ T.isGreen hB₀ hacyc a → ¬ T.isGreen hB₀ hacyc b →
          ¬ Subsingleton (RepExt1 (brick hB₀ hacyc T a) (brick hB₀ hacyc T b)) →
          ¬ Subsingleton (RepHom X_Rb X_Ra) := by
        intro a b X_Ra X_Rb hab hTa hTb hRa hRb hExt_ne hHomBA
        rcases T.exists_exchange_seq_inl hB₀ hacyc a hTa hRa with ⟨U', f, q, hU'_add, hse⟩
        have hExtU'_ne : ¬ Subsingleton (RepExt1 U' (brick hB₀ hacyc T b)) := fun h0 ↦
          hExt_ne (hExt_lift hab hRb (ShortExact.ext1_subsingleton_of_mono f hse.mono _ h0))
        rcases exists_indec_decomp U' with ⟨m, F, hF, ⟨eF⟩⟩
        have hex_t : ∃ t : Fin m, ¬ Subsingleton (RepExt1 (F t) (brick hB₀ hacyc T b)) := by
          by_contra hall
          push Not at hall
          apply hExtU'_ne
          exact (eF.ext1EquivLeft _).toEquiv.subsingleton_congr.mp
            ((ext1PiLeft F _).toEquiv.subsingleton_congr.mpr (@Pi.instSubsingleton _ _ hall))
        rcases hex_t with ⟨t, ht⟩
        cases m with
        | zero => exact Fin.elim0 t
        | succ m' =>
          let K := piRep fun u : Fin m' ↦ F (t.succAbove u)
          have eSplit : RepIso (prodRep (F t) K) U' :=
            (RepIso.piSplitAt F t).symm.trans eF.symm
          have hFt_add : InAdd (T.restRep a) (F t) :=
            inAdd_trans hU'_add
              (inAdd_directSummand ((RepIso.prodComm K (F t)).trans eSplit) (inAdd_self U'))
          rcases (T.inAdd_restRep_indec_iff a (hF t)).mp hFt_add with ⟨r, ⟨er⟩⟩
          have hrb : r.1 = b := by
            by_contra hne
            have hr_mem : r.1 ∈ T.restRepIdx b :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ r.1, hne, (Finset.mem_filter.mp r.2).2.2⟩
            have heq := Sum.inl.inj ((T.item_eq_inl_restRepFamily a r).symm.trans
              (T.item_eq_inl_restRepFamily b ⟨r.1, hr_mem⟩))
            have hSubB : InAdd (T.restRep b) (F t) :=
              (T.inAdd_restRep_indec_iff b (hF t)).mpr
                ⟨⟨r.1, hr_mem⟩, ⟨er.trans (heq ▸ RepIso.refl _)⟩⟩
            exact ht (inAdd_ext1_left (ext1_restRep_brick_subsingleton hB₀ hacyc T b) hSubB)
          have heq_Rb : T.restRepFamily a r = X_Rb := by
            have h1 := T.item_eq_inl_restRepFamily a r
            rw [hrb] at h1
            exact Sum.inl.inj (h1.symm.trans hTb)
          have eFt_Rb : RepIso (F t) X_Rb := er.trans (heq_Rb ▸ RepIso.refl X_Rb)
          have hne0 := shortExact_quot_ne_zero_on_summand hse hU'_add
            (bongartzComp_indec hB₀ hacyc T a) (bongartzComp_not_inAdd hB₀ hacyc T a)
            eSplit (hF t).1
          apply hne0
          have hHom_Ft_Ra : Subsingleton (RepHom (F t) X_Ra) :=
            (eFt_Rb.homEquivLeft X_Ra).toEquiv.subsingleton_congr.mp hHomBA
          exact hHom_Ft_Ra.elim _ _
      by_contra hboth
      push Not at hboth
      have h1 := hnz_hom hij hTi hTj hRi hRj
        (not_subsingleton_iff_nontrivial.mpr hboth.1)
      have h2 := hnz_hom hij.symm hTj hTi hRj hRi
        (not_subsingleton_iff_nontrivial.mpr hboth.2)
      rcases rigid_hom_zero_or_swap (T.indec i X_Ri hTi) (T.indec j X_Rj hTj)
          (T.pair_rep i j X_Ri X_Rj hij hTi hTj)
          (T.rigid i i X_Ri X_Ri hTi hTi) (T.rigid i j X_Ri X_Rj hTi hTj)
          (T.rigid j i X_Rj X_Ri hTj hTi) (T.rigid j j X_Rj X_Rj hTj hTj) with hXY | hYX
      · exact h2 hXY
      · exact h1 hYX

end SupportTilt

end SpeciesRep

end TauCeti
