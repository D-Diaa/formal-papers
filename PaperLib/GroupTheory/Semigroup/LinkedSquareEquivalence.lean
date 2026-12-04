module

public import PaperLib.GroupTheory.Semigroup.LinkedSquareCorollaries

/-!
# Singular-Square Conversions and Presentation Equivalence

Conversions between linked squares and singular squares, and the presentation equivalence
between `linkedSquareRels` and `oneRels T ∪ invRels e₀ ∪ sqRels e₀` for maximal subgroups
of $\mathrm{PG}(P(S))$:

1. **Passage to singular squares (`la:LSSS-SSLS`)**:
   - `Semigroup.linkedSquare_to_udSingularSquare`: every $p$-linked diamond yields two
     UD-singular squares singularised by $p$.
   - `Semigroup.lrSingularSquare_to_projection_lrSingularSquare`: an LR-singular square
     singularised by $p q$ splits into two projection-singularised LR squares.
   - `Semigroup.lrSingularSquare_projection_to_linkedTriangle_and_linkedSquare`: a
     projection-singularised LR square produces two linked triangles and two linked squares.
2. **Presentation equivalence (`pr:coreq`)**:
   - `Semigroup.normalClosure_linkedSquareRels_eq_singularSquare`: when $P_D \subseteq T$,
     `linkedSquareRels e₀ T` and `oneRels T ∪ invRels e₀ ∪ sqRels e₀` generate the same
     normal subgroup of `FreeGroup (DIdempotent e₀)`.
   - `Semigroup.linkedSquareMulEquivSingularSquare` and
     `Semigroup.linkedSquareMulEquivPGMaximalSubgroup`.

## Main declarations

- `Semigroup.linkedSquare_to_udSingularSquare`
- `Semigroup.lrSingularSquare_to_projection_lrSingularSquare`
- `Semigroup.lrSingularSquare_projection_to_linkedTriangle_and_linkedSquare`
- `Semigroup.normalClosure_linkedSquareRels_eq_singularSquare`
- `Semigroup.linkedSquareMulEquivSingularSquare`, `Semigroup.linkedSquareMulEquivSingularSquare_of`,
  `Semigroup.linkedSquareMulEquivSingularSquare_symm_of`
- `Semigroup.linkedSquareMulEquivPGMaximalSubgroup`
- `Semigroup.exists_nontrivial_linkedSquareEquivalence_witnesses`
-/

@[expose] public section

universe u

namespace Semigroup

open RegularStarSemigroup

/-! ### 1. Passage to Singular Squares and Presentation Equivalence (`la:LSSS-SSLS`, `pr:coreq`) -/

section SingularSquareEquivalence

variable {S : Type u} [RegularStarSemigroup S]

/-- **Linked square to UD-singular squares** (`la:LSSS-SSLS`(1)): a $p$-linked diamond
$(s, u; v, w)$ produces two UD-singular squares singularised by $p$. -/
theorem linkedSquare_to_udSingularSquare {s u v w p : S}
    (h : IsLinkedDiamondWith s u v w p) :
    IsUDSingularSquareWith (s * v) (s * w) v (v * w) p ∧
      IsUDSingularSquareWith (u * v) (u * w) (w * v) w p := by
  rcases isLinkedDiamondWith_iff.mp h with ⟨_, _, hv, hw, hp, _, _, _, _, hps, hpu⟩
  have hpv : p * v = v := by rw [← hps]; simp only [← mul_assoc, hp.1]
  have hvp : v * p = v := by
    rw [← hps, mul_assoc p s p, mul_assoc, mul_assoc, hp.1, ← mul_assoc]
  have hpw : p * w = w := by rw [← hpu]; simp only [← mul_assoc, hp.1]
  have hwp : w * p = w := by
    rw [← hpu, mul_assoc p u p, mul_assoc, mul_assoc, hp.1, ← mul_assoc]
  have hsq := h.isLinkedSquareWith.1
  have h1 := isUDSingularSquareWith_of_greenR hsq.1 hsq.2.1 hp.1 hsq.2.2.2.2.1
    (by rw [mul_assoc, hvp]) (by rw [mul_assoc, hwp])
  have h2 := isUDSingularSquareWith_of_greenR hsq.2.2.1 hsq.2.2.2.1 hp.1 hsq.2.2.2.2.2.1
    (by rw [mul_assoc, hvp]) (by rw [mul_assoc, hwp])
  rw [show p * (s * v) = v by nth_rw 1 [← hpv]; simp only [← mul_assoc]; rw [hps, hv.1],
    show p * (s * w) = v * w by nth_rw 1 [← hpw]; simp only [← mul_assoc]; rw [hps]] at h1
  rw [show p * (u * v) = w * v by nth_rw 1 [← hpv]; simp only [← mul_assoc]; rw [hpu],
    show p * (u * w) = w by nth_rw 1 [← hpw]; simp only [← mul_assoc]; rw [hpu, hw.1]] at h2
  exact ⟨h1, h2⟩

/-- **LR-singular square by `p * q` to projection-singularised LR squares** (`la:LSSS-SSLS`(2)). -/
theorem lrSingularSquare_to_projection_lrSingularSquare {e f g h p q : S}
    (hsq : IsLRSingularSquareWith e f g h (p * q)) (hp : p ∈ projections S)
    (hF : AreFriendly p q) :
    IsLRSingularSquareWith e (e * p) g (g * p) p ∧
      IsLRSingularSquareWith f (e * p) h (g * p) p := by
  rcases isLRSingularSquareWith_iff.mp hsq with ⟨sq, _, hpqe, hpqg, hepq, hgpq⟩
  have hpe : p * e = e := by rw [← hpqe, ← mul_assoc, ← mul_assoc, hp.1]
  have hpg : p * g = g := by rw [← hpqg, ← mul_assoc, ← mul_assoc, hp.1]
  have hpf : p * f = f := by rw [← hepq, ← mul_assoc, hpe]
  have hph : p * h = h := by rw [← hgpq, ← mul_assoc, hpg]
  have hfp : f * p = e * p := by rw [← hepq, mul_assoc, hF.1]
  have hhp : h * p = g * p := by rw [← hgpq, mul_assoc, hF.1]
  refine ⟨isLRSingularSquareWith_of_greenL sq.1 sq.2.2.1 hp.1 sq.2.2.2.2.2.2.1 hpe hpg, ?_⟩
  simpa only [← hfp, ← hhp] using
    isLRSingularSquareWith_of_greenL sq.2.1 sq.2.2.2.1 hp.1 sq.2.2.2.2.2.2.2 hpf hph

/-- **Projection-singularised LR square to linked triangles and linked squares**
(`la:LSSS-SSLS`(3)). -/
theorem lrSingularSquare_projection_to_linkedTriangle_and_linkedSquare {e f g h p : S}
    (hsq : IsLRSingularSquareWith e f g h p) (hp : p ∈ projections S) :
    IsLinkedTriangleWith (e * star e) (star e * e) (star f * f) p ∧
      IsLinkedTriangleWith (g * star g) (star e * e) (star f * f) p ∧
      IsLinkedSquareWith (e * star e) f (star e) ((star e * e) * (star f * f)) p ∧
      IsLinkedSquareWith (g * star g) h (star g) ((star e * e) * (star f * f)) p := by
  rcases isLRSingularSquareWith_iff.mp hsq with ⟨sq, _, hpe, hpg, hep, hgp⟩
  let s := e * star e; let u := g * star g; let v := star e * e; let w := star f * f
  have hs_eq : f * star f = s := (greenR_iff_mul_star_eq.mp sq.2.2.2.2.1).symm
  have hu_eq : h * star h = u := (greenR_iff_mul_star_eq.mp sq.2.2.2.2.2.1).symm
  have hv_eq : star g * g = v := (greenL_iff_star_mul_eq.mp sq.2.2.2.2.2.2.1).symm
  have hw_eq : star h * h = w := (greenL_iff_star_mul_eq.mp sq.2.2.2.2.2.2.2).symm
  have hps : p * s * p = s := by
    calc p * (e * star e) * p = (p * e) * star (p * e) := by rw [star_mul, hp.2]; simp [mul_assoc]
      _ = s := by rw [hpe]
  have hpu : p * u * p = u := by
    calc p * (g * star g) * p = (p * g) * star (p * g) := by rw [star_mul, hp.2]; simp [mul_assoc]
      _ = u := by rw [hpg]
  have hpv : p * v * p = w := by
    calc p * (star e * e) * p = star (e * p) * (e * p) := by rw [star_mul, hp.2]; simp [mul_assoc]
      _ = w := by rw [hep]
  have hvpv : v * p * v = v := by
    have hepe : e * p * star e = e * star e := by
      calc e * p * star e = (e * p) * star (e * p) := by
            rw [star_mul, hp.2, ← mul_assoc, mul_assoc e p p, hp.1]
        _ = e * star e := by rw [hep, hs_eq]
    calc (star e * e) * p * (star e * e) = star e * (e * p * star e) * e := by simp only [mul_assoc]
      _ = (star e * e) * (star e * e) := by rw [hepe]; simp only [mul_assoc]
      _ = v := (star_mul_self_mem_projections e).1
  have h1 : p * v * p * v = p * v := by rw [mul_assoc p v p, mul_assoc p (v * p) v, hvpv]
  have hvw : AreFriendly v w := ⟨by
    calc v * w * v = v * (p * v * p) * v := by rw [hpv]
      _ = (v * p * v) * (p * v) := by simp only [mul_assoc]
      _ = v := by rw [hvpv, ← mul_assoc, hvpv],
    by calc w * v * w = (p * v * p * v) * (p * v * p) := by rw [← hpv, mul_assoc]
      _ = (p * v) * (p * v * p) := by rw [h1]
      _ = (p * v * p * v) * p := by simp only [mul_assoc]
      _ = p * v * p := by rw [h1]
      _ = w := hpv⟩
  have hT1 : IsLinkedTriangleWith s v w p :=
    isLinkedTriangleWith_iff.mpr ⟨mul_star_self_mem_projections e, star_mul_self_mem_projections e,
      star_mul_self_mem_projections f, hp,
      hs_eq ▸ areFriendly_mul_star_star_mul_of_isIdempotentElem sq.2.1,
      (areFriendly_mul_star_star_mul_of_isIdempotentElem sq.1).symm, hvw, hps, hpv⟩
  have hT2 : IsLinkedTriangleWith u v w p :=
    isLinkedTriangleWith_iff.mpr ⟨mul_star_self_mem_projections g, star_mul_self_mem_projections e,
      star_mul_self_mem_projections f, hp,
      hu_eq ▸ hw_eq ▸ areFriendly_mul_star_star_mul_of_isIdempotentElem sq.2.2.2.1,
      hv_eq ▸ (areFriendly_mul_star_star_mul_of_isIdempotentElem sq.2.2.1).symm, hvw, hpu, hpv⟩
  have hsq1 : IsLinkedSquareWith s f (star e) (v * w) p := by
    have h1' := hT1.isLinkedSquareWith
    have hsw : s * w = f := by
      rw [← hs_eq]; exact mul_star_mul_star_mul_of_isIdempotentElem sq.2.1
    have hvs : v * s = star e := by
      have hest : IsIdempotentElem (star e) := by
        change star e * star e = star e; rw [← star_mul, sq.1.eq]
      simpa only [star_star] using mul_star_mul_star_mul_of_isIdempotentElem hest
    rwa [(mul_star_self_mem_projections e).1, hsw, hvs] at h1'
  have hsq2 : IsLinkedSquareWith u h (star g) (v * w) p := by
    have h2' := hT2.isLinkedSquareWith
    have huw : u * w = h := by
      rw [← hu_eq, ← hw_eq]; exact mul_star_mul_star_mul_of_isIdempotentElem sq.2.2.2.1
    have hvu : v * u = star g := by
      rw [← hv_eq]
      have hgst : IsIdempotentElem (star g) := by
        change star g * star g = star g; rw [← star_mul, sq.2.2.1.eq]
      simpa only [star_star] using mul_star_mul_star_mul_of_isIdempotentElem hgst
    rwa [(mul_star_self_mem_projections g).1, huw, hvu] at h2'
  exact ⟨hT1, hT2, hsq1, hsq2⟩

/-- **Equivalence of linked-square and singular-square presentations** (`pr:coreq`): when
$P_D \subseteq T$, `linkedSquareRels e₀ T` and `oneRels T ∪ invRels e₀ ∪ sqRels e₀` generate
the same normal subgroup of `FreeGroup (DIdempotent e₀)`. -/
theorem normalClosure_linkedSquareRels_eq_singularSquare {e₀ : IdempotentPoset S}
    {T : Set (DIdempotent e₀)} (hPT : DProj e₀ ⊆ T) :
    Subgroup.normalClosure (linkedSquareRels e₀ T) =
      Subgroup.normalClosure (oneRels T ∪ invRels e₀ ∪ sqRels e₀) := by
  let R₁ := linkedSquareRels e₀ T
  let R₂ := oneRels T ∪ invRels e₀ ∪ sqRels e₀
  refine le_antisymm (Subgroup.normalClosure_le_normal fun r hr ↦ ?_)
      (Subgroup.normalClosure_le_normal fun r hr ↦ ?_)
  · rw [SetLike.mem_coe, ← PresentedGroup.mk_eq_one_iff]
    rcases mem_linkedSquareRels_iff.mp hr with
      ⟨e, he, rfl⟩ | ⟨e, rfl⟩ | ⟨e, f, g, h, ⟨p, hp⟩, rfl⟩
    · exact PresentedGroup.one_of_mem (Or.inl (Or.inl ⟨e, he, rfl⟩))
    · exact PresentedGroup.one_of_mem (Or.inl (Or.inr ⟨e, rfl⟩))
    · have hvw := hp.isLinkedDiamondWith.areFriendly_right
      let s := e.mulStar; let u := g.mulStar; let v := e.starMul; let w := f.starMul
      have hs_eq : s.val.val = f.val.val * star f.val.val :=
        greenR_iff_mul_star_eq.mp hp.1.2.2.2.2.1
      have hu_eq : u.val.val = h.val.val * star h.val.val :=
        greenR_iff_mul_star_eq.mp hp.1.2.2.2.2.2.1
      have hw_eq : w.val.val = star h.val.val * h.val.val :=
        greenL_iff_star_mul_eq.mp hp.1.2.2.2.2.2.2.2
      have hv_eq : v.val.val = star g.val.val * g.val.val :=
        greenL_iff_star_mul_eq.mp hp.1.2.2.2.2.2.2.1
      have hud := linkedSquare_to_udSingularSquare (hp.isLinkedDiamondWith :
        IsLinkedDiamondWith s.val.val u.val.val v.val.val w.val.val p)
      let vw := prodDIdem e.starMul_mem_dProj f.starMul_mem_dProj hvw
      let wv := prodDIdem f.starMul_mem_dProj e.starMul_mem_dProj hvw.symm
      have hvw_val : vw.val.val = v.val.val * w.val.val :=
        coe_prodDIdem e.starMul_mem_dProj f.starMul_mem_dProj hvw
      have hwv_val : wv.val.val = w.val.val * v.val.val :=
        coe_prodDIdem f.starMul_mem_dProj e.starMul_mem_dProj hvw.symm
      have hsq1 : IsSingularSquare e.val.val f.val.val v.val.val vw.val.val := by
        refine Or.inr (Or.inr (Or.inl ⟨p, ?_⟩))
        have h1 := hud.1
        rw [hvw_val]
        dsimp only [s, u, v, w, DIdempotent.coe_mulStar, DIdempotent.coe_starMul] at h1 ⊢
        rwa [mul_star_mul_star_mul_of_isIdempotentElem hp.1.1, show (e.val.val * star e.val.val) *
          (star f.val.val * f.val.val) = f.val.val by
          rw [← DIdempotent.coe_mulStar e, hs_eq]
          exact mul_star_mul_star_mul_of_isIdempotentElem hp.1.2.1] at h1
      have hsq2 : IsSingularSquare g.val.val h.val.val wv.val.val w.val.val := by
        refine Or.inr (Or.inr (Or.inl ⟨p, ?_⟩))
        have h2 := hud.2
        rw [hwv_val]
        dsimp only [s, u, v, w, DIdempotent.coe_mulStar, DIdempotent.coe_starMul] at h2 ⊢
        rwa [show (g.val.val * star g.val.val) * (star e.val.val * e.val.val) = g.val.val by
            rw [← DIdempotent.coe_starMul e, hv_eq]
            exact mul_star_mul_star_mul_of_isIdempotentElem hp.1.2.2.1,
          show (g.val.val * star g.val.val) * (star f.val.val * f.val.val) = h.val.val by
            rw [← DIdempotent.coe_mulStar g, ← DIdempotent.coe_starMul f, hu_eq, hw_eq]
            exact mul_star_mul_star_mul_of_isIdempotentElem hp.1.2.2.2.1] at h2
      have hv1 : PresentedGroup.mk R₂ (FreeGroup.of v) = 1 :=
        PresentedGroup.one_of_mem (Or.inl (Or.inl ⟨v, hPT e.starMul_mem_dProj, rfl⟩))
      have hw1 : PresentedGroup.mk R₂ (FreeGroup.of w) = 1 :=
        PresentedGroup.one_of_mem (Or.inl (Or.inl ⟨w, hPT f.starMul_mem_dProj, rfl⟩))
      have hinv : PresentedGroup.mk R₂ (FreeGroup.of vw) *
          PresentedGroup.mk R₂ (FreeGroup.of wv) = 1 := by
        have hstar : vw.starIdem = wv := DIdempotent.ext <| IdempotentPoset.ext <| by
          rw [DIdempotent.coe_starIdem, hvw_val, hwv_val, star_mul,
            f.starMul_mem_dProj.2, e.starMul_mem_dProj.2]
        simpa only [map_mul, hstar] using
          PresentedGroup.one_of_mem (rels := R₂) (Or.inl (Or.inr ⟨vw, rfl⟩))
      have hs1 := PresentedGroup.one_of_mem (rels := R₂) (Or.inr ⟨e, f, v, vw, hsq1, rfl⟩)
      have hs2 := PresentedGroup.one_of_mem (rels := R₂) (Or.inr ⟨g, h, wv, w, hsq2, rfl⟩)
      simp only [map_mul, map_inv, hv1, hw1, inv_one, one_mul, mul_one, mul_inv_eq_one]
        at hs1 hs2 ⊢
      rw [hs1, hs2, eq_inv_of_mul_eq_one_left hinv]
  · rw [SetLike.mem_coe, ← PresentedGroup.mk_eq_one_iff]
    rcases hr with (⟨e, he, rfl⟩ | ⟨e, rfl⟩) | ⟨e, f, g, h, hsq, rfl⟩
    · exact PresentedGroup.one_of_mem (mem_linkedSquareRels_iff.mpr (Or.inl ⟨e, he, rfl⟩))
    · exact PresentedGroup.one_of_mem (mem_linkedSquareRels_iff.mpr (Or.inr (Or.inl ⟨e, rfl⟩)))
    · let gen : DIdempotent e₀ → PresentedGroup R₁ := fun x ↦ PresentedGroup.mk R₁ (FreeGroup.of x)
      have hinv_gen : ∀ x : DIdempotent e₀, (gen x.starIdem)⁻¹ = gen x := fun x ↦
        inv_eq_of_mul_eq_one_left (by
          simpa only [map_mul] using PresentedGroup.one_of_mem
            (mem_linkedSquareRels_iff.mpr (Or.inr (Or.inl ⟨x, rfl⟩))))
      have hLR_proj : ∀ {a b c d : DIdempotent e₀} {p : S},
          IsLRSingularSquareWith a.val.val b.val.val c.val.val d.val.val p → p ∈ projections S →
          (gen a)⁻¹ * gen b = (gen c)⁻¹ * gen d := by
        intro a b c d p hLR hp
        obtain ⟨hT1, _, hL1, hL2⟩ :=
          lrSingularSquare_projection_to_linkedTriangle_and_linkedSquare hLR hp
        let vw := prodDIdem a.starMul_mem_dProj b.starMul_mem_dProj
          (isLinkedTriangleWith_iff.mp hT1).2.2.2.2.2.2.1
        have hr1 := PresentedGroup.one_of_mem (rels := R₁) (mem_linkedSquareRels_iff.mpr
          (Or.inr (Or.inr ⟨a.mulStar, b, a.starIdem, vw, ⟨p, hL1⟩, rfl⟩)))
        have hr2 := PresentedGroup.one_of_mem (rels := R₁) (mem_linkedSquareRels_iff.mpr
          (Or.inr (Or.inr ⟨c.mulStar, d, c.starIdem, vw, ⟨p, hL2⟩, rfl⟩)))
        have hs1 : gen a.mulStar = 1 := PresentedGroup.one_of_mem (mem_linkedSquareRels_iff.mpr
          (Or.inl ⟨a.mulStar, hPT a.mulStar_mem_dProj, rfl⟩))
        have hu1 : gen c.mulStar = 1 := PresentedGroup.one_of_mem (mem_linkedSquareRels_iff.mpr
          (Or.inl ⟨c.mulStar, hPT c.mulStar_mem_dProj, rfl⟩))
        change (gen a.mulStar)⁻¹ * gen b * ((gen a.starIdem)⁻¹ * gen vw)⁻¹ = 1 at hr1
        change (gen c.mulStar)⁻¹ * gen d * ((gen c.starIdem)⁻¹ * gen vw)⁻¹ = 1 at hr2
        simp only [hs1, hu1, inv_one, one_mul, hinv_gen, mul_inv_eq_one] at hr1 hr2
        rw [hr1, hr2, inv_mul_cancel_left, inv_mul_cancel_left]
      have hLR : ∀ {a b c d : DIdempotent e₀},
          IsLRSingularSquare a.val.val b.val.val c.val.val d.val.val →
          (gen a)⁻¹ * gen b = (gen c)⁻¹ * gen d := by
        rintro a b c d ⟨u, hu⟩
        let p := u * star u; let q := star u * u
        have hp : p ∈ projections S := mul_star_self_mem_projections u
        have hF : AreFriendly p q := areFriendly_mul_star_star_mul_of_isIdempotentElem hu.2.1
        obtain ⟨hLR1, hLR2⟩ := lrSingularSquare_to_projection_lrSingularSquare
          ((mul_star_mul_star_mul_of_isIdempotentElem hu.2.1).symm ▸ hu) hp hF
        let ep : DIdempotent e₀ := ⟨⟨a.val.val * p, hLR1.1.2.1⟩,
          hLR1.1.2.2.2.2.1.symm.greenD.trans a.greenD⟩
        let gp : DIdempotent e₀ := ⟨⟨c.val.val * p, hLR1.1.2.2.2.1⟩,
          hLR1.1.2.2.2.2.2.1.symm.greenD.trans c.greenD⟩
        have heq1 := hLR_proj (b := ep) (c := c) (d := gp) hLR1 hp
        have heq2 := congrArg Inv.inv (hLR_proj (a := b) (b := ep) (c := d) (d := gp) hLR2 hp)
        simp only [mul_inv_rev, inv_inv] at heq2
        calc (gen a)⁻¹ * gen b = ((gen a)⁻¹ * gen ep) * ((gen ep)⁻¹ * gen b) := by
              simp only [mul_assoc, mul_inv_cancel_left]
          _ = ((gen c)⁻¹ * gen gp) * ((gen gp)⁻¹ * gen d) := by rw [heq1, heq2]
          _ = (gen c)⁻¹ * gen d := by simp only [mul_assoc, mul_inv_cancel_left]
      have hUD : ∀ {a b c d : DIdempotent e₀},
          IsUDSingularSquare a.val.val b.val.val c.val.val d.val.val →
          (gen a)⁻¹ * gen b = (gen c)⁻¹ * gen d := by
        rintro a b c d ⟨u, hsq_ud⟩
        have hRac : GreenR a.starIdem.val.val c.starIdem.val.val :=
          greenR_iff_mul_star_eq.mpr <| by
            simpa only [DIdempotent.coe_starIdem, star_star] using
              greenL_iff_star_mul_eq.mp hsq_ud.1.2.2.2.2.2.2.1
        have hRbd : GreenR b.starIdem.val.val d.starIdem.val.val :=
          greenR_iff_mul_star_eq.mpr <| by
            simpa only [DIdempotent.coe_starIdem, star_star] using
              greenL_iff_star_mul_eq.mp hsq_ud.1.2.2.2.2.2.2.2
        have hLab : GreenL a.starIdem.val.val b.starIdem.val.val :=
          greenL_iff_star_mul_eq.mpr <| by
            simpa only [DIdempotent.coe_starIdem, star_star] using
              greenR_iff_mul_star_eq.mp hsq_ud.1.2.2.2.2.1
        have hLcd : GreenL c.starIdem.val.val d.starIdem.val.val :=
          greenL_iff_star_mul_eq.mpr <| by
            simpa only [DIdempotent.coe_starIdem, star_star] using
              greenR_iff_mul_star_eq.mp hsq_ud.1.2.2.2.2.2.1
        have heq := hLR ⟨star u, ⟨⟨a.starIdem.val.isIdempotent, c.starIdem.val.isIdempotent,
            b.starIdem.val.isIdempotent, d.starIdem.val.isIdempotent, hRac, hRbd, hLab, hLcd⟩,
            by change star u * star u = star u; rw [← star_mul, hsq_ud.2.1.eq],
            by rw [DIdempotent.coe_starIdem, ← star_mul, hsq_ud.2.2.1],
            by rw [DIdempotent.coe_starIdem, ← star_mul, hsq_ud.2.2.2.1],
            by rw [DIdempotent.coe_starIdem, DIdempotent.coe_starIdem,
              ← star_mul, hsq_ud.2.2.2.2.1],
            by rw [DIdempotent.coe_starIdem, DIdempotent.coe_starIdem, ← star_mul,
              hsq_ud.2.2.2.2.2]⟩⟩
        have hs_inv : ∀ x : DIdempotent e₀, gen x.starIdem = (gen x)⁻¹ := fun x ↦
          eq_inv_of_mul_eq_one_right (by
            simpa only [map_mul] using PresentedGroup.one_of_mem
              (mem_linkedSquareRels_iff.mpr (Or.inr (Or.inl ⟨x, rfl⟩))))
        change (gen a.starIdem)⁻¹ * gen c.starIdem = (gen b.starIdem)⁻¹ * gen d.starIdem at heq
        simp only [hs_inv, inv_inv] at heq
        simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
          inv_mul_cancel, mul_one] using congrArg (fun x ↦ (gen c)⁻¹ * x⁻¹ * gen b) heq
      simp only [map_mul, map_inv, mul_inv_eq_one]
      change (gen e)⁻¹ * gen f = (gen g)⁻¹ * gen h
      rcases hsq with h1 | h2 | h3 | h4
      · exact hLR h1
      · simpa only [mul_inv_rev, inv_inv] using congrArg Inv.inv (hLR h2)
      · exact hUD h3
      · exact (hUD h4).symm

/-- **Equivalence isomorphism (`pr:coreq`)** between `PresentedGroup (linkedSquareRels e₀ T)` and
`PresentedGroup (oneRels T ∪ invRels e₀ ∪ sqRels e₀)` whenever `DProj e₀ ⊆ T`. -/
def linkedSquareMulEquivSingularSquare {e₀ : IdempotentPoset S}
    {T : Set (DIdempotent e₀)} (hPT : DProj e₀ ⊆ T) :
    PresentedGroup (linkedSquareRels e₀ T) ≃*
      PresentedGroup (oneRels T ∪ invRels e₀ ∪ sqRels e₀) :=
  presentedGroupMulEquiv (normalClosure_linkedSquareRels_eq_singularSquare hPT)

@[simp] theorem linkedSquareMulEquivSingularSquare_of {e₀ : IdempotentPoset S}
    {T : Set (DIdempotent e₀)} (hPT : DProj e₀ ⊆ T) (e : DIdempotent e₀) :
    linkedSquareMulEquivSingularSquare hPT (PresentedGroup.of e) = PresentedGroup.of e := rfl

@[simp] theorem linkedSquareMulEquivSingularSquare_symm_of {e₀ : IdempotentPoset S}
    {T : Set (DIdempotent e₀)} (hPT : DProj e₀ ⊆ T) (e : DIdempotent e₀) :
    (linkedSquareMulEquivSingularSquare hPT).symm (PresentedGroup.of e) =
      PresentedGroup.of e := rfl

/-- Maximal subgroup of $\mathrm{PG}(P)$ presented by `linkedSquareRels e₀ (treeEdges T)` for
a spanning tree `T` of `grahamHoughtonGraph S e₀` containing `DProj e₀` (`pr:coreq`). -/
noncomputable def linkedSquareMulEquivPGMaximalSubgroup (p₀ : projections S)
    {T : SimpleGraph (GHVertex (⟨p₀.1, p₀.2.1⟩ : IdempotentPoset S))}
    (hTle : T ≤ grahamHoughtonGraph S ⟨p₀.1, p₀.2.1⟩) (hT : T.IsTree)
    (hProj : DProj ⟨p₀.1, p₀.2.1⟩ ⊆ treeEdges T) :
    IdempotentPoset.MaximalSubgroup ⟨pgOf p₀, pgOf_isIdempotentElem p₀⟩ ≃*
      PresentedGroup (linkedSquareRels ⟨p₀.1, p₀.2.1⟩ (treeEdges T)) :=
  (pgMaximalSubgroupMulEquivSingularSquareInv p₀ hTle hT hProj).trans
    (linkedSquareMulEquivSingularSquare hProj).symm

end SingularSquareEquivalence

/-! ### 2. Concrete `[Nontrivial]` Witnesses -/

section NontrivialWitnesses

/-- Concrete `[Nontrivial]` witnesses for `la:LSSS-SSLS` and `pr:coreq`:
1. On `RectangularStarBand (Fin 3)`: nontriviality of the singular-square presentation
   `PresentedGroup (oneRels ... ∪ invRels ... ∪ sqRels ...)` and
   `linkedSquareMulEquivSingularSquare` isomorphism.
2. On `RectangularStarBand (Fin 2)`: active `la:LSSS-SSLS` conversions between linked squares
   and singular squares. -/
theorem exists_nontrivial_linkedSquareEquivalence_witnesses :
    (∃ (p₀ : projections (RectangularStarBand (Fin 3)))
        (T_F : SimpleGraph (DProjection p₀)),
        T_F ≤ friendlinessGraph p₀ ∧ T_F.IsTree ∧
        Nontrivial (PresentedGroup (linkedSquareRels ⟨p₀.1, p₀.2.1⟩
          (friendlinessTreeIdempotents p₀ T_F ∪ DProj ⟨p₀.1, p₀.2.1⟩))) ∧
        Nontrivial (PresentedGroup (oneRels (friendlinessTreeIdempotents p₀ T_F ∪
          DProj ⟨p₀.1, p₀.2.1⟩) ∪ invRels ⟨p₀.1, p₀.2.1⟩ ∪ sqRels ⟨p₀.1, p₀.2.1⟩))) ∧
      (∃ (s u v w p : RectangularStarBand (Fin 2)),
          IsLinkedDiamondWith s u v w p ∧
          IsUDSingularSquareWith (s * v) (s * w) v (v * w) p ∧
          IsLRSingularSquareWith (p * s) p (p * s) p p) := by
  classical
  refine ⟨?_, ?_⟩
  · let B₃ := RectangularStarBand (Fin 3)
    let p₀ : projections B₃ := ⟨⟨0, 0⟩, ⟨rfl, rfl⟩⟩
    have hGen : Subsemigroup.closure (projections B₃) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      change ⟨x.fst, x.fst⟩ * ⟨x.snd, x.snd⟩ ∈ Subsemigroup.closure (projections B₃)
      exact (Subsemigroup.closure _).mul_mem
        (Subsemigroup.subset_closure ⟨rfl, rfl⟩) (Subsemigroup.subset_closure ⟨rfl, rfl⟩)
    obtain ⟨x, y, hxy⟩ :=
      (exists_nontrivial_pg_collapse_and_nontrivial_subgroup.2.2.1 :
        Nontrivial (IdempotentPoset.MaximalSubgroup ⟨pgOf p₀, pgOf_isIdempotentElem p₀⟩))
    obtain ⟨T_F, hTF_le, hTF_tree⟩ := exists_spanningTree_friendlinessGraph hGen p₀
    have eq1 := linkedSquarePresEquiv hGen p₀ T_F hTF_le hTF_tree
    have eq2 := eq1.trans (linkedSquareMulEquivSingularSquare Set.subset_union_right)
    exact ⟨p₀, T_F, hTF_le, hTF_tree,
      ⟨⟨eq1 x, eq1 y, eq1.injective.ne hxy⟩⟩,
      ⟨⟨eq2 x, eq2 y, eq2.injective.ne hxy⟩⟩⟩
  · let B₂ := RectangularStarBand (Fin 2)
    let p : B₂ := ⟨1, 1⟩
    let s : B₂ := ⟨0, 0⟩
    have hLk : IsLinkedDiamondWith s s p p p := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
      ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
    have hLR : IsLRSingularSquareWith (p * s) p (p * s) p (p * p) :=
      isLRSingularSquareWith_of_greenL (e := p * s) (g := p * s) (u := p * p)
        rfl rfl rfl (GreenL.refl _) rfl rfl
    exact ⟨s, s, p, p, p, hLk, (linkedSquare_to_udSingularSquare hLk).1,
      (lrSingularSquare_to_projection_lrSingularSquare hLR ⟨rfl, rfl⟩ ⟨rfl, rfl⟩).1⟩

end NontrivialWitnesses

end Semigroup
