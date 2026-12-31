-- SPDX-License-Identifier: CC-BY-4.0
import GapTarget
import Mathlib.Data.List.Nodup
import Mathlib.Tactic

namespace FiveVertexAtoms

private def near : List (List ℕ) :=
  [[0, 1], [0, 2, 1], [0, 4, 1], [0, 3, 1], [0, 4, 3, 2, 1]]

private def far : List (List ℕ) :=
  [[0, 2], [0, 1, 2], [0, 3, 2], [0, 4, 2], [0, 4, 3, 2]]

private def valid (endVertex : ℕ) (path : List ℕ) : Prop :=
  path.head? = some 0 ∧ path.getLast? = some endVertex ∧
  path.Nodup ∧ ∀ i ∈ path, i < 5

private def edgeMonomial (u v : ℕ) : ℕ × ℕ :=
  if (u + 1) % 5 == v || (v + 1) % 5 == u then (1, 0) else (0, 1)

private def monomial (path : List ℕ) : ℕ × ℕ :=
  (path.zip path.tail).foldl (fun (a, b) (u, v) =>
    let (c, d) := edgeMonomial u v
    (a + c, b + d)) (0, 0)

/-- Each chosen list starts at zero, ends at its stated port, and has distinct vertices. -/
theorem selected_paths :
    near.Nodup ∧ far.Nodup ∧ (∀ p ∈ near, valid 1 p) ∧ (∀ p ∈ far, valid 2 p) ∧
    near.map monomial = [(1, 0), (1, 1), (1, 1), (0, 2), (4, 0)] ∧
    far.map monomial = [(0, 1), (2, 0), (1, 1), (1, 1), (3, 0)] := by
  unfold near far valid
  decide +kernel

private theorem normalisation (a b t : ℝ) (ha : b ≤ a) (hb : 0 ≤ b)
    (hc : 3 ≤ a + b) (ht : 0 < t) (hroot : (2 * (a + b) - 1) * t^2 + t = 1) :
    49 / 48 ≤ (a + b) * t ∧ 49 / 128 ≤ (a + b) * t^2 ∧
      1 / 2 ≤ a / (a + b) ∧ a / (a + b) ≤ 1 := by
  let c := a + b
  have hc0 : 0 < c := by linarith [hc]
  have htmax : t ≤ 3 / 8 := by
    by_contra! h
    have hsq := mul_pos (sub_pos.mpr h) (show 0 < t + 3 / 8 by positivity)
    have hprod := mul_nonneg (show 0 ≤ 2 * (a + b) - 6 by linarith) (sq_nonneg t)
    nlinarith only [hroot, hsq, hprod, h]
  have hct2 : 49 / 128 ≤ c * t^2 := by
    change _ ≤ (a + b) * t^2
    nlinarith only [hroot, htmax, mul_nonneg (sub_nonneg.mpr htmax)
      (show 0 ≤ 5 / 8 - t by linarith)]
  have hct : 49 / 48 ≤ c * t := by
    by_contra! hs
    have hb := mul_lt_mul_of_pos_right hs ht
    change (a + b) * t * t < _ at hb
    change _ ≤ (a + b) * t^2 at hct2
    nlinarith only [hb, htmax, hct2]
  refine ⟨hct, hct2, (le_div_iff₀ hc0).2 ?_, (div_le_iff₀ hc0).2 ?_⟩
  · change 1 / 2 * (a + b) ≤ a
    linarith
  · change a ≤ 1 * (a + b)
    linarith

/-- Each selected route mass is strictly larger than the reciprocal quotient walk bound. -/
theorem selected_mass_bound (a b t : ℝ) (ha : b ≤ a) (hb : 0 ≤ b)
    (hc : 3 ≤ a + b) (ht : 0 < t) (hroot : (2 * (a + b) - 1) * t^2 + t = 1) :
    833 / 2048 ≤ a*t^2 + (2*a*b + b^2)*t^3 + a^4*t^5 ∧
    441 / 1024 ≤ b*t^2 + (a^2 + 2*a*b)*t^3 + a^3*t^4 := by
  obtain ⟨hst', hbase, hu0, hu1⟩ := normalisation a b t ha hb hc ht hroot
  let c := a + b
  let u := a / c
  let v := b / c
  let s := c * t
  let g := c * t^2
  have hst : 1 ≤ s := (by norm_num : (1 : ℝ) ≤ 49/48).trans hst'
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hau : a = c * u := by dsimp [u]; field_simp
  have hbv : b = c * v := by dsimp [v]; field_simp
  have huv : u + v = 1 := by dsimp [u, v]; rw [← add_div, div_self hc0.ne']
  have hv0 : 0 ≤ v := div_nonneg hb hc0.le
  have hu : 0 ≤ u := by linarith only [hu0]
  have hg : 0 ≤ g := by linarith only [hbase]
  have hs2 : 1 ≤ s^2 := one_le_pow₀ hst
  have hs3 : 1 ≤ s^3 := one_le_pow₀ hst
  have hnear : 17 / 16 ≤ u + 2*u*v + v^2 + u^4 := by
    have hup : (1/2 : ℝ)^4 ≤ u^4 := pow_le_pow_left₀ (by norm_num) hu0 _
    have hmul := mul_nonneg hu hv0
    nlinarith only [hup, hmul, congrArg (fun x : ℝ => x^2) huv, huv]
  have hfar : 9 / 8 ≤ v + u^2 + 2*u*v + u^3 := by
    have hup : (1/2 : ℝ)^3 ≤ u^3 := pow_le_pow_left₀ (by norm_num) hu0 _
    have hmul := mul_nonneg hu hv0
    nlinarith only [hup, hmul, congrArg (fun x : ℝ => x^2) huv, huv]
  have hnearScaled : u + 2*u*v + v^2 + u^4 ≤
      u + (2*u*v + v^2)*s + u^4*s^3 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hst) (show 0 ≤ 2*u*v + v^2 by positivity),
      mul_nonneg (sub_nonneg.mpr hs3) (show 0 ≤ u^4 by positivity)]
  have hfarScaled : v + u^2 + 2*u*v + u^3 ≤
      v + (u^2 + 2*u*v)*s + u^3*s^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hst) (show 0 ≤ u^2 + 2*u*v by positivity),
      mul_nonneg (sub_nonneg.mpr hs2) (show 0 ≤ u^3 by positivity)]
  have hnearId : a*t^2 + (2*a*b + b^2)*t^3 + a^4*t^5 =
      g * (u + (2*u*v + v^2)*s + u^4*s^3) := by
    conv_lhs => rw [hau, hbv]
    unfold g s
    ring
  have hfarId : b*t^2 + (a^2 + 2*a*b)*t^3 + a^3*t^4 =
      g * (v + (u^2 + 2*u*v)*s + u^3*s^2) := by
    conv_lhs => rw [hau, hbv]
    unfold g s
    ring
  rw [hnearId, hfarId]
  constructor
  · exact (by norm_num : (833 : ℝ)/2048 = (49/128)*(17/16)) ▸
      mul_le_mul hbase (hnear.trans hnearScaled) (by norm_num) hg
  · exact (by norm_num : (441 : ℝ)/1024 = (49/128)*(9/8)) ▸
      mul_le_mul hbase (hfar.trans hfarScaled) (by norm_num) hg

theorem selected_mass_strict (a b t : ℝ) (ha : b ≤ a) (hb : 0 ≤ b)
    (hc : 3 ≤ a + b) (ht : 0 < t) (hroot : (2 * (a + b) - 1) * t^2 + t = 1) :
    2 / 5 < a*t^2 + (2*a*b + b^2)*t^3 + a^4*t^5 ∧
    2 / 5 < b*t^2 + (a^2 + 2*a*b)*t^3 + a^3*t^4 := by
  obtain ⟨h₁, h₂⟩ := selected_mass_bound a b t ha hb hc ht hroot
  exact ⟨lt_of_lt_of_le (by norm_num) h₁, lt_of_lt_of_le (by norm_num) h₂⟩

/-- All routes use at most five edges, so this smaller radius preserves both lower bounds. -/
theorem selected_scaled_mass_strict (a b t : ℝ) (ha : b ≤ a) (hb : 0 ≤ b)
    (hc : 3 ≤ a + b) (ht : 0 < t) (hroot : (2 * (a + b) - 1) * t^2 + t = 1) :
    let s := (997 / 1000 : ℝ) * t
    2 / 5 < a*s^2 + (2*a*b + b^2)*s^3 + a^4*s^5 ∧
    2 / 5 < b*s^2 + (a^2 + 2*a*b)*s^3 + a^3*s^4 := by
  obtain ⟨hnear, hfar⟩ := selected_mass_bound a b t ha hb hc ht hroot
  let r : ℝ := 997 / 1000
  have hr2 : r^5 ≤ r^2 := by norm_num [r]
  have hr3 : r^5 ≤ r^3 := by norm_num [r]
  have hr4 : r^5 ≤ r^4 := by norm_num [r]
  have hr : 0 ≤ r^5 := by norm_num [r]
  have ha0 : 0 ≤ a := hb.trans ha
  have ht0 := ht.le
  have scale (i : ℕ) (hi : r^5 ≤ r^i) (c : ℝ) (hc : 0 ≤ c) :
      r^5 * (c*t^i) ≤ c*(r*t)^i := by
    calc
      r^5 * (c*t^i) ≤ r^i * (c*t^i) := mul_le_mul_of_nonneg_right hi (by positivity)
      _ = c*(r*t)^i := by rw [mul_pow]; ring
  change 2 / 5 < a*(r*t)^2 + (2*a*b + b^2)*(r*t)^3 + a^4*(r*t)^5 ∧
      2 / 5 < b*(r*t)^2 + (a^2 + 2*a*b)*(r*t)^3 + a^3*(r*t)^4
  constructor
  · have hbound := mul_le_mul_of_nonneg_left hnear hr
    have hcoef : (2 / 5 : ℝ) < r^5 * (833 / 2048) := by norm_num [r]
    rw [mul_add, mul_add] at hbound
    exact hcoef.trans_le (hbound.trans (add_le_add
      (add_le_add (scale 2 hr2 a ha0) (scale 3 hr3 _ (by positivity)))
      (scale 5 le_rfl _ (by positivity))))
  · have hbound := mul_le_mul_of_nonneg_left hfar hr
    have hcoef : (2 / 5 : ℝ) < r^5 * (441 / 1024) := by norm_num [r]
    rw [mul_add, mul_add] at hbound
    exact hcoef.trans_le (hbound.trans (add_le_add
      (add_le_add (scale 2 hr2 b hb) (scale 3 hr3 _ (by positivity)))
      (scale 4 hr4 _ (by positivity))))

/-- One internal path along a uniformly weighted cycle also suffices for larger atoms. -/
theorem uniform_cycle_mass (a t : ℝ) (ha : 3 ≤ a) (ht : 0 < t)
    (hroot : (2*a - 1)*t^2+t = 1) (j : ℕ) :
    let s := (997 / 1000 : ℝ) * t
    1 / 3 < a*s^2*(a*s)^j := by
  have hn := normalisation a 0 t (by linarith) le_rfl (by simpa using ha) ht
    (by simpa using hroot)
  obtain ⟨hst, hbase, _, _⟩ := hn
  simp only [add_zero] at hst hbase
  let r : ℝ := 997/1000
  have hs : 1 ≤ a*(r*t) := by
    have hmul := mul_le_mul_of_nonneg_left hst (show 0 ≤ r by norm_num [r])
    have hr : 1 ≤ r*(49/48) := by norm_num [r]
    exact hr.trans (hmul.trans_eq (by ring))
  have hsq : (1/3 : ℝ) < a*(r*t)^2 := by
    have hmul := mul_le_mul_of_nonneg_left hbase (sq_nonneg r)
    have hr : (1/3 : ℝ) < r^2*(49/128) := by norm_num [r]
    exact hr.trans_le (hmul.trans_eq (by ring))
  exact hsq.trans_le (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs))

#print axioms selected_paths
#print axioms selected_mass_bound
#print axioms selected_mass_strict
#print axioms selected_scaled_mass_strict
#print axioms uniform_cycle_mass

end FiveVertexAtoms
