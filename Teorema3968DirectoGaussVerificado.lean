import Teorema3968DirectoGauss

namespace MILO.T4

theorem motor1_no_anulacion_w {P K N t w x u v : ℤ}
    (ep : P = K * N) (hk : 25 ≤ K) (hn : t ^ 2 + w ^ 2 = K ^ 2)
    (hx : x = t * u - w * v) (hcx : IsCoprime P x) : w ≠ 0 := by
  intro ez
  exact directoGauss ep hk hn hx hcx (fun _ hw => hw ez)

theorem motor2_estricto_t {K t w : ℤ} (hk : 25 ≤ K) (hn : t ^ 2 + w ^ 2 = K ^ 2) (hw : w ≠ 0) :
    |t| < K := by
  have hsq : t ^ 2 < K ^ 2 := by nlinarith [sq_pos_of_ne_zero hw]
  nlinarith [sq_abs t, abs_nonneg t]

theorem motor3_testigo_25 : |(7 : ℤ)| < 25 ∧ (7 : ℤ) ^ 2 + 24 ^ 2 = 25 ^ 2 := by decide

theorem teorema_maestro_3968 {P K N t w x u v : ℤ}
    (ep : P = K * N) (hk : 25 ≤ K) (hn : t ^ 2 + w ^ 2 = K ^ 2)
    (hx : x = t * u - w * v) (hcx : IsCoprime P x)
    (hCierre : |t| < K → w ≠ 0 → False) : False :=
  directoGauss ep hk hn hx hcx hCierre

#print axioms directoGauss
#print axioms motor1_no_anulacion_w
#print axioms motor2_estricto_t
#print axioms motor3_testigo_25
#print axioms teorema_maestro_3968

end MILO.T4
