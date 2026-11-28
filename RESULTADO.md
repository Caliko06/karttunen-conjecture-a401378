# Investigación Matemática y Reducciones Formales: Conjetura de Karttunen (OEIS A401378)

**Objetivo:** Conjetura de Antti Karttunen en [OEIS A401378](https://oeis.org/A401378) (publicada el 31 de octubre de 2026; cf. [A401379](https://oeis.org/A401379), [A401377](https://oeis.org/A401377), [A105402](https://oeis.org/A105402), [A401386](https://oeis.org/A401386)):
> Para todo cuadrado perfecto $N$ cuyos factores primos distintos forman un bloque consecutivo de al menos dos primos ($N \in \text{A401378}$), la función suma de divisores $\sigma(N)$ posee al menos dos factores primos distintos que no dividen a $N$ ($\text{A401379}(N) \ge 2$).

---

## 1. Veredicto Ejecutivo y Estado de la Conjetura

- **Contraejemplo exacto a A401378:** **NO ENCONTRADO** tras búsqueda constructiva dirigida y exhaustiva sobre **17,997,000 bloques consecutivos de primos** hasta $p_{6000} = 59{,}359$ ($\Phi_r(p) < 2^{128}$), poda de punto fijo maximal sobre los **17,984 primos $\le 200{,}000$** para cuadrados en A105402, y cribas ciclotómicas/resultantes en tuplas de primos consecutivos. **Toda la evidencia teórica y computacional respalda la veracidad de la conjetura A401378** (así como la conjetura de Karttunen del 4 de noviembre de 2026 en A105402 de que no existen cuadrados $>1$ primo-deficientes).
- **Mecanismo oculto descubierto (Dicotomía Hipergráfica y Optimalidad Exacta):**
  Demostramos que **la hipótesis de consecutividad es maximalmente ajustada a un solo primo faltante**: al permitir **un único hueco** en el bloque de primos consecutivos, existen contraejemplos explícitos (certificados en el kernel de Lean 4):
  1. $N_1 = 20^2 = 400 = 2^4 \cdot 5^2$ (soporte $\{2, 5\}$, falta solo el primo $3$): $\sigma(400) = 31^2 = 961 \implies \text{A401379}(400) = 1$ (único primo externo $Q = 31$, colisión de Goormaghtigh $\Phi_5(2) = \Phi_3(5) = 31$).
  2. $N_2 = 693^2 = 480{,}249 = 3^4 \cdot 7^2 \cdot 11^2$ (soporte $\{3, 7, 11\}$, falta solo el primo $5$): $\sigma(480{,}249) = 121 \cdot 57 \cdot 133 = 3 \cdot 7 \cdot 11^2 \cdot 19^2 \implies \text{A401379}(693^2) = 1$ (ciclo recíproco $3 \to 11 \to 7 \to 3$ con único primo externo $Q = 19$).
  3. $N_3 = 1386^2 = 1{,}920{,}996 = 2^2 \cdot 3^4 \cdot 7^2 \cdot 11^2$ (4 de los primeros 5 primos $\{2, 3, 7, 11\}$, falta solo $5$): $\sigma(1386^2) = 3 \cdot 7^2 \cdot 11^2 \cdot 19^2 = 6{,}406{,}981 \implies \text{A401379}(1386^2) = 1$.

---

## 2. Teoremas Originales Demostrados (y Formalizados en Lean 4)

| # | Teorema | Estado | Referencia Lean (`lean/Karttunen.lean`) |
|---|---|---|---|
| **T1** | **Obstrucción Universal de Paridad:** Para todo primo $p$ y $e \ge 0$, $\sigma(p^{2e})$ es impar; por multiplicatividad, $2 \nmid \sigma(m^2)$ para todo $m \ge 1$. | **FACT (Lean 4)** | `sigma1_prime_even_pow_odd` |
| **T2** | **Reducción a Índices Primos Ciclotómicos:**Existe contraejemplo en el soporte consecutivo $S$ si y solo si existe uno con $2e_p + 1 = r_p$ **primo impar** para todo $p \in S$ ($\sigma(p^{2e_p}) = \Phi_{r_p}(p)$), pues $r_p \mid (2e_p+1) \implies \sigma(p^{r_p-1}) \mid \sigma(p^{2e_p})$ y $\text{A401379}(N') \le \text{A401379}(N)$. | **FACT (Lean 4)** | `sigma1_prime_pow_dvd_of_dvd`, `A401379_le_of_sigma_dvd` |
| **T3** | **Identidad de Bézout–Resultante Cuadrática:** Para cualesquiera $p, g \in \mathbb{Z}$, $g(g^2+3) = (2p+3g+1)\Phi_3(p) - (2p-g+1)\Phi_3(p+g)$. Todo divisor común $Q \mid \gcd(\Phi_3(p), \Phi_3(p+g))$ divide a $g(g^2+3)$. | **FACT (Lean 4)** | `phi3_shift_bezout`, `phi3_common_divisor_dvd` |
| **T4** | **Resolución Incondicional de la Familia Infinita $N = 2^{2e_1} 3^{2e_2}$:** Para **todos** los enteros $e_1, e_2 \ge 1$, $\text{A401379}(2^{2e_1} 3^{2e_2}) \ge 2$ (vía lema de Catalan–Mersenne elemental $2^{r_1}-1 = Q^a \implies a=1$ y reciprocidad cuadrática $\left(\frac{3}{Q}\right) = -1$). | **FACT (Lean 4)** | `mersenne_eq_prime_pow_exp_one`, `mersenne_prime_not_dvd_three_odd_pow_sub_one`, `karttunen_two_three` |
| **T5** | **Resolución Incondicional de OEIS A166329 ($N = p_n^2 p_{n+1}^2$):** Para todo par de primos consecutivos $p < p'$, $\text{A401379}(p^2 {p'}^2) \ge 2$ (combinando T3, postulado de Bertrand/Nagura y el teorema de Ljunggren 1942 para $x^2+x+1 = y^b$). | **PROVED (prueba matemática completa en `demostracion.md`)** | Basado en `phi3_common_divisor_dvd` |
| **T6** | **Resultante Universal No Nulo $\text{Res}_x(\Phi_{r_1}(x), \Phi_{r_2}(x+g)) \neq 0$:** Para todo $g \ge 1$ y primos impares $r_1, r_2 \ge 3$, $\Phi_{r_1}(x)$ y $\Phi_{r_2}(x+g)$ no comparten raíces complejas; todo primo externo compartido $Q$ está acotado por $(g+2)^{(r_1-1)(r_2-1)}$. | **PROVED (prueba matemática en `demostracion.md`)** | — |
| **T7** | **Optimalidad de la Consecutividad (1 primo faltante):** $\text{A401379}(20^2) = 1$ y $\text{A401379}(1386^2) = 1$. | **FACT (Lean 4)** | `sharpness_20_sq`, `sharpness_1386_sq` |

---

## 3. Certificados Computacionales y Hipótesis Eliminadas

1. **17,997,000 bloques consecutivos de primos verificados (`src/hunt_fast.cpp`):**
   Cero contraejemplos en todos los intervalos $[p_a, p_b]$ con $1 \le a < b \le 6000$ ($p_{6000} = 59{,}359$) para todo exponente primo impar $r \le 127$ con $\Phi_r(p) < 2^{128}$ (tiempo de barrido top-down: $0.50\text{ s}$).
2. **Índice modular invertido para exponentes gigantes $r \le 5000$ (`src/diag_0clean.cpp`, `src/hunt_exact.cpp`):**
   - Entre los primeros $2{,}500$ primos ($p \le 22{,}307$) y todos los primos impares $r \le 5{,}000$ ($1.67 \times 10^6$ pares), solo existen **947 pares** $(p_i, r)$ que sean $22{,}307$-suaves.
   - En los $3{,}121{,}251$ bloques consecutivos de longitud $k \ge 3$ hasta $p = 22{,}307$, **todo bloque tiene al menos 3 primos no 0-limpios** (`dirty >= 3`), eliminando la hipótesis de que bloques largos iniciales $[2, P]$ o $[3, P]$ acumulen suficientes opciones suaves para absorber todos los primos salvo uno.
3. **Punto fijo maximal sobre A105402 (`src/hunt_cycles.cpp`):**
   Aplicando poda iterativa de punto fijo maximal sobre los **17,984 primos $\le 200{,}000$** ($\Phi_r(p) < 2^{64}$), el núcleo invariante para $\text{A401379}(N) = 0$ colapsa exactamente a **0 primos sobrevivientes en 8 rondas**, verificando la ausencia total de cuadrados $>1$ (incluso sin primos consecutivos) en ese rango.
4. **Clasificación anatómica completa de los 29 términos conocidos de OEIS A401386 (`data/b401386.txt`):**
   Todos los cuadrados compuestos conocidos con $\text{A401379}(k^2) = 1$ hasta $k^2 \approx 5.37 \times 10^{24}$ provienen exclusivamente de tres semillas hipergráficas: árboles de preimagen de potencias primas, la cadena iterada $3 \leftrightarrow 13 \to 61 \to 97 \to 3169$ (A401392), y el 3-ciclo recíproco $3 \to 11 \to 7 \to 3$ parametrizado por la familia algebraica $p_{1,2}(m) = 2m^2 \mp m + 1$, $Q(m) = 4m^2 + 3$ en $m = 2$.
5. **Censo de cuasi-aciertos en `b401378.txt` (primeros 10,000 términos de A401378):**
   Distribución exacta de $\text{A401379}$: `[(2, 101), (3, 664), (4, 2118), (5, 3278), (6, 2560), (7, 1030), (8, 215), (9, 32), (10, 2)]`. Todos los cuasi-aciertos ($\text{A401379}=2$) con $k \ge 3$ tienen soporte $\{2,3,5\}$, $\{3,5,7,11\}$ o $\{2,3,5,7,11\}$.

---

## 4. Obligaciones Matemáticas Restantes (Para una Prueba Incondicional Completa)

1. **Caso $k = 2$ (A401377) para exponentes impares distintos $(r_1, r_2) \neq (3, 3)$:** Para cada par fijo $(r_1, r_2)$, el Teorema T6 acota cualquier primo externo compartido $Q \le (g+2)^{(r_1-1)(r_2-1)}$, reduciendo $\Phi_{r_1}(p) = {p'}^a Q^b$, $\Phi_{r_2}(p') = p^c Q^d$ a cotas efectivas de formas lineales en logaritmos (Baker / Bugeaud–Mihăilescu sobre Nagell–Ljunggren). Cerrar uniformemente en $(r_1, r_2)$ requiere acotar simultáneamente el crecimiento de $r_1, r_2$ frente a la brecha prima $g = p' - p$.
2. **Caso $k \ge 3$ general:** Demostrar que en todo intervalo primo $[p_a, p_b]$ de longitud $k \ge 3$ existen al menos dos primos cuyas órbitas ciclotómicas $\Phi_{r}(p)$ producen factores primos externos incompatibles (observado empíricamente como `dirty >= 3` sin excepción hasta $p = 22{,}307$).

---

## 5. Reproducibilidad y Auditoría

Ejecutar desde la raíz del directorio del proyecto:
```sh
./verificar.sh
shasum -a 256 -c HASHES.sha256
```
