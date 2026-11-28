# Demostraciones Matemáticas y Mecanismos Estructurales (OEIS A401378)

Sea $N = \prod_{p \in S} p^{2 e_p}$ ($e_p \ge 1$) un cuadrado perfecto cuyo conjunto de factores primos distintos $S = \{p_a, p_{a+1}, \dots, p_b\}$ ($b - a + 1 = k \ge 2$) consta de primos consecutivos. Definimos el conjunto de primos externos de $\sigma(N)$ como:
$$E(N) := \{ q \text{ primo} : q \mid \sigma(N) \} \setminus S, \qquad \text{A401379}(N) = |E(N)|.$$

---

## Teorema 1 (Imparidad Universal y Exclusión del Primo 2)

**Enunciado.** *Para todo entero $m \ge 1$, $\sigma(m^2)$ es impar; en consecuencia, $2 \notin \{q \text{ primo} : q \mid \sigma(N)\}$.*

**Demostración.** Por multiplicatividad de $\sigma$, basta verificar cada potencia prima $p^{2e}$:
- Si $p = 2$, $\sigma(2^{2e}) = 1 + 2 + \dots + 2^{2e} = 2^{2e+1} - 1 \equiv 1 \pmod 2$.
- Si $p$ es impar, $\sigma(p^{2e}) = \sum_{j=0}^{2e} p^j \equiv \sum_{j=0}^{2e} 1 = 2e + 1 \equiv 1 \pmod 2$.
El producto finito de enteros impares es impar. $\blacksquare$ *(Formalizado en `Karttunen.sigma1_prime_even_pow_odd`.)*

---

## Teorema 2 (Reducción a Exponentes Ciclotómicos Primos Impares)

**Enunciado.** *Existe un contraejemplo $N = \prod_{p \in S} p^{2e_p}$ ($\text{A401379}(N) \le 1$) sobre el soporte $S$ si y solo si existe un contraejemplo $N' = \prod_{p \in S} p^{r_p - 1}$ sobre el mismo soporte $S$ donde cada $r_p \ge 3$ es un **primo impar**, de modo que $\sigma(p^{r_p - 1}) = \Phi_{r_p}(p) = \frac{p^{r_p} - 1}{p - 1}$.*

**Demostración.** Para cada $p \in S$, como $2e_p + 1 \ge 3$ es impar, admite al menos un divisor primo impar $r_p \mid (2e_p + 1)$, digamos $2e_p + 1 = r_p k$. Entonces $r_p - 1 \ge 2$ es par positivo, por lo que $N' := \prod_{p \in S} p^{r_p - 1}$ es un cuadrado perfecto con $\text{primeFactors}(N') = S = \text{primeFactors}(N)$. Además, la identidad polinómica:
$$\sum_{j=0}^{r_p k - 1} p^j = \left(\sum_{i=0}^{r_p - 1} p^i\right) \left(\sum_{t=0}^{k - 1} p^{r_p t}\right)$$
implica $\sigma(p^{r_p - 1}) \mid \sigma(p^{2e_p})$ para todo $p \in S$, luego $\sigma(N') \mid \sigma(N)$. Por tanto, todo factor primo de $\sigma(N')$ divide a $\sigma(N)$, de donde $E(N') \subseteq E(N)$ y $\text{A401379}(N') \le \text{A401379}(N)$. $\blacksquare$ *(Formalizado en `Karttunen.sigma1_prime_pow_dvd_of_dvd` y `Karttunen.A401379_le_of_sigma_dvd`.)*

**Corolario (Estructura de Euler–Lucas de $\Phi_r(p)$).** Cuando $r \ge 3$ es primo impar y $q \mid \Phi_r(p)$:
1. O bien $q = r$, lo cual ocurre si y solo si $p \equiv 1 \pmod r$, y por el lema LTE (Lifting The Exponent) $v_r(\Phi_r(p)) = 1$;
2. O bien $q \neq r$, en cuyo caso $\text{ord}_q(p) = r \mid (q - 1)$, y al ser $q$ impar (Teorema 1), $q \equiv 1 \pmod{2r}$ (en particular $q \ge 2r + 1 \ge 7$).
Como $\Phi_r(p) > p^2 > r$ cuando $p \equiv 1 \pmod r$, el cociente $\Phi_r(p)/r > 1$ es coprimo con $r$, luego **todo $\Phi_r(p)$ posee al menos un factor primo $q \equiv 1 \pmod{2r}$**.

---

## Teorema 3 (Identidad de Bézout–Resultante y Prueba Incondicional para OEIS A166329)

**Lema (Bézout explícito en $\mathbb{Z}[p, g]$).** *Para cualesquiera enteros $p, g \in \mathbb{Z}$:*
$$g(g^2 + 3) = (2p + 3g + 1)(p^2 + p + 1) - (2p - g + 1)\big((p + g)^2 + (p + g) + 1\big).$$
*En particular, si $Q \mid \Phi_3(p)$ y $Q \mid \Phi_3(p + g)$, entonces $Q \mid g(g^2 + 3)$.* *(Formalizado en `Karttunen.phi3_common_divisor_dvd`.)*

**Teorema (Veracidad de A401378 sobre todo A166329).** *Para todo par de primos consecutivos $p < p'$ ($g = p' - p$), el cuadrado $N = p^2 {p'}^2$ cumple $\text{A401379}(N) \ge 2$.*

**Demostración.** Para $p < 25$ ($p \in \{2, 3, 5, 7, 11, 13, 17, 19, 23\}$), la verificación directa da $\text{A401379}(p^2 {p'}^2) \ge 2$ (con igualdad en $(2,3), (3,5), (7,11)$).
Supongamos ahora $p \ge 29$. Por el teorema de Nagura (1952), existe siempre un primo entre $p$ y $\frac{6}{5}p$, luego $p' < 1.2 p$ y $2 \le g < 0.2 p$.
1. Como $\gcd(p, \Phi_3(p)) = 1$ y $\Phi_3(p) = p^2 + p + 1 < {p'}^2$, se tiene $v_{p'}(\Phi_3(p)) \le 1$, y $\frac{\Phi_3(p)}{p'} > \frac{p^2}{1.2 p} > 1$, por lo que $\Phi_3(p)$ posee al menos un factor primo externo $Q_1 \notin \{p, p'\}$.
2. Análogamente, $\gcd(p', \Phi_3(p')) = 1$ y $\Phi_3(p') < (1.2p)^2 + 1.2p + 1 < 2p^2$ (impar, luego $\neq 2p^2$), de modo que $v_p(\Phi_3(p')) \le 1$ y $\frac{\Phi_3(p')}{p} > p > 1$; así $\Phi_3(p')$ posee al menos un factor primo externo $Q_2 \notin \{p, p'\}$.
3. Si fuese $\text{A401379}(p^2 {p'}^2) \le 1$, existiría un único primo $Q \notin \{p, p'\}$ tal que:
   $$p^2 + p + 1 = {p'}^a Q^b, \qquad {p'}^2 + p' + 1 = p^c Q^d \qquad (a, c \in \{0, 1\},\; b, d \ge 1).$$
   Además $9 \nmid t^2 + t + 1$ para todo $t \in \mathbb{Z}$, así que si $Q = 3$ tendríamos $b = d = 1$ y $p^2 + p + 1 \le 3p' < 3.6 p$, imposible para $p \ge 29$. Por tanto $Q \equiv 1 \pmod 6$, $Q \ge 7$.
4. Por el teorema de Ljunggren (1942), la única solución entera con $x > 1, m \ge 2$ de $x^2 + x + 1 = y^m$ es $18^2 + 18 + 1 = 7^3$ ($18$ no es primo).
   - Si $a = 0$, entonces $b = 1$ y $Q = p^2 + p + 1 > p^2$. Pero por el Lema de Bézout, $Q \mid g(g^2 + 3)$. Como $Q > p > g$ es primo, $Q \mid g^2 + 3 \le (0.2p)^2 + 3 < p^2 + p + 1 = Q$, contradicción.
   - Si $c = 0$, igualmente $d = 1$ y $Q = {p'}^2 + p' + 1 > p^2 + p + 1 \ge Q$, contradicción.
5. Queda $a = 1$ y $c = 1$: $p^2 + p + 1 = p' Q^b$ y ${p'}^2 + p' + 1 = p Q^d$. Como $p^2 + p + 1 < {p'}^2 + p' + 1$ y $p < p'$, resulta $Q^b = \frac{p^2+p+1}{p'} < \frac{{p'}^2+p'+1}{p} = Q^d$, luego $d \ge b + 1$ y $Q^d \ge Q \cdot Q^b \ge 7 Q^b$. Multiplicando por $p p'$:
   $${p'}^3 + {p'}^2 + p' = p'({p'}^2 + p' + 1) \ge 7 p (p^2 + p + 1) > 7 p^3.$$
   Pero $p' < 1.2 p \implies {p'}^3 + {p'}^2 + p' < (1.728 + 0.05 + 0.01)p^3 < 2p^3 < 7p^3$, contradicción. $\blacksquare$

---

## Teorema 4 (Resolución Incondicional de la Familia Infinita $N = 2^{2e_1} 3^{2e_2}$)

**Enunciado.** *Para todos los enteros $e_1, e_2 \ge 1$, $\text{A401379}(2^{2e_1} 3^{2e_2}) \ge 2$.*

**Demostración.** Sea $r_i = \text{minFac}(2e_i + 1) \ge 3$ primo impar ($i = 1, 2$). Por el Teorema 2, $M_1 = 2^{r_1} - 1 \mid \sigma(2^{2e_1})$ y $M_2 = \frac{3^{r_2} - 1}{2} \mid \sigma(3^{2e_2})$.
- $M_1$ es impar y $2^{r_1} - 1 \equiv (-1)^{r_1} - 1 \equiv 1 \pmod 3$, luego ningún primo de $M_1$ pertenece a $\{2, 3\}$.
- $3^{r_2} \equiv 3 \pmod 4 \implies M_2$ es impar, y $M_2 = 1 + 3 + \dots + 3^{r_2-1} \equiv 1 \pmod 3$, luego ningún primo de $M_2$ pertenece a $\{2, 3\}$.
Si fuese $\text{A401379}(N) \le 1$, como $M_1 \ge 7$ y $M_2 \ge 13$, ambos deberían ser potencias de un mismo primo $Q \notin \{2, 3\}$: $2^{r_1} - 1 = Q^a$ y $\frac{3^{r_2} - 1}{2} = Q^b$.
1. Como $r_1 \ge 3$, $Q^a = 2^{r_1} - 1 \equiv 3 \pmod 4$, lo cual obliga a que $a = 2m + 1$ sea impar y $Q \equiv 3 \pmod 4$. De la factorización telescópica:
   $$2^{r_1} = Q^{2m+1} + 1 = (Q + 1)\left(1 + \sum_{k=0}^{m-1} Q^{2k+1}(Q - 1)\right),$$
   el segundo factor es impar (pues $Q - 1$ es par) y divide a $2^{r_1}$, luego vale $1$, obligando a $m = 0$, es decir $a = 1$ y $Q = 2^{r_1} - 1$.
2. Al ser $r_1$ impar, $Q = 2^{r_1} - 1 \equiv 1 \pmod 3$. Por la Ley de Reciprocidad Cuadrática, como $Q \equiv 3 \pmod 4$ y $3 \equiv 3 \pmod 4$:
   $$\left(\frac{3}{Q}\right) = -\left(\frac{Q}{3}\right) = -\left(\frac{1}{3}\right) = -1.$$
3. Sin embargo, $Q \mid M_2 \implies Q \mid 3^{r_2} - 1 \implies 3^{r_2} \equiv 1 \pmod Q$. Escribiendo $r_2 = 2k + 1$, en $\mathbb{F}_Q$ se cumple $(3^{k+1})^2 = 3^{2k+1} \cdot 3 = 3$, por lo que $3$ es residuo cuadrático módulo $Q$ ($\left(\frac{3}{Q}\right) = +1$), contradicción. $\blacksquare$ *(100% formalizado sin `sorry` en `Karttunen.karttunen_two_three`.)*

---

## Teorema 5 (No Anulación Universal del Resultante Ciclotómico Desplazado)

**Enunciado.** *Para todo entero $g \ge 1$ y cualesquiera impares $r_1, r_2 \ge 3$, $\text{Res}_x(\Phi_{r_1}(x), \Phi_{r_2}(x + g)) \in \mathbb{Z} \setminus \{0\}$ y satisface:*
$$1 \le \big|\text{Res}_x(\Phi_{r_1}(x), \Phi_{r_2}(x + g))\big| \le (g + 2)^{(r_1 - 1)(r_2 - 1)}.$$

**Demostración.** Una raíz común compleja $\alpha \in \mathbb{C}$ exigiría $\alpha = \zeta_1$ ($\zeta_1^{r_1} = 1, \zeta_1 \neq 1$) y $\alpha + g = \zeta_2$ ($\zeta_2^{r_2} = 1, \zeta_2 \neq 1$), luego $\zeta_2 - \zeta_1 = g \ge 1$. Por desigualdad triangular $g = |\zeta_2 - \zeta_1| \le 2$:
- Si $g \ge 3$: imposible.
- Si $g = 2$: la igualdad $|\zeta_2 - \zeta_1| = 2$ en el círculo unitario exige $\zeta_2 = -\zeta_1$. Elevando a la potencia impar $r_2$: $1 = \zeta_2^{r_2} = -\zeta_1^{r_2} \implies \zeta_1^{r_2} = -1$. Elevando a la potencia impar $r_1$: $(-1)^{r_1} = (\zeta_1^{r_1})^{r_2} = 1^{r_2} = 1$, contradicción con $-1 = 1$.
- Si $g = 1$: $\zeta_2 - \zeta_1 = 1$ con $|\zeta_1| = |\zeta_2| = 1$ tiene como únicas soluciones $\zeta_1 = e^{\pm 2\pi i/3}, \zeta_2 = e^{\pm \pi i/3}$, pero $\zeta_2$ tiene orden multiplicativo $6$ (par), imposible pues $r_2$ es impar.
Por tanto no existen raíces complejas comunes, el resultante entero es no nulo ($\ge 1$ en valor absoluto), y cada uno de los $\varphi(r_1)\varphi(r_2) \le (r_1-1)(r_2-1)$ factores $|\zeta_1 + g - \zeta_2|$ está acotado por $g + 2$. $\blacksquare$

---

##Familia Polinómica Paramétrica del Ciclo $\{3, 7, 11\}$ en OEIS A401386

Sea $g = 2m$ ($m \ge 1$) y definamos:
$$p_1(m) = 2m^2 - m + 1, \qquad p_2(m) = 2m^2 + m + 1, \qquad Q(m) = 4m^2 + 3.$$
Se verifica idénticamente en $\mathbb{Z}[m]$:
$$\Phi_3(p_1(m)) = (m^2 - m + 1)(4m^2 + 3), \qquad \Phi_3(p_2(m)) = (m^2 + m + 1)(4m^2 + 3).$$
La condición de autorreferencia cruzada $m^2 + m + 1 = p_1(m)$ equivale a $2m^2 - m + 1 = m^2 + m + 1 \iff m(m - 2) = 0$, cuya **única solución positiva** es $m = 2$, produciendo $(p_1, p_2, Q) = (7, 11, 19)$ con $m^2 - m + 1 = 3$, y cerrándose con $\Phi_5(3) = 11^2$ (Nagell–Ljunggren) para engendrar $693^2 = 3^4 \cdot 7^2 \cdot 11^2 \in \text{A401388}$. Este cálculo explica algebraicamente la singularidad del cuasi-contraejemplo $\{2, 3, 7, 11\}$ y por qué no se replica sin huecos primos para $m > 2$.
